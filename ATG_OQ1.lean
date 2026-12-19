import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed slice rank under two errors, 19 December 2026

Run with Lean 4.19.0 and Mathlib v4.19.0. This standalone file uses no
other local modules. The main theorem is ATG.answer near the end.

The explicit mathematical input is ATG.CommonMarginalHeight,
a specialization of Yan and Gan, arXiv:2612.27001v1, Theorem 5.1.
Its proof is outside this file. The final commands show both the theorem
types and the axioms used to check the implications.

Source at Dugongue/MathProofs, ExactConstantsForTheArithmeticBounds.md,
Open Question 1, commit 2b0a0a46cbcea2126d7374ea2fad0fe0b516e23d.
-/

section
-- ATG.Basic
/-! # Three-way arrays and product unitary transformations -/

namespace ATG

abbrev Ix (d : ℕ) := Fin d × Fin d × Fin d
abbrev Label (d : ℕ) := Fin 3 × Fin d

def fiber {d : ℕ} (a : Label d) : Finset (Ix d) :=
  Finset.univ.filter fun i =>
    (if a.1 = 0 then i.1 else if a.1 = 1 then i.2.1 else i.2.2) = a.2

def diagC (d : ℕ) (i : Ix d) : ℂ :=
  if i.1 = i.2.1 ∧ i.1 = i.2.2 then 1 else 0

abbrev MatC (d : ℕ) := Fin d → Fin d → ℂ

/-- The squared-norm isometry and unit row lengths of a unitary matrix. -/
def UnitaryC {d : ℕ} (U : MatC d) : Prop :=
  (∀ v : Fin d → ℂ, (∑ i, ‖∑ j, U i j * v j‖ ^ 2) = ∑ i, ‖v i‖ ^ 2) ∧
  (∀ i, (∑ j, ‖U i j‖ ^ 2) = 1)

noncomputable def rotate {d : ℕ} (U V W : MatC d) (A : Ix d → ℂ) (i : Ix d) : ℂ :=
  ∑ a, U i.1 a * ∑ b, V i.2.1 b * ∑ c, W i.2.2 c * A (a, b, c)

end ATG
end

section
-- ATG.Over
/-! # Mixed slices over a characteristic-zero field -/

namespace ATG

/-- Mixed slices with arbitrary factors over K. The tensor itself has
rational entries, but the individual summands need not. -/
def SlicesOver {d : ℕ} (K : Type) [Field K] [CharZero K]
    (Z : Ix d → ℚ) (r : ℕ) : Prop :=
  ∃ (u v w : ℕ)
    (a : Fin u → Fin d → K) (A : Fin u → Fin d → Fin d → K)
    (b : Fin v → Fin d → K) (B : Fin v → Fin d → Fin d → K)
    (c : Fin w → Fin d → K) (C : Fin w → Fin d → Fin d → K),
    u + v + w ≤ r ∧ ∀ x : Ix d,
      (Z x : K) = (∑ k, a k x.1 * A k x.2.1 x.2.2) +
                  (∑ k, b k x.2.1 * B k x.1 x.2.2) +
                  (∑ k, c k x.2.2 * C k x.1 x.2.1)

end ATG
end

section
-- ATG.MajorDefs
/-! # Simultaneous marginal majorization -/

namespace ATG

/-- Every subset of `k` coordinates in any marginal has mass bounded by
the sum of the first `k` entries of the target vector. -/
def Major {d : ℕ} (p : Fin d → ℝ) (P : Ix d → ℝ) : Prop :=
  ∀ (a : Fin 3) (S : Finset (Fin d)),
    (∑ j ∈ S, ∑ i ∈ fiber (a, j), P i) ≤
    ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < S.card), p j

end ATG
end

section
-- ATG.SliceDefs
/-! # Mixed rational slices and integral product transformations -/

namespace ATG

/-- A rational decomposition with at most `r` slices in all three directions
combined. Individual factors are arbitrary rational arrays. -/
def Slices {d : ℕ} (Z : Ix d → ℚ) (r : ℕ) : Prop :=
  ∃ (u v w : ℕ)
    (a : Fin u → Fin d → ℚ) (A : Fin u → Fin d → Fin d → ℚ)
    (b : Fin v → Fin d → ℚ) (B : Fin v → Fin d → Fin d → ℚ)
    (c : Fin w → Fin d → ℚ) (C : Fin w → Fin d → Fin d → ℚ),
    u + v + w ≤ r ∧ ∀ x : Ix d,
      Z x = (∑ k, a k x.1 * A k x.2.1 x.2.2) +
            (∑ k, b k x.2.1 * B k x.1 x.2.2) +
            (∑ k, c k x.2.2 * C k x.1 x.2.1)

abbrev MatZ (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

/-- Independent integral changes on the three legs, acting on the left. -/
def change {d : ℕ} (U V W : MatZ d) (Z : Ix d → ℚ) (i : Ix d) : ℚ :=
  ∑ x : Ix d, (U i.1 x.1 : ℚ) * (V i.2.1 x.2.1 : ℚ) * (W i.2.2 x.2.2 : ℚ) * Z x

end ATG
end

section
-- ATG.Height
/-! # The external theorem used in this project

The following proposition is an explicit argument. It is a restricted,
one-sided test form of Yan–Gan, arXiv:2612.27001v1, Theorem 5.1.
See README.md for the comparison with the printed theorem.
There is no diagonal, slice-rank or low-error assumption in this interface.
-/

namespace ATG
noncomputable section

def liftC {d : ℕ} (T : Ix d → ℚ) : Ix d → ℂ := fun i => (T i : ℂ)

/-- All entries have denominators dividing 2^b. -/
def Grid {d : ℕ} (b : ℕ) (T : Ix d → ℚ) : Prop :=
  ∀ i, ∃ z : ℤ, (2 : ℚ)^b * T i = (z : ℚ)

/-- Entries of G are arbitrary integral multiples of 2^q. -/
def Multiple {d : ℕ} (q : ℕ) (G : Ix d → ℚ) : Prop :=
  ∀ i, ∃ z : ℤ, G i = (2 : ℚ)^q * (z : ℚ)

def Law {d : ℕ} (p : Fin d → ℝ) (P : Ix d → ℝ) : Prop :=
  (∀ i, 0 ≤ P i) ∧ (∑ i, P i) = 1 ∧ Major p P

def OnSupport {d : ℕ} (A : Ix d → ℂ) (P : Ix d → ℝ) : Prop :=
  ∀ i, ‖A i‖ = 0 → P i = 0

/-- Twice the Archimedean cost. The convention at P i = 0 is enforced
by multiplication by zero. -/
def cost {d : ℕ} (A : Ix d → ℂ) (P : Ix d → ℝ) : ℝ :=
  ∑ i, P i * Real.log (P i / ‖A i‖ ^ 2)

/-- A uniform upper bound on the minimum over supported laws at infinity. -/
def ArchFinite {d : ℕ} (T : Ix d → ℚ) (p : Fin d → ℝ) : Prop :=
  ∃ K : ℝ, ∀ U V W : MatC d, UnitaryC U → UnitaryC V → UnitaryC W →
    ∃ P : Ix d → ℝ, Law p P ∧ OnSupport (rotate U V W (liftC T)) P ∧
      cost (rotate U V W (liftC T)) P ≤ K

/-- A lower test at the identity complex basis. -/
def ArchLower {d : ℕ} (T : Ix d → ℚ) (p : Fin d → ℝ) (a : ℝ) : Prop :=
  ∀ P, Law p P → OnSupport (liftC T) P → a ≤ cost (liftC T) P

/-- A lower test at one integral unimodular product basis.
The equality certifies v₂(entry i) ≥ m i - n i on the support. -/
def TwoLower {d : ℕ} (T : Ix d → ℚ) (p : Fin d → ℝ) (g : ℝ) : Prop :=
  ∃ (U V W : MatZ d) (m n : Ix d → ℕ),
    IsUnit U.det ∧ IsUnit V.det ∧ IsUnit W.det ∧
    (∀ i, ∃ z : ℤ, (2 : ℚ)^(n i) * change U V W T i = (2 : ℚ)^(m i) * (z : ℚ)) ∧
    ∀ P, Law p P → g ≤ ∑ i, P i * ((m i : ℝ) - (n i : ℝ))

/-- The intermediate integral test. Natural logarithms, with both sides of
Yan–Gan (5.1) multiplied by two. The right-hand side is minus entropy. -/
def HeightInput : Prop :=
  ∀ {d b : ℕ} (T : Ix d → ℚ) (p : Fin d → ℝ) (a g : ℝ),
    0 < d → T ≠ 0 → Grid b T →
    Antitone p → (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
    ArchFinite T p → ArchLower T p a → TwoLower T p g →
    a + 2 * Real.log 2 * g ≤ ∑ j, p j * Real.log (p j)

end
end ATG
end

section
-- ATG.Valued
/-! # The same one-prime height test allowing local algebraic bases

This version can test slice decompositions over the complex numbers.
The valuation ring is taken in the algebraic closure of the 2-adic field.
-/

namespace ATG
noncomputable section

abbrev LocalField₂ := AlgebraicClosure ℚ_[2]

variable {K : Type} [Field K] [CharZero K] {d : ℕ}

abbrev MatO (O : ValuationSubring K) (d : ℕ) := Matrix (Fin d) (Fin d) O

def localChange (O : ValuationSubring K) (U V W : MatO O d)
    (T : Ix d → ℚ) (i : Ix d) : K :=
  ∑ x : Ix d, (U i.1 x.1 : K) * (V i.2.1 x.2.1 : K) * (W i.2.2 x.2.2 : K) * (T x : K)

def ValuedLower (O : ValuationSubring K) (T : Ix d → ℚ)
    (p : Fin d → ℝ) (g : ℝ) : Prop :=
  ∃ (U V W : MatO O d) (m n : Ix d → ℕ),
    IsUnit U.det ∧ IsUnit V.det ∧ IsUnit W.det ∧
    (∀ i, ∃ z : O, (2 : K)^(n i) * localChange O U V W T i = (2 : K)^(m i) * (z : K)) ∧
    ∀ P, Law p P → g ≤ ∑ i, P i * ((m i : ℝ) - (n i : ℝ))

def LocalHeightTest (O : ValuationSubring K) : Prop :=
  ∀ {d b : ℕ} (T : Ix d → ℚ) (p : Fin d → ℝ) (a g : ℝ),
    0 < d → T ≠ 0 → Grid b T →
    Antitone p → (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
    ArchFinite T p → ArchLower T p a → ValuedLower O T p g →
    a + 2 * Real.log 2 * g ≤ ∑ j, p j * Real.log (p j)

/-- For the application take the ring of elements of absolute value ≤ 1
in an extension of the normalized 2-adic absolute value. -/
def HeightInputAC : Prop :=
  ∃ O : ValuationSubring LocalField₂,
    (∀ x : ℚ_[2], algebraMap ℚ_[2] LocalField₂ x ∈ O ↔ ‖x‖ ≤ 1) ∧ LocalHeightTest O

end
end ATG
end

section
-- ATG.Comparison
/-!
# From the suprema in the printed theorem to the tests used here

The proposition `CommonMarginalHeight` below is the external mathematical
input. It specializes Yan–Gan (5.1) to dyadic, three-way rational tensors,
one common target p, and the places infinity and 2. There are no hypotheses
on rank or proximity to any diagonal in this statement.

To represent sup_B inf_P C(B,P), take the supremum of all real numbers
dominated by the cost of every feasible law in some fixed basis. An
infeasible basis contributes every real number, so the set is unbounded.
This convention avoids assigning a finite infimum to an empty set.
-/

namespace ATG
noncomputable section

/-- Real lower bounds in any one product unitary basis. The factor 1/2
matches the convention in the paper. -/
def infinityTests {d : ℕ} (T : Ix d → ℚ) (p : Fin d → ℝ) : Set ℝ :=
  {a | ∃ U V W : MatC d, UnitaryC U ∧ UnitaryC V ∧ UnitaryC W ∧
    ∀ P : Ix d → ℝ, Law p P → OnSupport (rotate U V W (liftC T)) P →
      a ≤ cost (rotate U V W (liftC T)) P / 2}

/-- Real lower bounds in any one product basis over the valuation ring.
Values of v at zero never matter because we impose the support condition. -/
def primeTests {d : ℕ} (O : ValuationSubring LocalField₂) (v : LocalField₂ → ℝ)
    (T : Ix d → ℚ) (p : Fin d → ℝ) : Set ℝ :=
  {g | ∃ U V W : MatO O d, IsUnit U.det ∧ IsUnit V.det ∧ IsUnit W.det ∧
    ∀ P : Ix d → ℝ, Law p P → (∀ i, localChange O U V W T i = 0 → P i = 0) →
      g ≤ ∑ i, P i * v (localChange O U V W T i)}

/-- We need only these properties of the normalized additive valuation. -/
structure NormalizedTwo (O : ValuationSubring LocalField₂) (v : LocalField₂ → ℝ) : Prop where
  extendsPadic : ∀ x : ℚ_[2], algebraMap ℚ_[2] LocalField₂ x ∈ O ↔ ‖x‖ ≤ 1
  ring_iff : ∀ x : LocalField₂, x ≠ 0 → (x ∈ O ↔ 0 ≤ v x)
  two : v 2 = 1
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y

/-- External input. For dyadic T the omitted odd primes have nonnegative
costs. All three target vectors coincide. The minus sign has been absorbed
by writing the negative of entropy as the sum of p log p. -/
def CommonMarginalHeight : Prop :=
  ∃ (O : ValuationSubring LocalField₂) (v : LocalField₂ → ℝ), NormalizedTwo O v ∧
    ∀ {d b : ℕ} (T : Ix d → ℚ) (p : Fin d → ℝ),
      0 < d → T ≠ 0 → Grid b T →
      Antitone p → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (infinityTests T p).Nonempty → BddAbove (infinityTests T p) →
      ∃ ga g₂ : ℝ, IsLUB (infinityTests T p) ga ∧ IsLUB (primeTests O v T p) g₂ ∧
        ga + Real.log 2 * g₂ ≤ (∑ i, p i * Real.log (p i)) / 2

private def eye (d : ℕ) : MatC d := fun i j => if i = j then 1 else 0

private theorem eye_unitary (d : ℕ) : UnitaryC (eye d) := by
  constructor
  · intro f
    simp [eye, ite_mul]
  · intro i
    simp [eye, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]

private theorem eye_rotate {d : ℕ} (A : Ix d → ℂ) :
    rotate (eye d) (eye d) (eye d) A = A := by
  funext i
  simp [rotate, eye, ite_mul]

private theorem arch_witness {d : ℕ} {T : Ix d → ℚ} {p : Fin d → ℝ} {a : ℝ}
    (ha : ArchLower T p a) : a / 2 ∈ infinityTests T p := by
  refine ⟨_, _, _, eye_unitary d, eye_unitary d, eye_unitary d, ?_⟩
  rw [eye_rotate]
  exact fun P hp hsup => div_le_div_of_nonneg_right (ha P hp hsup) (by norm_num)

private theorem arch_bounded {d : ℕ} {T : Ix d → ℚ} {p : Fin d → ℝ}
    (hf : ArchFinite T p) : BddAbove (infinityTests T p) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M / 2, ?_⟩
  rintro a ⟨U,V,W,hu,hv,hw,h⟩
  obtain ⟨P,hlaw,hsup,hc⟩ := hM U V W hu hv hw
  exact (h P hlaw hsup).trans (div_le_div_of_nonneg_right hc (by norm_num))

variable {O : ValuationSubring LocalField₂} {v : LocalField₂ → ℝ}

private theorem power_value (hv : NormalizedTwo O v) (n : ℕ) :
    v (2 ^ n) = (n : ℝ) := by
  induction n with
  | zero =>
    have h := hv.mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [pow_zero, Nat.cast_zero]
    linarith
  | succ n ih =>
    rw [pow_succ, hv.mul _ _ (pow_ne_zero _ (by norm_num)) (by norm_num), ih, hv.two, Nat.cast_succ]

private theorem order_bound (hv : NormalizedTwo O v) {x : LocalField₂} (hx : x ≠ 0)
    {m n : ℕ} {z : O} (hz : (2 : LocalField₂)^n * x = 2^m * (z : LocalField₂)) :
    (m : ℝ) - (n : ℝ) ≤ v x := by
  have hn : (2 : LocalField₂)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm : (2 : LocalField₂)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h₀ : (z : LocalField₂) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hz
    exact mul_ne_zero hn hx hz
  have h := congrArg v hz
  rw [hv.mul _ _ hn hx, hv.mul _ _ hm h₀, power_value hv, power_value hv] at h
  linarith only [h, (hv.ring_iff _ h₀).mp z.property]

private theorem prime_witness (hv : NormalizedTwo O v)
    {d : ℕ} {T : Ix d → ℚ} {p : Fin d → ℝ} {g : ℝ} (hg : ValuedLower O T p g) :
    g ∈ primeTests O v T p := by
  obtain ⟨U,V,W,m,n,hu,hv',hw,hdiv,h⟩ := hg
  refine ⟨U,V,W,hu,hv',hw,?_⟩
  intro P hp hs
  refine (h P hp).trans (Finset.sum_le_sum (fun i _ => ?_))
  by_cases hi : localChange O U V W T i = 0
  · simp [hs i hi]
  obtain ⟨z,hz⟩ := hdiv i
  exact mul_le_mul_of_nonneg_left (order_bound hv hi hz) (hp.1 i)

/-- This is a proved reduction of the abstract height tests to the
supremum inequality. No valuation, entropy or support conversion remains
as a separate hypothesis. -/
theorem from_common_height (H : CommonMarginalHeight) : HeightInputAC := by
  obtain ⟨O,v,hv,h⟩ := H
  refine ⟨O,hv.extendsPadic,?_⟩
  intro d b T p a g hd ht hgrid hanti hnn hone hfin ha hg
  have h₁ := arch_witness ha
  have h₂ := prime_witness hv hg
  obtain ⟨u,w,hu,hw,huw⟩ := h T p hd ht hgrid hanti hnn hone ⟨_,h₁⟩ (arch_bounded hfin)
  have hlo : a / 2 + Real.log 2 * g ≤ u + Real.log 2 * w :=
    add_le_add (hu.1 h₁) (mul_le_mul_of_nonneg_left (hw.1 h₂) (Real.log_nonneg (by norm_num)))
  linarith only [hlo,huw]

end
end ATG
end

section
-- ATG.Arch
/-!
# Archimedean certificate for the mixed-direction slice problem

Here `Y` and `B` stand for the magnitudes of two tensors after the same product
of unitary basis changes. The proof only needs their squared distance and the
one-coordinate bounds on `Y`. No compactness or choice of a continuous family of
probabilities is needed.

Use the clipped weights `min (Y x ^ 2) (4 * B x ^ 2)` before normalization.
Clipping at this threshold loses at most four times the squared distance and
bounds the likelihood ratio uniformly, including for entries near zero.
-/

open scoped BigOperators

namespace ATG

private theorem sumDiv {α : Type*} (t : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ x ∈ t, f x / c) = (∑ x ∈ t, f x) / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- A probability law with bounded one-coordinate marginals, supported on `B`,
and with an explicit uniform bound for twice the local cost. -/
theorem archCertificate {α β : Type*} [Fintype α]
    (T : β → Finset α) (Y B : α → ℝ) (s : ℝ)
    (hs : 0 < s) (hfit : s ≤ (∑ x, Y x ^ 2) - 4 * ∑ x, (Y x - B x) ^ 2)
    (hfib : ∀ i, (∑ x ∈ T i, Y x ^ 2) ≤ 1) :
    ∃ P : α → ℝ, (∀ x, 0 ≤ P x) ∧ (∑ x, P x) = 1 ∧
      (∀ i, (∑ x ∈ T i, P x) ≤ 1 / s) ∧
      (∀ x, B x = 0 → P x = 0) ∧
      (∑ x, P x * Real.log (P x / B x ^ 2)) ≤ Real.log (4 / s) := by
  let w (x : α) := min (Y x ^ 2) (4 * B x ^ 2)
  let W := ∑ x, w x
  have hw (x : α) : 0 ≤ w x :=
    le_min (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hlower (x : α) : Y x ^ 2 - 4 * (Y x - B x) ^ 2 ≤ w x := by
    apply le_min
    · exact sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))
    · linarith only [sq_nonneg (Y x - 2 * B x), sq_nonneg (Y x)]
  have hsW : s ≤ W := by
    apply hfit.trans
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun x _ => hlower x)
  have hW : 0 < W := hs.trans_le hsW
  let P (x : α) := w x / W
  have hP (x : α) : 0 ≤ P x := div_nonneg (hw x) hW.le
  have hsum : (∑ x, P x) = 1 := by
    dsimp only [P]
    rw [sumDiv]
    exact div_self hW.ne'
  have hsupport (x : α) (h : B x = 0) : P x = 0 := by
    simp [P, w, h, min_eq_right (sq_nonneg (Y x))]
  refine ⟨P, hP, hsum, ?_, hsupport, ?_⟩
  · intro i
    dsimp only [P]
    rw [sumDiv]
    have hwT : (∑ x ∈ T i, w x) ≤ 1 :=
      (Finset.sum_le_sum (fun x _ => min_le_left (Y x ^ 2) (4 * B x ^ 2))).trans (hfib i)
    exact (div_le_div_of_nonneg_right hwT hW.le).trans
      (div_le_div_of_nonneg_left zero_le_one hs hsW)
  · calc
      _ ≤ ∑ x, P x * Real.log (4 / s) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        rcases (hP x).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        have hB : 0 < B x ^ 2 := sq_pos_of_ne_zero (fun h0 => h.ne' (hsupport x h0))
        apply mul_le_mul_of_nonneg_left _ h.le
        apply Real.log_le_log (div_pos h hB)
        calc
          P x / B x ^ 2 = (w x / B x ^ 2) / W := div_right_comm _ _ _
          _ ≤ 4 / W := div_le_div_of_nonneg_right
            ((div_le_iff₀ hB).mpr (min_le_right _ _)) hW.le
          _ ≤ 4 / s := div_le_div_of_nonneg_left (by norm_num) hs hsW
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Gibbs' inequality with an unnormalized reference measure. In the height
argument this can be applied just in the identity basis. -/
theorem archCostLower {α : Type*} [Fintype α]
    (P B : α → ℝ) (D : ℝ) (hD : 0 < D) (hbound : (∑ x, B x ^ 2) ≤ D)
    (hnn : ∀ x, 0 ≤ P x) (hsum : (∑ x, P x) = 1)
    (hsupport : ∀ x, B x = 0 → P x = 0) :
    -Real.log D ≤ ∑ x, P x * Real.log (P x / B x ^ 2) := by
  calc
    -Real.log D ≤ ∑ x, (P x - B x ^ 2 / D - P x * Real.log D) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sumDiv,
        ← Finset.sum_mul, hsum, one_mul]
      linarith only [(div_le_one hD).mpr hbound]
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      rcases (hnn x).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul, sub_zero]
        exact sub_nonpos.mpr (div_nonneg (sq_nonneg _) hD.le)
      have hB : 0 < B x ^ 2 := sq_pos_of_ne_zero (fun h0 => h.ne' (hsupport x h0))
      have hq : 0 < B x ^ 2 / D := div_pos hB hD
      have hlog := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hq h)) h.le
      rw [Real.log_div hq.ne' h.ne', Real.log_div hB.ne' hD.ne',
        mul_sub (P x) (B x ^ 2 / D / P x) 1, mul_div_cancel₀ _ h.ne'] at hlog
      rw [Real.log_div h.ne' hB.ne']
      linarith only [hlog]

end ATG
end

section
-- ATG.Unitary
/-!
# Local unitaries and the diagonal tensor

The proofs use the isometry identity one axis at a time, without introducing a
norm on a tensor product. All normalizations below are for the unscaled diagonal.
-/

namespace ATG

variable {d : ℕ}

theorem rotate_sub (U V W : MatC d) (A B : Ix d → ℂ) :
    rotate U V W (A - B) = rotate U V W A - rotate U V W B := by
  funext i
  simp only [rotate, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem energy_ite (p : Prop) [Decidable p] (z : ℂ) :
    ‖if p then z else 0‖ ^ 2 = if p then ‖z‖ ^ 2 else 0 := by
  split <;> simp

theorem diag_energy (d : ℕ) : (∑ i, ‖diagC d i‖ ^ 2) = (d : ℝ) := by
  have row (a b : Fin d) :
      (∑ c, ‖diagC d (a, b, c)‖ ^ 2) = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [diagC, h, energy_ite]
  simp [Fintype.sum_prod_type, row]

private theorem reindex_three (f : Fin d → Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = (∑ j, ∑ k, ∑ i, f i j k) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {U V W : MatC d}

/-- Parseval's identity for the three successive changes of basis. -/
theorem rotate_energy (hu : UnitaryC U) (hv : UnitaryC V) (hw : UnitaryC W)
    (A : Ix d → ℂ) :
    (∑ i, ‖rotate U V W A i‖ ^ 2) = ∑ i, ‖A i‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, rotate]
  rw [reindex_three]
  simp_rw [hu.1]
  rw [reindex_three]
  simp_rw [hv.1]
  rw [reindex_three]
  simp_rw [hw.1]

private theorem rotate_diag (U V W : MatC d) (i j k : Fin d) :
    rotate U V W (diagC d) (i, j, k) = ∑ a, U i a * (V j a * W k a) := by
  have inner (a b : Fin d) :
      (∑ c, W k c * diagC d (a, b, c)) = if a = b then W k a else 0 := by
    by_cases h : a = b <;> simp [diagC, h, mul_ite]
  simp [rotate, inner, mul_ite]

private theorem two_axes (hu : UnitaryC U) (hv : UnitaryC V) (v : Fin d → ℂ) :
    (∑ i, ∑ j, ‖∑ a, U i a * (V j a * v a)‖ ^ 2) = ∑ a, ‖v a‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp_rw [hu.1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simpa [mul_ite, energy_ite] using hv.1 (fun b => if a = b then v a else 0)

/-- Every one-index marginal of the squared moduli has mass exactly one. -/
theorem rotate_fiber (hu : UnitaryC U) (hv : UnitaryC V) (hw : UnitaryC W)
    (a : Label d) :
    (∑ i ∈ fiber a, ‖rotate U V W (diagC d) i‖ ^ 2) = 1 := by
  rcases a with ⟨r, x⟩
  by_cases h0 : r = 0
  · have eq (i j k : Fin d) : rotate U V W (diagC d) (i, j, k) =
        ∑ a, V j a * (W k a * U i a) := by
      rw [rotate_diag]
      exact Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_assoc _ _ _)
    simpa [fiber, h0, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_ite_irrel, eq]
      using (two_axes hv hw (U x)).trans (hu.2 x)
  by_cases h1 : r = 1
  · have eq (i j k : Fin d) : rotate U V W (diagC d) (i, j, k) =
        ∑ a, U i a * (W k a * V j a) := by
      rw [rotate_diag]
      exact Finset.sum_congr rfl fun _ _ => congrArg _ (mul_comm _ _)
    simpa [fiber, h0, h1, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_ite_irrel, eq]
      using (two_axes hu hw (V x)).trans (hv.2 x)
  simpa [fiber, h0, h1, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_ite_irrel,
      rotate_diag] using (two_axes hu hv (W x)).trans (hw.2 x)

end ATG
end

section
-- ATG.Energy
/-!
# Norm estimates for the perturbed diagonal

Use the reverse triangle inequality after a product unitary change of basis.
Before the basis change, Cauchy–Schwarz gives the required bound on total energy.
-/

namespace ATG

theorem rotated_dist {d : ℕ} {U V W : MatC d}
    (hu : UnitaryC U) (hv : UnitaryC V) (hw : UnitaryC W) (B : Ix d → ℂ) :
    (∑ i, (‖rotate U V W (diagC d) i‖ - ‖rotate U V W B i‖) ^ 2) ≤
      ∑ i, ‖diagC d i - B i‖ ^ 2 := by
  change _ ≤ ∑ i, ‖(diagC d - B) i‖ ^ 2
  rw [← rotate_energy hu hv hw (diagC d - B), rotate_sub]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _

theorem energy_bound {d : ℕ} (B : Ix d → ℂ) (e : ℝ) (he : 0 ≤ e)
    (herr : (∑ i, ‖diagC d i - B i‖ ^ 2) = (d : ℝ) * e) :
    (∑ i, ‖B i‖ ^ 2) ≤ (d : ℝ) * (1 + Real.sqrt e) ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => ‖diagC d i‖) (fun i => ‖diagC d i - B i‖)
  rw [diag_energy, herr, Real.sqrt_mul (Nat.cast_nonneg d), ← mul_assoc,
      ← pow_two, Real.sq_sqrt (Nat.cast_nonneg d)] at hcs
  calc
    _ ≤ ∑ i, (‖diagC d i‖ ^ 2 + 2 * (‖diagC d i‖ * ‖diagC d i - B i‖) +
        ‖diagC d i - B i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← add_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub _ _) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, diag_energy, herr,
        add_sq, Real.sq_sqrt he]
      linarith only [hcs]

end ATG
end

section
-- ATG.Major
/-! # A prefix cap is equivalent to individual marginal bounds -/

namespace ATG

private theorem all_fibers {d : ℕ} (a : Fin 3) (P : Ix d → ℝ) :
    (∑ j, ∑ i ∈ fiber (a, j), P i) = ∑ i, P i := by
  have aux (f : Ix d → Fin d) :
      (∑ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), P i) = ∑ i, P i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  exact aux (fun i => if a = 0 then i.1 else if a = 1 then i.2.1 else i.2.2)

/-- At a target vector with prefix sums `min 1 (k / s)`, majorization
is equivalent to a mass bound for each individual fiber. -/
theorem cap_iff {d : ℕ} (s : ℝ) (p : Fin d → ℝ)
    (hpre : ∀ k : ℕ, k ≤ d →
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), p i) = min 1 ((k : ℝ) / s))
    (P : Ix d → ℝ) (hp : ∀ i, 0 ≤ P i) (ht : (∑ i, P i) = 1) :
    Major p P ↔ ∀ a : Label d, (∑ i ∈ fiber a, P i) ≤ 1 / s := by
  have hcard (S : Finset (Fin d)) : S.card ≤ d := by
    simpa using Finset.card_le_univ S
  constructor
  · rintro h ⟨a, j⟩
    have h₁ := h a {j}
    rw [hpre _ (hcard {j}), Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at h₁
    exact h₁.trans (min_le_right _ _)
  · intro h a S
    rw [hpre _ (hcard S)]
    refine le_min ?_ ?_
    · calc
        _ ≤ ∑ j, ∑ i ∈ fiber (a, j), P i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun _ _ _ => Finset.sum_nonneg fun i _ => hp i)
        _ = 1 := (all_fibers a P).trans ht
    · calc
        _ ≤ ∑ _j ∈ S, 1 / s := Finset.sum_le_sum fun j _ => h (a, j)
        _ = _ := by simp [div_eq_mul_inv]

end ATG
end

section
-- ATG.Dyadic
/-! # Integral changes of coordinates for rational slices

Only the one-index factors of a rational slice decomposition appear here.
After clearing their denominators separately, the Smith bases of their integral
span give a common *unimodular* change of coordinates. In particular this change
is invertible over every valuation ring above 2. No denominator bound on a
single slice is needed.
-/

namespace ATG

private theorem clear_vector {d : ℕ} (v : Fin d → ℚ) :
    ∃ (c : ℚ) (w : Fin d → ℤ), c ≠ 0 ∧ ∀ j, (w j : ℚ) = c * v j := by
  let D := ∏ j, (v j).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (v j).den_nz
  have hw : ∀ j, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * v j := by
    intro j
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun k => (v k).den) (Finset.mem_univ j)
    refine ⟨(m : ℤ) * (v j).num, ?_⟩
    change D = (v j).den * m at hm
    rw [hm, Nat.cast_mul, mul_comm ((v j).den : ℚ), mul_assoc, Rat.den_mul_eq_num,
        Int.cast_mul, Int.cast_natCast]
  choose w hw using hw
  exact ⟨D, w, Nat.cast_ne_zero.mpr hD, hw⟩

private theorem smith_rows {d r : ℕ} (w : Fin r → Fin d → ℤ) :
    ∃ (U : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)),
      IsUnit U.det ∧ S.card ≤ r ∧ ∀ (a : Fin r) (i : Fin d), i ∉ S →
        ∑ j, U i j * w a j = 0 := by
  classical
  let N := Submodule.span ℤ (Set.range w)
  obtain ⟨n, F⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin d))
  let U := F.bM.toMatrix (Pi.basisFun ℤ (Fin d))
  refine ⟨U, Finset.univ.map F.f, ?_, ?_, ?_⟩
  · exact Matrix.isUnit_det_of_left_inverse
      (Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ (Fin d)) F.bM)
  · have hr : Module.finrank ℤ N ≤ Fintype.card (Fin r) :=
      finrank_range_le_card (R := ℤ) w
    rw [Module.finrank_eq_card_basis F.bN] at hr
    simpa using hr
  · intro a i hi
    have hri : i ∉ Set.range F.f := by simpa [Set.mem_range] using hi
    have ha : w a ∈ N := Submodule.subset_span (Set.mem_range_self a)
    have he := congrFun (Basis.toMatrix_mulVec_repr (Pi.basisFun ℤ (Fin d)) F.bM (w a)) i
    have hz : F.bM.repr (w a) i = 0 := F.repr_eq_zero_of_nmem_range ⟨w a, ha⟩ hri
    simpa only [U, Matrix.mulVec, dotProduct, Pi.basisFun_repr] using he.trans hz

/-- Rational one-index vectors of any size fit into at most as many coordinate
rows as there are vectors, after one integral unimodular basis change. -/
theorem integral_rows {d r : ℕ} (v : Fin r → Fin d → ℚ) :
    ∃ (U : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)),
      IsUnit U.det ∧ S.card ≤ r ∧ ∀ (a : Fin r) (i : Fin d), i ∉ S →
        ∑ j, (U i j : ℚ) * v a j = 0 := by
  choose c w hc hw using fun a => clear_vector (v a)
  obtain ⟨U, S, hu, hs, hz⟩ := smith_rows w
  refine ⟨U, S, hu, hs, ?_⟩
  intro a i hi
  apply mul_left_cancel₀ (hc a)
  rw [mul_zero, Finset.mul_sum]
  have h := congrArg (fun z : ℤ => (z : ℚ)) (hz a i hi)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, hw] at h
  simpa only [mul_left_comm (c a)] using h

end ATG
end

section
-- ATG.Slices
/-! # Confining mixed rational slices to coordinate strips -/

namespace ATG

/-- A product change of integral coordinates puts all slices in the union
of three families of coordinate strips. The sum of their widths is at most
the original number of rational slices. -/
theorem slice_cover {d r : ℕ} {Z : Ix d → ℚ} (h : Slices Z r) :
    ∃ (U V W : MatZ d) (A B C : Finset (Fin d)),
      IsUnit U.det ∧ IsUnit V.det ∧ IsUnit W.det ∧
      A.card + B.card + C.card ≤ r ∧
      ∀ i : Ix d, i.1 ∉ A → i.2.1 ∉ B → i.2.2 ∉ C → change U V W Z i = 0 := by
  obtain ⟨u, v, w, a, P, b, Q, c, R, hr, hZ⟩ := h
  obtain ⟨U, A, hU, hA, ha⟩ := integral_rows a
  obtain ⟨V, B, hV, hB, hb⟩ := integral_rows b
  obtain ⟨W, C, hW, hC, hc⟩ := integral_rows c
  refine ⟨U, V, W, A, B, C, hU, hV, hW, (Nat.add_le_add (Nat.add_le_add hA hB) hC).trans hr, ?_⟩
  intro i hi hj hk
  unfold change
  simp only [hZ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have add0 {p q : ℚ} (hp : p = 0) (hq : q = 0) : p + q = 0 := by rw [hp, hq, zero_add]
  refine add0 (add0 ?_ ?_) ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      _ = (∑ x, (U i.1 x : ℚ) * a k x) *
          (∑ y, ∑ z, (V i.2.1 y : ℚ) * (W i.2.2 z : ℚ) * P k y z) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        ring
      _ = 0 := by rw [ha k i.1 hi, zero_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      _ = ∑ x, (∑ y, (V i.2.1 y : ℚ) * b k y) *
          (∑ z, (U i.1 x : ℚ) * (W i.2.2 z : ℚ) * Q k x z) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        ring
      _ = 0 := by simp [hb k i.2.1 hj]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      _ = ∑ x, ∑ y, (∑ z, (W i.2.2 z : ℚ) * c k z) *
          ((U i.1 x : ℚ) * (V i.2.1 y : ℚ) * R k x y) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        ring
      _ = 0 := by simp [hc k i.2.2 hk]

end ATG
end

section
-- ATG.Union
/-! # Cost paid outside a union of coordinate strips

The only probabilistic input needed here is a cap on the mass of each
coordinate fiber. Overlaps between fibers are allowed.
-/

namespace ATG

private theorem coord_mass {d : ℕ} (P : Ix d → ℝ) (s : ℝ)
    (f : Ix d → Fin d) (A : Finset (Fin d))
    (h : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => f i = j), P i) ≤ 1 / s) :
    (∑ i, if f i ∈ A then P i else 0) ≤ (A.card : ℝ) / s := by
  calc
    _ = ∑ j ∈ A, ∑ i ∈ Finset.univ.filter (fun i => f i = j), P i := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ _j ∈ A, 1 / s := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp [div_eq_mul_inv]

/-- Each of `r` strips has mass at most `1/s`. The cost is at least `q`
outside their union, and at least `-b` everywhere. -/
theorem strip_bound {d r : ℕ} (P c : Ix d → ℝ) (s b q : ℝ)
    (hs : 0 < s) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hp : ∀ i, 0 ≤ P i) (ht : (∑ i, P i) = 1)
    (hf : ∀ a : Label d, (∑ i ∈ fiber a, P i) ≤ 1 / s)
    (A B C : Finset (Fin d)) (hc : A.card + B.card + C.card ≤ r)
    (hlo : ∀ i, -b ≤ c i)
    (hout : ∀ i : Ix d, i.1 ∉ A → i.2.1 ∉ B → i.2.2 ∉ C → q ≤ c i) :
    q - (q + b) * ((r : ℝ) / s) ≤ ∑ i, P i * c i := by
  let a : Ix d → ℝ := fun i => if i.1 ∈ A then P i else 0
  let u : Ix d → ℝ := fun i => if i.2.1 ∈ B then P i else 0
  let v : Ix d → ℝ := fun i => if i.2.2 ∈ C then P i else 0
  have ma : (∑ i, a i) ≤ (A.card : ℝ) / s :=
    coord_mass P s (fun i => i.1) A (fun j => by simpa [fiber] using hf (0,j))
  have mu : (∑ i, u i) ≤ (B.card : ℝ) / s :=
    coord_mass P s (fun i => i.2.1) B (fun j => by simpa [fiber] using hf (1,j))
  have mv : (∑ i, v i) ≤ (C.card : ℝ) / s :=
    coord_mass P s (fun i => i.2.2) C (fun j => by simpa [fiber] using hf (2,j))
  have mass : (∑ i, (a i + u i + v i)) ≤ (r : ℝ) / s := by
    simp only [Finset.sum_add_distrib]
    refine (add_le_add (add_le_add ma mu) mv).trans ?_
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hs.le
  have nonneg : 0 ≤ q + b := add_nonneg hq hb
  calc
    _ ≤ q - (q + b) * (∑ i, (a i + u i + v i)) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left mass nonneg) _
    _ = ∑ i, (P i * q - (q + b) * (a i + u i + v i)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ht, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases outside : i.1 ∉ A ∧ i.2.1 ∉ B ∧ i.2.2 ∉ C
      · obtain ⟨ha, hu, hv⟩ := outside
        simpa [a, u, v, ha, hu, hv] using mul_le_mul_of_nonneg_left (hout i ha hu hv) (hp i)
      have covered : P i ≤ a i + u i + v i := by
        simp only [a, u, v]
        split_ifs <;> first | solve_by_elim | linarith [hp i] | tauto
      calc
        _ ≤ P i * q - (q + b) * P i :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left covered nonneg) _
        _ = P i * (-b) := by ring
        _ ≤ P i * c i := mul_le_mul_of_nonneg_left (hlo i) (hp i)

end ATG
end

section
-- ATG.Local
/-! # Verifying the local tests, independently of any height theorem -/

namespace ATG

variable {d b q r : ℕ} {Z G T : Ix d → ℚ}

theorem grid_add (hZ : Grid b Z) (hG : Multiple q G) : Grid b (Z + G) := by
  intro i
  obtain ⟨z, hz⟩ := hZ i
  obtain ⟨g, hg⟩ := hG i
  refine ⟨z + 2^b * (2^q * g), ?_⟩
  rw [Pi.add_apply, mul_add, hz, hg]
  push_cast
  ring

private theorem preserve_scale {m n : ℕ}
    (h : ∀ x, ∃ z : ℤ, (2 : ℚ)^n * T x = (2 : ℚ)^m * (z : ℚ))
    (U V W : MatZ d) (i : Ix d) :
    ∃ z : ℤ, (2 : ℚ)^n * change U V W T i = (2 : ℚ)^m * (z : ℚ) := by
  choose z hz using h
  refine ⟨∑ x : Ix d, U i.1 x.1 * V i.2.1 x.2.1 * W i.2.2 x.2.2 * z x, ?_⟩
  unfold change
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm ((2 : ℚ)^n) _ (T x), hz x]
  ring

private theorem change_add (U V W : MatZ d) (i : Ix d) :
    change U V W (Z + G) i = change U V W Z i + change U V W G i := by
  simp only [change, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Three coordinate strips suffice after an integral change of basis. At all
remaining entries the transformed tensor is divisible by the full 2^q. -/
theorem finite_test (hZ : Grid b Z) (hG : Multiple q G) (hr : Slices Z r)
    (s : ℝ) (hs : 0 < s) (p : Fin d → ℝ)
    (hpre : ∀ k : ℕ, k ≤ d →
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), p i) = min 1 ((k : ℝ) / s)) :
    TwoLower (Z + G) p ((q : ℝ) - (q + (b:ℝ)) * (r / s)) := by
  obtain ⟨U,V,W,A,B,C,hu,hv,hw,hcard,hzero⟩ := slice_cover hr
  let out (i : Ix d) := i.1 ∉ A ∧ i.2.1 ∉ B ∧ i.2.2 ∉ C
  let m (i : Ix d) := if i.1 ∉ A ∧ i.2.1 ∉ B ∧ i.2.2 ∉ C then q else 0
  let n (i : Ix d) := if i.1 ∉ A ∧ i.2.1 ∉ B ∧ i.2.2 ∉ C then 0 else b
  refine ⟨U,V,W,m,n,hu,hv,hw,?_,?_⟩
  · intro i
    by_cases hi : out i
    · unfold out at hi
      simp only [m, n, if_pos hi, change_add, hzero i hi.1 hi.2.1 hi.2.2, zero_add]
      exact preserve_scale (T := G) (m := q) (n := 0) (by simpa [Multiple] using hG) U V W i
    · unfold out at hi
      simp only [m, n, if_neg hi]
      exact preserve_scale (T := Z + G) (m := 0) (n := b)
        (by simpa [Grid] using grid_add hZ hG) U V W i
  · rintro P ⟨hp, ht, hmaj⟩
    refine strip_bound P (fun i => (m i : ℝ) - n i) s b q hs (by positivity)
      (by positivity) hp ht ((cap_iff s p hpre P hp ht).mp hmaj) A B C hcard ?_ ?_
    · intro i
      by_cases hi : out i <;> unfold out at hi <;> simp [m, n, hi]
      exact le_trans (neg_nonpos.mpr (Nat.cast_nonneg b)) (Nat.cast_nonneg q)
    · intro i ha hb hc
      simp [m, n, ha, hb, hc]

/-- Archimedean feasibility in every product basis, with one uniform
bound on the minimum cost. -/
theorem arch_test (s : ℝ) (hs : 0 < s) (p : Fin d → ℝ)
    (hpre : ∀ k : ℕ, k ≤ d →
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), p i) = min 1 ((k : ℝ) / s))
    (hfit : s ≤ (d : ℝ) - 4 * ∑ i, ‖diagC d i - liftC T i‖ ^ 2) :
    ArchFinite T p := by
  refine ⟨Real.log (4 / s), ?_⟩
  intro U V W hu hv hw
  obtain ⟨P,hp,ht,hf,hsup,hcost⟩ :=
    archCertificate fiber (fun i => ‖rotate U V W (diagC d) i‖)
      (fun i => ‖rotate U V W (liftC T) i‖) s hs (by
        rw [rotate_energy hu hv hw, diag_energy]
        linarith only [hfit, rotated_dist hu hv hw (liftC T)])
      (fun a => (rotate_fiber hu hv hw a).le)
  exact ⟨P, ⟨hp,ht,(cap_iff s p hpre P hp ht).mpr hf⟩,hsup,hcost⟩

theorem arch_lower (p : Fin d → ℝ) (D : ℝ) (hD : 0 < D)
    (hbound : (∑ i, ‖liftC T i‖ ^ 2) ≤ D) : ArchLower T p (-Real.log D) := by
  intro P hP hsup
  exact archCostLower P (fun i => ‖liftC T i‖) D hD hbound hP.1 hP.2.1 hsup

end ATG
end

section
-- ATG.Cap
/-!
# The ordered target for a marginal cap

For any real `s` between zero (excluded) and the dimension (included), the
successive differences of `min 1 (k / s)` give a decreasing probability vector.
This avoids integer rounding even when `s < 1`.
-/

namespace ATG

/-- A common target with the desired prefix sums and entropy. -/
theorem cap_exists {d : ℕ} (s : ℝ) (hs : 0 < s) (hd : s ≤ d) :
    ∃ p : Fin d → ℝ, Antitone p ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      Real.log s ≤ -(∑ i, p i * Real.log (p i)) ∧
      ∀ k : ℕ, k ≤ d → (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), p i) =
        min 1 ((k : ℝ) / s) := by
  let f (k : ℕ) := min 1 ((k : ℝ) / s)
  let g (k : ℕ) := f (k + 1) - f k
  let p (i : Fin d) := g i.val
  have hstep (k : ℕ) : ((↑(k + 1 : ℕ) : ℝ) / s) = (k : ℝ) / s + 1 / s := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
  have hlin : Monotone (fun k : ℕ => (k : ℝ) / s) := by
    intro i j hij
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hs.le
  have hmono : Monotone f := fun i j hij => min_le_min le_rfl (hlin hij)
  have hnn (i : Fin d) : 0 ≤ p i := sub_nonneg.mpr (hmono (Nat.le_succ _))
  have hcap (i : Fin d) : p i ≤ 1 / s := by
    show f (i.val + 1) - f i.val ≤ 1 / s
    rcases le_total 1 ((i.val : ℝ) / s) with h | h
    · have hf : f i.val = 1 := min_eq_left h
      rw [hf]
      exact (sub_nonpos.mpr (min_le_left _ _)).trans (one_div_pos.mpr hs).le
    · have hf : f i.val = i.val / s := min_eq_right h
      rw [hf]
      have ht : f (i.val + 1) ≤ ((↑(i.val + 1 : ℕ) : ℝ) / s) := min_le_right _ _
      rw [hstep] at ht
      linarith only [ht]
  have hanti : Antitone p := by
    intro i j hij
    rcases hij.eq_or_lt with h | h
    · rw [h]
    have hsuper : i.val + 1 ≤ j.val := h
    rcases le_total 1 ((j.val : ℝ) / s) with hj | hj
    · have hf : f j.val = 1 := min_eq_left hj
      show f (j.val + 1) - f j.val ≤ p i
      rw [hf]
      exact (sub_nonpos.mpr (min_le_left _ _)).trans (hnn i)
    · have hi : ((↑(i.val + 1 : ℕ) : ℝ) / s) ≤ 1 := (hlin hsuper).trans hj
      have hi' : (i.val : ℝ) / s ≤ 1 := (hlin (Nat.le_succ _)).trans hi
      apply (hcap j).trans
      show 1 / s ≤ f (i.val + 1) - f i.val
      dsimp only [f]
      rw [min_eq_right hi, min_eq_right hi', hstep]
      linarith
  have hprefix (k : ℕ) (hk : k ≤ d) :
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), p i) = min 1 ((k : ℝ) / s) := by
    rw [Finset.sum_filter]
    change (∑ i : Fin d, (fun n : ℕ => if n < k then g n else 0) i.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if n < k then g n else 0) d,
      ← Finset.sum_filter]
    have ht : (Finset.range d).filter (fun n : ℕ => n < k) = Finset.range k := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨lt_of_lt_of_le h hk, h⟩⟩
    rw [ht, Finset.sum_range_sub f]
    have hzero : f 0 = 0 := by simp [f]
    rw [hzero, sub_zero]
  have hsum : (∑ i, p i) = 1 := by
    have heq : Finset.univ.filter (fun i : Fin d => i.val < d) = Finset.univ :=
      Finset.filter_true_of_mem (fun i _ => i.isLt)
    have hp := hprefix d le_rfl
    rw [heq, min_eq_left ((one_le_div hs).mpr hd)] at hp
    exact hp
  refine ⟨p, hanti, hnn, hsum, ?_, hprefix⟩
  rw [le_neg]
  calc
    _ ≤ ∑ i, p i * (-Real.log s) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rcases (hnn i).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ h.le
      simpa only [one_div, Real.log_inv] using Real.log_le_log h (hcap i)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

end ATG
end

section
-- ATG.Rank
/-! # The minimum rational slice count -/

namespace ATG

/-- Slicing along the first coordinate gives a decomposition into `d` terms. -/
theorem slices_dim {d : ℕ} (Z : Ix d → ℚ) : Slices Z d := by
  refine ⟨d, 0, 0, (fun k x => if k = x then 1 else 0),
    (fun k y z => Z (k, y, z)), 0, 0, 0, 0, le_rfl, ?_⟩
  intro x
  simp

private theorem slices_nonempty {d : ℕ} (Z : Ix d → ℚ) : ∃ r, Slices Z r :=
  ⟨d, slices_dim Z⟩

/-- The least number of rational slices over all choices of directions. -/
noncomputable def sliceRank {d : ℕ} (Z : Ix d → ℚ) : ℕ := by
  classical
  exact Nat.find (slices_nonempty Z)

theorem sliceRank_spec {d : ℕ} (Z : Ix d → ℚ) : Slices Z (sliceRank Z) := by
  classical
  exact Nat.find_spec (slices_nonempty Z)

theorem sliceRank_le_iff {d r : ℕ} {Z : Ix d → ℚ} :
    sliceRank Z ≤ r ↔ Slices Z r := by
  classical
  constructor
  · intro h
    obtain ⟨u, v, w, a, A, b, B, c, C, h₁, h₂⟩ := sliceRank_spec Z
    exact ⟨u, v, w, a, A, b, B, c, C, h₁.trans h, h₂⟩
  · exact Nat.find_min' (slices_nonempty Z)

theorem sliceRank_le_dim {d : ℕ} (Z : Ix d → ℚ) : sliceRank Z ≤ d :=
  sliceRank_le_iff.mpr (slices_dim Z)

end ATG
end

section
-- ATG.Scalar
namespace ATG

/-- Normalize the two local cost bounds by the dimension and precision. -/
theorem rearrange (r d q b e : ℝ) (hd : 0 < d) (hq : 0 < q) (he : 0 ≤ e) (hsmall : 4 * e < 1)
    (hh : -Real.log (d * (1 + Real.sqrt e) ^ 2) +
      2 * Real.log 2 * (q - (q + b) * (r / (d * (1 - 4 * e)))) ≤
      -Real.log (d * (1 - 4 * e))) :
    (1 - 4 * e) * (1 - (Real.log (((1 + Real.sqrt e) ^ 2) / (1 - 4 * e)) /
      (2 * Real.log 2)) / q) ≤ (1 + b / q) * (r / d) := by
  have hs : 0 < 1 - 4 * e := sub_pos.mpr hsmall
  have hp : 0 < (1 + Real.sqrt e) ^ 2 := by
    rw [add_sq, Real.sq_sqrt he]
    positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_mul hd.ne' hp.ne', Real.log_mul hd.ne' hs.ne'] at hh
  rw [Real.log_div hp.ne' hs.ne']
  have localCost : q - (q + b) * (r / (d * (1 - 4 * e))) ≤
      (Real.log ((1 + Real.sqrt e) ^ 2) - Real.log (1 - 4 * e)) / (2 * Real.log 2) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.log 2)).mpr
    linarith only [hh]
  generalize (Real.log ((1 + Real.sqrt e) ^ 2) - Real.log (1 - 4 * e)) / (2 * Real.log 2) = z at *
  field_simp at localCost ⊢
  rw [div_le_iff₀ (mul_pos hd hs)] at localCost
  rw [div_le_div_iff₀ hq (mul_pos hq hd)]
  linarith only [mul_le_mul_of_nonneg_left localCost hq.le]

end ATG
end

section
-- ATG.Bound
/-! # The finite inequality for the actual mixed-direction rank

This argument uses clipped weights. Their factor 4 costs a little in the
finite estimate but has no effect on the limit in Open Question 1.
-/

namespace ATG

noncomputable section

/-- The squared relative Frobenius error ∥D - T∥² / d, where D is diagonal. -/
def errorSq {d : ℕ} (T : Ix d → ℚ) : ℝ :=
  (∑ i, ‖diagC d i - liftC T i‖ ^ 2) / (d : ℝ)

theorem error_nonneg {d : ℕ} (T : Ix d → ℚ) : 0 ≤ errorSq T := by
  unfold errorSq
  positivity

theorem error_identity {d : ℕ} (hd : 0 < d) (T : Ix d → ℚ) :
    (∑ i, ‖diagC d i - liftC T i‖ ^ 2) = (d : ℝ) * errorSq T := by
  unfold errorSq
  rw [mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]

theorem small_error_ne_zero {d : ℕ} (hd : 0 < d) (T : Ix d → ℚ)
    (hsmall : 4 * errorSq T < 1) : T ≠ 0 := by
  intro ht
  have h₀ : errorSq T = 1 := by
    simp only [ht, errorSq, liftC, Pi.zero_apply, Rat.cast_zero, sub_zero, diag_energy]
    exact div_self (by positivity)
  rw [h₀] at hsmall
  norm_num at hsmall

/-- The height theorem is needed only in the line applying H below. -/
theorem finite_bound (H : HeightInput) {d b q : ℕ} {Z G : Ix d → ℚ}
    (hd : 0 < d) (hq : 0 < q) (hz : Grid b Z) (hg : Multiple q G)
    (hsmall : 4 * errorSq (Z + G) < 1) :
    let e := errorSq (Z + G)
    (1 - 4 * e) *
      (1 - (Real.log (((1 + Real.sqrt e) ^ 2) / (1 - 4 * e)) /
        (2 * Real.log 2)) / (q : ℝ)) ≤
    (1 + (b : ℝ) / q) * ((sliceRank Z : ℝ) / d) := by
  let e := errorSq (Z + G)
  let s := (d : ℝ) * (1 - 4 * e)
  let D := (d : ℝ) * (1 + Real.sqrt e) ^ 2
  have he : 0 ≤ e := error_nonneg _
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := mul_pos hd' (sub_pos.mpr hsmall)
  have hD : 0 < D := by unfold D; positivity
  have hsd : s ≤ (d : ℝ) := by
    unfold s
    exact mul_le_of_le_one_right hd'.le (sub_le_self _ (by positivity))
  obtain ⟨p,hmono,hpos,hsum,hent,hpre⟩ := cap_exists s hs hsd
  have hfit : s ≤ (d : ℝ) - 4 * ∑ i, ‖diagC d i - liftC (Z + G) i‖ ^ 2 := by
    rw [error_identity hd]
    unfold s e
    exact le_of_eq (by ring)
  have ha := arch_test s hs p hpre hfit
  have hl := arch_lower p D hD
    (energy_bound (liftC (Z + G)) e he (error_identity hd _))
  have htwo := finite_test hz hg (sliceRank_spec Z) s hs p hpre
  have hh := H (Z + G) p _ _ hd (small_error_ne_zero hd _ hsmall) (grid_add hz hg)
    hmono hpos hsum ha hl htwo
  exact rearrange (sliceRank Z) d q b e hd' (by positivity) he hsmall
    (hh.trans (by linarith only [hent]))

end
end ATG
end

section
-- ATG.Limits
/-!
# Passing from the finite inequality to asymptotic rigidity

Here `e` denotes the **squared** relative error. No growth assumption on
the precision `q` is made. Dividing by a precision of at least one can
only decrease the magnitude of the correction tending to zero.
-/

namespace ATG
open Filter Topology

private theorem div_precision {q f : ℕ → ℝ} (hq : ∀ n, 1 ≤ q n)
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => f n / q n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun n => abs_nonneg _) ?_ ((tendsto_zero_iff_abs_tendsto_zero _).mp hf)
  intro n
  simp only [Function.comp_apply, abs_div]
  exact div_le_self (abs_nonneg _) ((hq n).trans (le_abs_self _))

/-- The finite inequality is only needed when the error is sufficiently small.
The conclusion expresses `r ≥ (1 - o(1)) d` as an eventual lower bound. -/
theorem asymptotic (r d q b e : ℕ → ℝ)
    (hq : ∀ n, 1 ≤ q n) (hb : ∀ n, 0 ≤ b n)
    (hβ : Tendsto (fun n => b n / q n) atTop (𝓝 0))
    (hε : Tendsto e atTop (𝓝 0))
    (hbound : ∀ n, 4 * e n < 1 →
      (1 - 4 * e n) *
        (1 - (Real.log (((1 + Real.sqrt (e n)) ^ 2) / (1 - 4 * e n)) /
          (2 * Real.log 2)) / q n) ≤ (1 + b n / q n) * (r n / d n)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, 1 - δ ≤ r n / d n := by
  let a := fun n => 1 - 4 * e n
  let c := fun n => Real.log (((1 + Real.sqrt (e n)) ^ 2) / a n) / (2 * Real.log 2)
  have hsmall : Tendsto (fun n => 4 * e n) atTop (𝓝 0) := by
    simpa using hε.const_mul 4
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa [a] using hsmall.const_sub 1
  have hnum : Tendsto (fun n => (1 + Real.sqrt (e n)) ^ 2) atTop (𝓝 1) := by
    simpa using (hε.sqrt.const_add 1).pow 2
  have hratio : Tendsto (fun n => ((1 + Real.sqrt (e n)) ^ 2) / a n) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using hnum.div ha one_ne_zero
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa [c] using (hratio.log one_ne_zero).div_const (2 * Real.log 2)
  have hprecision : Tendsto (fun n => 1 - c n / q n) atTop (𝓝 1) := by
    simpa using (div_precision hq hc).const_sub 1
  have hden : Tendsto (fun n => 1 + b n / q n) atTop (𝓝 1) := by
    simpa using hβ.const_add 1
  have hmain : Tendsto (fun n => a n * (1 - c n / q n) / (1 + b n / q n))
      atTop (𝓝 1) := by
    simpa only [Pi.div_def, Pi.mul_def, one_mul, div_one] using
      (ha.mul hprecision).div hden one_ne_zero
  intro δ hδ
  filter_upwards [hmain.eventually_const_lt (sub_lt_self 1 hδ),
    hsmall.eventually_lt_const zero_lt_one] with n hn hn'
  have hd : 0 < 1 + b n / q n :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hb n) (zero_le_one.trans (hq n)))
  refine hn.le.trans ((div_le_iff₀ hd).mpr ?_)
  rw [mul_comm (r n / d n)]
  exact hbound n hn'

end ATG
end

section
-- ATG.Example
namespace ATG

/-- The finite bound, even with the relaxed marginal cap, rules out 9,899 slices.
All decimal parameters are represented by exact rational numbers. -/
theorem example_lower (r : ℕ) (e : ℝ) (he : 0 ≤ e) (hu : e ≤ (1:ℝ) / 1000000)
    (h : (1 - 4 * e) * (1 - (Real.log (((1 + Real.sqrt e) ^ 2) / (1 - 4 * e)) /
      (2 * Real.log 2)) / 990) ≤ (1 + 10 / (990:ℝ)) * ((r:ℝ) / 10000)) :
    9900 ≤ r := by
  have hs : 0 < 1 - 4 * e := by linarith only [hu]
  have hroot : Real.sqrt e ≤ 1 / 1000 := by
    nlinarith only [Real.sq_sqrt he, hu]
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have hi := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at hi
    linarith only [hi]
  have hratio : ((1 + Real.sqrt e) ^ 2) / (1 - 4 * e) ≤ 1 + 1 / 400 := by
    apply (div_le_iff₀ hs).mpr
    nlinarith only [Real.sq_sqrt he, hu, hroot]
  have hlog : Real.log (((1 + Real.sqrt e) ^ 2) / (1 - 4 * e)) /
      (2 * Real.log 2) ≤ 1 / 400 := by
    apply (div_le_iff₀ (by linarith only [hlog2] : 0 < 2 * Real.log 2)).mpr
    have hu' := Real.log_le_sub_one_of_pos
      (by positivity : 0 < ((1 + Real.sqrt e) ^ 2) / (1 - 4 * e))
    linarith only [hlog2, hratio, hu']
  have hlow : (1 - 4 * (1 / 1000000)) * (1 - (1 / 400) / 990) ≤
      (1 + 10 / (990:ℝ)) * ((r:ℝ) / 10000) := by
    refine le_trans ?_ h
    exact mul_le_mul (by linarith only [hu]) (by linarith only [hlog])
      (by norm_num) hs.le
  have hreal : (9899 : ℝ) < (r : ℝ) := by linarith only [hlow]
  have hnat : 9899 < r := by exact_mod_cast hreal
  exact hnat

end ATG
end

section
-- ATG.Question
/-!
# Dugongue, Open question 1, three rational directions

The implication proved here is conditional on `HeightInput`. There is no
growth hypothesis on the dimension and no upper bound on the scaled error.
-/

namespace ATG
open Filter Topology
noncomputable section

/-- Frobenius norm of the uniquely determined residual L = D - Z - G. -/
def residualNorm {d : ℕ} (Z G : Ix d → ℚ) : ℝ :=
  Real.sqrt (∑ i, ‖diagC d i - liftC (Z + G) i‖ ^ 2)

theorem relative_sq {d : ℕ} (Z G : Ix d → ℚ) :
    (residualNorm Z G / Real.sqrt (d : ℝ)) ^ 2 = errorSq (Z + G) := by
  unfold residualNorm errorSq
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)]

/-- With the one-prime height inequality as input, the actual minimum
rational slice count divided by the dimension tends to one. -/
theorem open_question_one (H : HeightInput)
    (d b q : ℕ → ℕ) (Z G : (n : ℕ) → Ix (d n) → ℚ)
    (hd : ∀ n, 0 < d n) (hq : ∀ n, 0 < q n)
    (hZ : ∀ n, Grid (b n) (Z n)) (hG : ∀ n, Multiple (q n) (G n))
    (hβ : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (hε : Tendsto (fun n => residualNorm (Z n) (G n) / Real.sqrt (d n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => (sliceRank (Z n) : ℝ) / d n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => errorSq (Z n + G n)) atTop (𝓝 0) := by
    simpa only [relative_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using hε.pow 2
  have hlow := asymptotic (fun n => sliceRank (Z n)) (fun n => d n) (fun n => q n)
    (fun n => b n) (fun n => errorSq (Z n + G n))
    (fun n => by change (1 : ℝ) ≤ (q n : ℝ); exact_mod_cast (show 1 ≤ q n from hq n)) (fun n => Nat.cast_nonneg _)
    hβ ht (fun n => finite_bound H (hd n) (hq n) (hZ n) (hG n))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hlow ((1 - a) / 2) (by linarith)] with n hn
    linarith
  · intro a ha
    apply Eventually.of_forall
    intro n
    have hd' : 0 < (d n : ℝ) := by exact_mod_cast hd n
    exact lt_of_le_of_lt ((div_le_one hd').mpr (by exact_mod_cast sliceRank_le_dim (Z n))) ha

/-- Same specialization as the note, lower bound only. The error in this
statement is squared, so its ceiling is 10⁻⁶. -/
theorem lower_9900 (H : HeightInput) {Z G : Ix 10000 → ℚ}
    (hZ : Grid 10 Z) (hG : Multiple 990 G)
    (hε : errorSq (Z + G) ≤ 1 / 1000000) : 9900 ≤ sliceRank Z := by
  apply example_lower _ _ (error_nonneg _) hε
  have hf := finite_bound H (by decide) (by decide) hZ hG (by linarith)
  simp only [Nat.cast_ofNat] at hf
  exact hf

end
end ATG
end

section
-- ATG.ValuedRows
/-! # Simultaneous elimination over a valuation subring

At each step take a largest pivot in the multiplicative valuation, away from
the rows already used. Every other entry on these rows is a multiple of the
pivot by an element of the valuation subring. The shear has integral inverse,
even for nondiscrete valuation subrings.
-/

namespace ATG

private theorem shear_step {R : Type} [CommRing R] {d : ℕ}
    (U : Matrix (Fin d) (Fin d) R) (hu : IsUnit U.det)
    (p : Fin d) (c : Fin d → R) (hc : c p = 0) :
    ∃ U' : Matrix (Fin d) (Fin d) R, IsUnit U'.det ∧
      ∀ i j, U' i j = U i j - c i * U p j := by
  let N : Matrix (Fin d) (Fin d) R := Matrix.of fun i j => if j = p then c i else 0
  have hmul (M : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
      (N * M) i j = c i * M p j := by
    simp [Matrix.mul_apply, N, ite_mul]
  have hn : N * N = 0 := by
    ext i j
    rw [hmul]
    simp [N, hc]
  have hinv : ((1 : Matrix (Fin d) (Fin d) R) + N) * (1 - N) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hn, sub_zero, sub_add_cancel]
  refine ⟨(1 - N) * U, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact (Matrix.isUnit_det_of_left_inverse hinv).mul hu
  · intro i j
    rw [sub_mul, one_mul, Matrix.sub_apply, hmul]

/-- Given a valuation subring and `r` vectors of length `d` over its field,
a single unimodular change over the subring confines all of them to at most
`r` rows. Neither discreteness nor integrality of the input is needed. -/
theorem valued_rows {K : Type} [Field K] (O : ValuationSubring K) {d r : ℕ}
    (v : Fin r → Fin d → K) :
    ∃ (U : Matrix (Fin d) (Fin d) O) (S : Finset (Fin d)),
      IsUnit U.det ∧ S.card ≤ r ∧ ∀ (a : Fin r) (i : Fin d), i ∉ S →
        ∑ j, (U i j : K) * v a j = 0 := by
  classical
  induction r with
  | zero =>
    refine ⟨1, ∅, by simp, by simp, ?_⟩
    intro a
    exact Fin.elim0 a
  | succ r ih =>
    obtain ⟨U, S, hu, hs, hz⟩ := ih (fun a => v a.succ)
    by_cases h : Sᶜ.Nonempty
    · let x (i : Fin d) := ∑ j, (U i j : K) * v 0 j
      obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image Sᶜ (fun i => O.valuation (x i)) h
      have hp' : p ∉ S := Finset.mem_compl.mp hp
      have hex (i : Fin d) : ∃ a : O, (i = p → a = 0) ∧
          (i ∉ insert p S → (a : K) * x p = x i) := by
        by_cases hi : i ∈ insert p S
        · exact ⟨0, fun _ => rfl, fun h' => (h' hi).elim⟩
        · have hne : i ≠ p := fun e => hi (e.symm ▸ Finset.mem_insert_self p S)
          have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr fun h' => hi (Finset.mem_insert_of_mem h')
          obtain ⟨a, ha⟩ := (O.valuation_le_iff (x i) (x p)).mp (hmax i hi')
          exact ⟨a, fun e => (hne e).elim, fun _ => ha⟩
      choose c hcp hc using hex
      obtain ⟨U', hu', he⟩ := shear_step U hu p c (hcp p rfl)
      refine ⟨U', insert p S, hu', (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
      intro a i hi
      have hi' : i ∉ S := fun hm => hi (Finset.mem_insert_of_mem hm)
      have transform :
          (∑ j, (U' i j : K) * v a j) =
            (∑ j, (U i j : K) * v a j) - (c i : K) * ∑ j, (U p j : K) * v a j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change O.subtype (U' i j) * _ = O.subtype (U i j) * _ -
          O.subtype (c i) * (O.subtype (U p j) * _)
        rw [he, map_sub, map_mul, sub_mul, mul_assoc]
      rw [transform]
      cases a using Fin.cases with
      | zero => exact sub_eq_zero.mpr (hc i hi).symm
      | succ a => rw [hz a i hi', hz a p hp', mul_zero, sub_zero]
    · refine ⟨U, S, hu, hs.trans (Nat.le_succ _), ?_⟩
      intro a i hi
      exact (h ⟨i, Finset.mem_compl.mpr hi⟩).elim

end ATG
end

section
-- ATG.ValuedCover
/-! # Confining mixed field slices to coordinate strips -/

namespace ATG

/-- A product change of integral coordinates puts all slices in the union
of three families of coordinate strips. The sum of their widths is at most
the original number of field slices. -/
theorem local_cover {K : Type} [Field K] [CharZero K] (O : ValuationSubring K) {d r : ℕ} {Z : Ix d → ℚ} (h : SlicesOver K Z r) :
    ∃ (U V W : MatO O d) (A B C : Finset (Fin d)),
      IsUnit U.det ∧ IsUnit V.det ∧ IsUnit W.det ∧
      A.card + B.card + C.card ≤ r ∧
      ∀ i : Ix d, i.1 ∉ A → i.2.1 ∉ B → i.2.2 ∉ C → localChange O U V W Z i = 0 := by
  obtain ⟨u, v, w, a, P, b, Q, c, R, hr, hZ⟩ := h
  obtain ⟨U, A, hU, hA, ha⟩ := valued_rows O a
  obtain ⟨V, B, hV, hB, hb⟩ := valued_rows O b
  obtain ⟨W, C, hW, hC, hc⟩ := valued_rows O c
  refine ⟨U, V, W, A, B, C, hU, hV, hW, (Nat.add_le_add (Nat.add_le_add hA hB) hC).trans hr, ?_⟩
  intro i hi hj hk
  unfold localChange
  simp only [hZ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have add0 {p q : K} (hp : p = 0) (hq : q = 0) : p + q = 0 := by rw [hp, hq, zero_add]
  refine add0 (add0 ?_ ?_) ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      _ = (∑ x, (U i.1 x : K) * a k x) *
          (∑ y, ∑ z, (V i.2.1 y : K) * (W i.2.2 z : K) * P k y z) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        ring
      _ = 0 := by rw [ha k i.1 hi, zero_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      _ = ∑ x, (∑ y, (V i.2.1 y : K) * b k y) *
          (∑ z, (U i.1 x : K) * (W i.2.2 z : K) * Q k x z) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        ring
      _ = 0 := by simp [hb k i.2.1 hj]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc
      _ = ∑ x, ∑ y, (∑ z, (W i.2.2 z : K) * c k z) *
          ((U i.1 x : K) * (V i.2.1 y : K) * R k x y) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        ring
      _ = 0 := by simp [hc k i.2.2 hk]

end ATG
end

section
-- ATG.ValuedTest
/-! # The finite-place test over a valuation ring -/

namespace ATG

variable {K : Type} [Field K] [CharZero K] {d b q r : ℕ} {Z G T : Ix d → ℚ}
variable (O : ValuationSubring K)

private theorem local_scale {m n : ℕ}
    (h : ∀ x, ∃ z : ℤ, (2 : ℚ)^n * T x = (2 : ℚ)^m * (z : ℚ))
    (U V W : MatO O d) (i : Ix d) :
    ∃ z : O, (2 : K)^n * localChange O U V W T i = (2 : K)^m * (z : K) := by
  choose z hz using h
  refine ⟨∑ x : Ix d, U i.1 x.1 * V i.2.1 x.2.1 * W i.2.2 x.2.2 * (z x : O), ?_⟩
  change _ = (2 : K)^m * O.subtype _
  unfold localChange
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hh := congrArg (fun a : ℚ => (a : K)) (hz x)
  push_cast at hh
  simp only [map_mul, map_intCast, ValuationSubring.subtype_apply]
  rw [mul_left_comm ((2 : K)^n) _ (T x : K), hh]
  ring

private theorem local_add (U V W : MatO O d) (i : Ix d) :
    localChange O U V W (Z + G) i =
      localChange O U V W Z i + localChange O U V W G i := by
  simp only [localChange, Pi.add_apply, Rat.cast_add, mul_add, Finset.sum_add_distrib]

theorem valued_test (hZ : Grid b Z) (hG : Multiple q G) (hr : SlicesOver K Z r)
    (s : ℝ) (hs : 0 < s) (p : Fin d → ℝ)
    (hpre : ∀ k : ℕ, k ≤ d →
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), p i) = min 1 ((k : ℝ) / s)) :
    ValuedLower O (Z + G) p ((q : ℝ) - (q + (b:ℝ)) * (r / s)) := by
  obtain ⟨U,V,W,A,B,C,hu,hv,hw,hcard,hzero⟩ := local_cover O hr
  let out (i : Ix d) := i.1 ∉ A ∧ i.2.1 ∉ B ∧ i.2.2 ∉ C
  let m (i : Ix d) := if i.1 ∉ A ∧ i.2.1 ∉ B ∧ i.2.2 ∉ C then q else 0
  let n (i : Ix d) := if i.1 ∉ A ∧ i.2.1 ∉ B ∧ i.2.2 ∉ C then 0 else b
  refine ⟨U,V,W,m,n,hu,hv,hw,?_,?_⟩
  · intro i
    by_cases hi : out i
    · unfold out at hi
      simp only [m, n, if_pos hi, local_add, hzero i hi.1 hi.2.1 hi.2.2, zero_add]
      exact local_scale O (T := G) (m := q) (n := 0) (by simpa [Multiple] using hG) U V W i
    · unfold out at hi
      simp only [m, n, if_neg hi]
      exact local_scale O (T := Z + G) (m := 0) (n := b)
        (by simpa [Grid] using grid_add hZ hG) U V W i
  · rintro P ⟨hp, ht, hmaj⟩
    refine strip_bound P (fun i => (m i : ℝ) - n i) s b q hs (by positivity)
      (by positivity) hp ht ((cap_iff s p hpre P hp ht).mp hmaj) A B C hcard ?_ ?_
    · intro i
      by_cases hi : out i <;> unfold out at hi <;> simp [m, n, hi]
      exact le_trans (neg_nonpos.mpr (Nat.cast_nonneg b)) (Nat.cast_nonneg q)
    · intro i ha hb hc
      simp [m, n, ha, hb, hc]

end ATG
end

section
-- ATG.Transfer
/-! # Specialization of complex slice decompositions

All coefficients of a finite complex decomposition lie in a single
finitely generated nonzero ℚ-algebra. A maximal ideal gives a residue
field finite over ℚ by Zariski's lemma. That field embeds into any
algebraically closed field of characteristic zero. Applying the composite
to the slice identity preserves all rational entries and all three counts.
-/

namespace ATG

private theorem residue_emb (K L : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra ℚ L] [Algebra.FiniteType ℚ L] :
    Nonempty (L →ₐ[ℚ] K) := by
  have := finite_of_finite_type_of_isJacobsonRing ℚ L
  exact ⟨IsAlgClosed.lift⟩

private theorem specialize (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (S : Subalgebra ℚ ℂ) [Algebra.FiniteType ℚ S] :
    Nonempty (S →ₐ[ℚ] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  letI := Ideal.Quotient.field m
  obtain ⟨g⟩ := residue_emb K (S ⧸ m)
  exact ⟨g.comp (Ideal.Quotient.mkₐ ℚ m)⟩

/-- An arbitrary complex slice decomposition of a rational tensor specializes
to a decomposition over K with exactly the same number of terms per leg. -/
theorem transfer_slices {d r : ℕ} {Z : Ix d → ℚ}
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (h : SlicesOver ℂ Z r) : SlicesOver K Z r := by
  obtain ⟨u, v, w, a, A, b, B, c, C, hsize, heq⟩ := h
  let s : Set ℂ :=
    Set.range (fun t : Fin u × Fin d => a t.1 t.2) ∪
    (Set.range (fun t : Fin u × Fin d × Fin d => A t.1 t.2.1 t.2.2) ∪
    (Set.range (fun t : Fin v × Fin d => b t.1 t.2) ∪
    (Set.range (fun t : Fin v × Fin d × Fin d => B t.1 t.2.1 t.2.2) ∪
    (Set.range (fun t : Fin w × Fin d => c t.1 t.2) ∪
     Set.range (fun t : Fin w × Fin d × Fin d => C t.1 t.2.1 t.2.2)))))
  have hs : s.Finite := by
    unfold s
    repeat' first | apply Set.Finite.union | exact Set.finite_range _
  let S := Algebra.adjoin ℚ s
  haveI : Algebra.FiniteType ℚ S := S.fg_iff_finiteType.mp
    (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  obtain ⟨f⟩ := specialize K S
  let a' (k : Fin u) (i : Fin d) : S := ⟨a k i,
    Algebra.subset_adjoin (Or.inl ⟨(k,i), rfl⟩ : a k i ∈ s)⟩
  let A' (k : Fin u) (i j : Fin d) : S := ⟨A k i j,
    Algebra.subset_adjoin (Or.inr (.inl ⟨(k,i,j), rfl⟩) : A k i j ∈ s)⟩
  let b' (k : Fin v) (i : Fin d) : S := ⟨b k i,
    Algebra.subset_adjoin (Or.inr (.inr (.inl ⟨(k,i), rfl⟩)) : b k i ∈ s)⟩
  let B' (k : Fin v) (i j : Fin d) : S := ⟨B k i j,
    Algebra.subset_adjoin (Or.inr (.inr (.inr (.inl ⟨(k,i,j), rfl⟩))) : B k i j ∈ s)⟩
  let c' (k : Fin w) (i : Fin d) : S := ⟨c k i,
    Algebra.subset_adjoin (Or.inr (.inr (.inr (.inr (.inl ⟨(k,i), rfl⟩)))) : c k i ∈ s)⟩
  let C' (k : Fin w) (i j : Fin d) : S := ⟨C k i j,
    Algebra.subset_adjoin (Or.inr (.inr (.inr (.inr (.inr ⟨(k,i,j), rfl⟩)))) : C k i j ∈ s)⟩
  refine ⟨u, v, w,
    (fun k i => f (a' k i)), (fun k i j => f (A' k i j)),
    (fun k i => f (b' k i)), (fun k i j => f (B' k i j)),
    (fun k i => f (c' k i)), (fun k i j => f (C' k i j)), hsize, ?_⟩
  intro x
  have lifted : algebraMap ℚ S (Z x) =
      (∑ k, a' k x.1 * A' k x.2.1 x.2.2) +
      (∑ k, b' k x.2.1 * B' k x.1 x.2.2) +
      (∑ k, c' k x.2.2 * C' k x.1 x.2.1) := by
    apply (show Function.Injective S.val from fun _ _ h => Subtype.ext h)
    simp only [AlgHom.commutes, map_add, map_sum, map_mul]
    exact heq x
  have e := congrArg f lifted
  simp only [AlgHom.commutes, map_add, map_sum, map_mul] at e
  exact e

end ATG
end

section
-- ATG.RankOver
/-! # The minimum slice count over a field -/

namespace ATG

variable (K : Type) [Field K] [CharZero K]

/-- Slicing along the first coordinate gives a decomposition into `d` terms. -/
theorem slicesOver_dim {d : ℕ} (Z : Ix d → ℚ) : SlicesOver K Z d := by
  refine ⟨d, 0, 0, (fun k x => if k = x then 1 else 0),
    (fun k y z => Z (k, y, z)), 0, 0, 0, 0, le_rfl, ?_⟩
  intro x
  simp

private theorem slicesOver_nonempty {d : ℕ} (Z : Ix d → ℚ) : ∃ r, SlicesOver K Z r :=
  ⟨d, slicesOver_dim K Z⟩

/-- The minimum number of slices over K, allowing any mixture of directions. -/
noncomputable def sliceRankOver {d : ℕ} (Z : Ix d → ℚ) : ℕ := by
  classical
  exact Nat.find (slicesOver_nonempty K Z)

theorem sliceRankOver_spec {d : ℕ} (Z : Ix d → ℚ) : SlicesOver K Z (sliceRankOver K Z) := by
  classical
  exact Nat.find_spec (slicesOver_nonempty K Z)

theorem sliceRankOver_le_iff {d r : ℕ} {Z : Ix d → ℚ} :
    sliceRankOver K Z ≤ r ↔ SlicesOver K Z r := by
  classical
  constructor
  · intro h
    obtain ⟨u, v, w, a, A, b, B, c, C, h₁, h₂⟩ := sliceRankOver_spec K Z
    exact ⟨u, v, w, a, A, b, B, c, C, h₁.trans h, h₂⟩
  · exact Nat.find_min' (slicesOver_nonempty K Z)

theorem sliceRankOver_le_dim {d : ℕ} (Z : Ix d → ℚ) : sliceRankOver K Z ≤ d :=
  (sliceRankOver_le_iff K).mpr (slicesOver_dim K Z)

end ATG
end

section
-- ATG.Projection
/-!
# Projecting the diagonal onto the support of a perturbation

The invariant numerator is half the sum of the energy of the perturbation
and the energy of the diagonal minus the squared distance. It bounds the
overlap of the coordinatewise magnitudes from below in *every* product
unitary basis. Cauchy–Schwarz only uses coordinates where the perturbation
has nonzero entries.
-/

namespace ATG

open scoped Classical

private theorem support_cs {d : ℕ} (Y B : Ix d → ℂ) (h D : ℝ)
    (he : h = (∑ i, ‖Y i‖ ^ 2) - ∑ i, ‖Y i - B i‖ ^ 2)
    (hD : D = ∑ i, ‖B i‖ ^ 2) (hh : 0 < h) :
    ((D + h) / 2) ^ 2 ≤
      (∑ i ∈ Finset.univ.filter (fun i => B i ≠ 0), ‖Y i‖ ^ 2) * D := by
  have hD0 : 0 ≤ D := hD.symm ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum : (∑ i, (‖Y i‖ ^ 2 + ‖B i‖ ^ 2 - 2 * (‖Y i‖ * ‖B i‖))) ≤
      ∑ i, ‖Y i - B i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show ‖Y i‖ ^ 2 + ‖B i‖ ^ 2 - 2 * (‖Y i‖ * ‖B i‖) =
        (‖Y i‖ - ‖B i‖) ^ 2 by ring, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hprod : (D + h) / 2 ≤ ∑ i, ‖Y i‖ * ‖B i‖ := by
    linarith only [he, hD, hsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (fun i => B i ≠ 0))
    (fun i => ‖Y i‖) (fun i => ‖B i‖)
  have h1 : (∑ i ∈ Finset.univ.filter (fun i => B i ≠ 0), ‖Y i‖ * ‖B i‖) =
      ∑ i, ‖Y i‖ * ‖B i‖ := by
    exact Finset.sum_filter_of_ne fun i _ hi hzero => hi (by simp [hzero])
  have h2 : (∑ i ∈ Finset.univ.filter (fun i => B i ≠ 0), ‖B i‖ ^ 2) = D := by
    rw [hD]
    exact Finset.sum_filter_of_ne fun i _ hi hzero => hi (by simp [hzero])
  rw [h1, h2] at hcs
  exact (pow_le_pow_left₀ (by linarith : 0 ≤ (D + h) / 2) hprod 2).trans hcs

/-- A basis-independent lower bound on energy retained after restricting
the unperturbed diagonal to the support of the transformed perturbed tensor. -/
theorem projection {d : ℕ} (B : Ix d → ℂ) (h D : ℝ)
    (he : h = (d : ℝ) - ∑ i, ‖diagC d i - B i‖ ^ 2)
    (hD : D = ∑ i, ‖B i‖ ^ 2) (hh : 0 < h) :
    let s := ((D + h) / 2) ^ 2 / D
    0 < D ∧ h ≤ s ∧ s ≤ (d : ℝ) ∧ (D + h) / 2 ≤ Real.sqrt s * Real.sqrt D ∧
      ∀ U V W : MatC d, UnitaryC U → UnitaryC V → UnitaryC W →
      s ≤ ∑ i ∈ Finset.univ.filter (fun i => rotate U V W B i ≠ 0),
        ‖rotate U V W (diagC d) i‖ ^ 2 := by
  have hD0 : 0 ≤ D := hD.symm ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := support_cs (diagC d) B h D (by rw [diag_energy, he]) hD hh
  have hp : 0 < D := by
    by_contra! hn
    have hz := le_antisymm hn hD0
    rw [hz, mul_zero] at hcs
    exact not_le_of_gt (sq_pos_of_pos (by linarith : 0 < (0 + h) / 2)) hcs
  have hle : h ≤ ((D + h) / 2) ^ 2 / D := by
    apply (le_div_iff₀ hp).mpr
    linarith only [sq_nonneg (D - h)]
  refine ⟨hp, hle, ?_, ?_, ?_⟩
  · apply ((div_le_iff₀ hp).mpr hcs).trans
    rw [← diag_energy d]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  · rw [← Real.sqrt_mul (hh.le.trans hle), div_mul_cancel₀ _ hp.ne',
      Real.sqrt_sq (by linarith : 0 ≤ (D + h) / 2)]
  · intro U V W hu hv hw
    apply (div_le_iff₀ hp).mpr
    apply support_cs _ _ h D _ _ hh
    · have hrot := rotate_energy hu hv hw (diagC d - B)
      rw [rotate_sub] at hrot
      simp only [Pi.sub_apply] at hrot
      rw [rotate_energy hu hv hw, diag_energy, hrot, he]
    · rw [rotate_energy hu hv hw, hD]

end ATG
end

section
-- ATG.Compact
/-!
# The sharp Archimedean support argument

At a fixed product basis, restrict the diagonal tensor's squared moduli to
the support of the perturbed tensor. Normalize once and keep the probability
law fixed on a neighborhood. All relevant logarithms there have nonzero
arguments. Compactness supplies a uniform bound on the minimum cost.
-/

open Filter Topology

namespace ATG
noncomputable section

variable {d : ℕ}

private theorem entry_cont (i j : Fin d) :
    Continuous (fun U : MatC d => U i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem compactUnit (d : ℕ) : IsCompact {U : MatC d | UnitaryC U} := by
  apply (isCompact_closedBall (0 : MatC d) 1).of_isClosed_subset
  · simp only [UnitaryC, Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun v => isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
    · exact continuous_finset_sum _ fun i _ =>
        (continuous_finset_sum _ fun j _ => (entry_cont i j).mul continuous_const).norm.pow 2
    · exact continuous_finset_sum _ fun j _ => (entry_cont i j).norm.pow 2
  · intro U hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hu.2 i]
      exact Finset.single_le_sum (f := fun k => ‖U i k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).mp h)

private abbrev Triple (d : ℕ) := MatC d × MatC d × MatC d

private def evalAt (T : Ix d → ℚ) (x : Triple d) :=
  rotate x.1 x.2.1 x.2.2 (liftC T)

private theorem evalAt_cont (T : Ix d → ℚ) (i : Ix d) :
    Continuous (fun x : Triple d => evalAt T x i) := by
  unfold evalAt rotate
  apply continuous_finset_sum
  intro a _
  refine ((entry_cont i.1 a).comp continuous_fst).mul ?_
  apply continuous_finset_sum
  intro b _
  refine ((entry_cont i.2.1 b).comp (continuous_fst.comp continuous_snd)).mul ?_
  apply continuous_finset_sum
  intro c _
  exact ((entry_cont i.2.2 c).comp (continuous_snd.comp continuous_snd)).mul continuous_const

private theorem local_cost (T : Ix d → ℚ) (x : Triple d) (P : Ix d → ℝ)
    (hs : OnSupport (evalAt T x) P) :
    ∀ᶠ y in 𝓝 x, OnSupport (evalAt T y) P ∧
      cost (evalAt T y) P ≤ cost (evalAt T x) P + 1 := by
  have he : ∀ᶠ y in 𝓝 x, OnSupport (evalAt T y) P := by
    unfold OnSupport
    apply eventually_all.mpr
    intro i
    by_cases h : P i = 0
    · exact Eventually.of_forall fun _ _ => h
    have hn : ‖evalAt T x i‖ ≠ 0 := fun h0 => h (hs i h0)
    exact ((evalAt_cont T i).norm.continuousAt.eventually_ne hn).mono fun _ hy hy0 =>
      (hy hy0).elim
  have hc : ContinuousAt (fun y => cost (evalAt T y) P) x := by
    unfold ContinuousAt cost
    apply tendsto_finset_sum
    intro i _
    by_cases h : P i = 0
    · simp only [h, zero_mul]
      exact tendsto_const_nhds
    have hn : ‖evalAt T x i‖ ^ 2 ≠ 0 := pow_ne_zero _ (fun h0 => h (hs i h0))
    have hd : ContinuousAt (fun y => P i / ‖evalAt T y i‖ ^ 2) x :=
      continuousAt_const.div₀ ((evalAt_cont T i).norm.continuousAt.pow 2) hn
    exact (continuousAt_const.mul (hd.log (div_ne_zero h hn))).tendsto
  exact he.and ((hc.tendsto.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le)

private theorem compact_cost (T : Ix d → ℚ) (p : Fin d → ℝ)
    (h : ∀ x : Triple d, UnitaryC x.1 → UnitaryC x.2.1 → UnitaryC x.2.2 →
      ∃ P, Law p P ∧ OnSupport (evalAt T x) P) : ArchFinite T p := by
  let good (S : Set (Triple d)) := ∃ K : ℝ, ∀ x ∈ S, ∃ P,
    Law p P ∧ OnSupport (evalAt T x) P ∧ cost (evalAt T x) P ≤ K
  have hc := (compactUnit d).prod ((compactUnit d).prod (compactUnit d))
  have hg : good ({U | UnitaryC U} ×ˢ {V | UnitaryC V} ×ˢ {W | UnitaryC W}) := by
    refine hc.induction_on (p := good) ⟨0, fun _ hx => hx.elim⟩ ?_ ?_ ?_
    · rintro A B hAB ⟨K, hK⟩
      exact ⟨K, fun x hx => hK x (hAB hx)⟩
    · rintro A B ⟨K, hK⟩ ⟨L, hL⟩
      refine ⟨max K L, ?_⟩
      rintro x (hx | hx)
      · obtain ⟨P, hP, hS, hcP⟩ := hK x hx
        exact ⟨P, hP, hS, hcP.trans (le_max_left _ _)⟩
      · obtain ⟨P, hP, hS, hcP⟩ := hL x hx
        exact ⟨P, hP, hS, hcP.trans (le_max_right _ _)⟩
    · intro x hx
      obtain ⟨P, hP, hS⟩ := h x hx.1 hx.2.1 hx.2.2
      let K := cost (evalAt T x) P + 1
      refine ⟨{y | OnSupport (evalAt T y) P ∧ cost (evalAt T y) P ≤ K},
        mem_nhdsWithin_of_mem_nhds (local_cost T x P hS), K, ?_⟩
      exact fun _ hy => ⟨P, hP, hy⟩
  obtain ⟨K, hK⟩ := hg
  exact ⟨K, fun U V W hU hV hW => hK (U, V, W) ⟨hU, hV, hW⟩⟩

/-- The diagonal support-mass criterion gives the exact marginal cap without
an arbitrarily small slack or a loss in the squared distance. -/
theorem sharp_arch {d : ℕ} (T : Ix d → ℚ) (s : ℝ) (hs : 0 < s) (p : Fin d → ℝ)
    (hpre : ∀ k : ℕ, k ≤ d →
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), p i) = min 1 ((k : ℝ) / s))
    (hsupp : ∀ U V W : MatC d, UnitaryC U → UnitaryC V → UnitaryC W →
      s ≤ ∑ i ∈ Finset.univ.filter (fun i => rotate U V W (liftC T) i ≠ 0),
        ‖rotate U V W (diagC d) i‖ ^ 2) :
    ArchFinite T p := by
  apply compact_cost
  rintro ⟨U, V, W⟩ hu hv hw
  let A := rotate U V W (liftC T)
  let Y := rotate U V W (diagC d)
  let w (i : Ix d) := if A i ≠ 0 then ‖Y i‖ ^ 2 else 0
  let Wt := ∑ i, w i
  have hwt : s ≤ Wt := by
    have hm := hsupp U V W hu hv hw
    rw [Finset.sum_filter] at hm
    exact hm
  have hpos := hs.trans_le hwt
  let P (i : Ix d) := w i / Wt
  have hnn (i : Ix d) : 0 ≤ P i := by
    apply div_nonneg _ hpos.le
    dsimp only [w]
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hsum (S : Finset (Ix d)) : (∑ i ∈ S, P i) = (∑ i ∈ S, w i) / Wt := by
    simp only [P, div_eq_mul_inv, Finset.sum_mul]
  have hone : (∑ i, P i) = 1 := (hsum _).trans (div_self hpos.ne')
  refine ⟨P, ⟨hnn, hone, (cap_iff s p hpre P hnn hone).mpr ?_⟩, ?_⟩
  · intro a
    have hfib : (∑ i ∈ fiber a, w i) ≤ 1 := by
      refine le_trans ?_ (rotate_fiber hu hv hw a).le
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [w, Y]
      split
      · exact le_rfl
      · exact sq_nonneg _
    rw [hsum]
    exact (div_le_div_of_nonneg_right hfib hpos.le).trans
      (div_le_div_of_nonneg_left zero_le_one hs hwt)
  · intro i hi
    have hzero : A i = 0 := norm_eq_zero.mp hi
    simp [P, w, hzero]

end
end ATG
end

section
-- ATG.SharpScalar
/-! # The sharper finite bound from the projection estimate -/

namespace ATG

/-- Multiply the logarithmic loss by the projection mass `s`. -/
private theorem log_loss (r q b D s : ℝ) (hD : 0 < D) (hs : 0 < s)
    (hh : -Real.log D + 2 * Real.log 2 * (q - (q+b)*(r/s)) ≤ -Real.log s) :
    Real.log 2 * (q * s - (q+b) * r) ≤ (Real.sqrt D - Real.sqrt s) * Real.sqrt s := by
  have hD' := Real.sqrt_pos_of_pos hD
  have hs' := Real.sqrt_pos_of_pos hs
  have hlog := Real.log_le_sub_one_of_pos (div_pos hD' hs')
  rw [Real.log_div hD'.ne' hs'.ne', Real.log_sqrt hD.le, Real.log_sqrt hs.le] at hlog
  have bound : Real.log 2 * (q - (q+b)*(r/s)) ≤ Real.sqrt D / Real.sqrt s - 1 := by
    linarith only [hlog, hh]
  calc
    _ = Real.log 2 * (q - (q+b)*(r/s)) * s := by
      rw [mul_assoc, sub_mul, mul_assoc (q+b), div_mul_cancel₀ _ hs.ne']
    _ ≤ (Real.sqrt D / Real.sqrt s - 1) * s := mul_le_mul_of_nonneg_right bound hs.le
    _ = (Real.sqrt D - Real.sqrt s) * Real.sqrt s := by
      calc
        _ = (Real.sqrt D / Real.sqrt s - 1) * (Real.sqrt s * Real.sqrt s) := by
          rw [← pow_two, Real.sq_sqrt hs.le]
        _ = _ := by rw [← mul_assoc, sub_mul, div_mul_cancel₀ _ hs'.ne', one_mul]

/-- The projection estimate bounds the square loss. The remaining linear
term is absorbed by completing the square. Here `e` is the squared relative
error and `D` is the squared norm of the perturbed tensor. -/
theorem sharp_scalar (r d q b e D s : ℝ) (hd : 0 < d) (hq : 0 < q) (hb : 0 ≤ b)
    (he : 0 ≤ e) (he1 : e < 1) (hD : 0 < D)
    (hs : d*(1-e) ≤ s) (hsd : s ≤ d)
    (hcross : (D + d*(1-e))/2 ≤ Real.sqrt s * Real.sqrt D)
    (hh : -Real.log D + 2 * Real.log 2 * (q - (q+b)*(r/s)) ≤ -Real.log s) :
    d * q / (q+b) * (1 - e - 1 / (4 * (q * Real.log 2)^2)) ≤ r := by
  have hfrac : 0 < 1 - e ∧ 1 - e ≤ 1 := ⟨sub_pos.mpr he1, sub_le_self _ he⟩
  have hs' : 0 < s := (mul_pos hd hfrac.1).trans_le hs
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < q * Real.log 2 := mul_pos hq hl
  have hqb := add_pos_of_pos_of_nonneg hq hb
  have hlog := log_loss r q b D s hD hs' hh
  have hloss : d*(1-e) + (Real.sqrt D - Real.sqrt s)^2 ≤ s := by
    rw [sub_sq, Real.sq_sqrt hD.le, Real.sq_sqrt hs'.le]
    linarith only [hcross]
  have hsq := sq_nonneg (2 * (q * Real.log 2) * (Real.sqrt D - Real.sqrt s) - Real.sqrt s)
  rw [sub_sq, Real.sq_sqrt hs'.le] at hsq
  have hclear : 4 * (q * Real.log 2)^2 * (d * (1 - e)) - d ≤
      r * (4 * (q * Real.log 2) * Real.log 2 * (q+b)) := by
    linarith only [hsd, hsq, mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4 * (q * Real.log 2)),
      mul_le_mul_of_nonneg_left hloss (by positivity : 0 ≤ 4 * (q * Real.log 2)^2)]
  calc
    _ = (4 * (q * Real.log 2)^2 * (d * (1-e)) - d) /
        (4 * (q * Real.log 2) * Real.log 2 * (q+b)) := by
      field_simp
      ring
    _ ≤ r := (div_le_iff₀ (by positivity)).mpr hclear

end ATG
end

section
-- ATG.Complex
/-! # Complex slice rank, the projection bound and the asymptotic statement

All tensors Z and G have rational entries. The slice terms in this file
may have arbitrary complex coefficients, including transcendental numbers.
The external input is the valuation-ring form of the one-prime height test.
-/

namespace ATG
open Filter Topology
noncomputable section

/-- Apply the common height estimate to one marginal profile. -/
theorem compare_costs (H : HeightInputAC) {d b q : ℕ} {Z G : Ix d → ℚ}
    (hd : 0 < d) (hz : Grid b Z) (hg : Multiple q G) (ht : Z + G ≠ 0)
    (D s : ℝ) (hD : 0 < D) (hs : 0 < s) (hsd : s ≤ (d : ℝ))
    (hb : (∑ i, ‖liftC (Z + G) i‖ ^ 2) ≤ D)
    (ha : ∀ p : Fin d → ℝ,
      (∀ k : ℕ, k ≤ d →
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), p i) = min 1 ((k : ℝ) / s)) →
      ArchFinite (Z + G) p) :
    -Real.log D + 2 * Real.log 2 *
      ((q : ℝ) - (q + (b : ℝ)) * ((sliceRankOver ℂ Z : ℝ) / s)) ≤ -Real.log s := by
  obtain ⟨O, _, hO⟩ := H
  obtain ⟨p,hmono,hpos,hsum,hent,hpre⟩ := cap_exists s hs hsd
  have hr := transfer_slices LocalField₂ (sliceRankOver_spec ℂ Z)
  have htwo := valued_test O hz hg hr s hs p hpre
  have hh := hO (Z + G) p _ _ hd ht (grid_add hz hg)
    hmono hpos hsum (ha p hpre) (arch_lower p _ hD hb) htwo
  exact hh.trans (by linarith only [hent])

/-- The finite bound in the original note, for all three mixed directions.
The error variable is squared. -/
theorem sharp_bound (H : HeightInputAC) {d b q : ℕ} {Z G : Ix d → ℚ}
    (hd : 0 < d) (hq : 0 < q) (hz : Grid b Z) (hg : Multiple q G) :
    (d : ℝ) * q / (q + (b : ℝ)) *
      (1 - errorSq (Z + G) - 1 / (4 * ((q : ℝ) * Real.log 2)^2)) ≤
      (sliceRankOver ℂ Z : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  by_cases he1 : errorSq (Z + G) < 1
  · let h := (d : ℝ) * (1 - errorSq (Z + G))
    let D := ∑ i, ‖liftC (Z + G) i‖ ^ 2
    let s := ((D + h) / 2)^2 / D
    have hh : 0 < h := mul_pos hd' (sub_pos.mpr he1)
    have he : h = (d : ℝ) - ∑ i, ‖diagC d i - liftC (Z + G) i‖ ^ 2 := by
      rw [error_identity hd]
      unfold h
      ring
    obtain ⟨hD,hs,hsd,hcross,hsupp⟩ := projection (liftC (Z + G)) h D he rfl hh
    have hs' : 0 < s := hh.trans_le hs
    have hne : Z + G ≠ 0 := by
      intro hzero
      unfold D at hD
      rw [hzero] at hD
      simp [liftC] at hD
    have hcomp := compare_costs H hd hz hg hne D s hD hs' hsd le_rfl
      (fun p hp => sharp_arch _ s hs' p hp hsupp)
    exact sharp_scalar _ _ _ _ _ D s hd' (by positivity) (by positivity)
      (error_nonneg _) he1 hD hs hsd hcross hcomp
  · apply le_trans _ (Nat.cast_nonneg _)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact sub_nonpos.mpr ((sub_nonpos.mpr (not_lt.mp he1)).trans (by positivity))

/-- An estimate which remains effective even when q is fixed. -/
theorem complex_bound (H : HeightInputAC) {d b q : ℕ} {Z G : Ix d → ℚ}
    (hd : 0 < d) (hq : 0 < q) (hz : Grid b Z) (hg : Multiple q G)
    (hsmall : 4 * errorSq (Z + G) < 1) :
    let e := errorSq (Z + G)
    (1 - 4 * e) *
      (1 - (Real.log (((1 + Real.sqrt e) ^ 2) / (1 - 4 * e)) /
        (2 * Real.log 2)) / (q : ℝ)) ≤
    (1 + (b : ℝ) / q) * ((sliceRankOver ℂ Z : ℝ) / d) := by
  let e := errorSq (Z + G)
  let s := (d : ℝ) * (1 - 4 * e)
  let D := (d : ℝ) * (1 + Real.sqrt e) ^ 2
  have he : 0 ≤ e := error_nonneg _
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := mul_pos hd' (sub_pos.mpr hsmall)
  have hD : 0 < D := by unfold D; positivity
  have hsd : s ≤ (d : ℝ) := mul_le_of_le_one_right hd'.le (sub_le_self _ (by positivity))
  have hfit : s ≤ (d : ℝ) - 4 * ∑ i, ‖diagC d i - liftC (Z + G) i‖ ^ 2 := by
    rw [error_identity hd]
    unfold s e
    exact le_of_eq (by ring)
  have hcomp := compare_costs H hd hz hg (small_error_ne_zero hd _ hsmall) D s hD hs hsd
    (energy_bound (liftC (Z + G)) e he (error_identity hd _))
    (fun p hp => arch_test s hs p hp hfit)
  exact rearrange _ _ _ _ e hd' (by positivity) he hsmall hcomp

/-- With the one-prime height inequality as input, the actual minimum
complex slice count divided by the dimension tends to one. -/
theorem complex_open_question_one (H : HeightInputAC)
    (d b q : ℕ → ℕ) (Z G : (n : ℕ) → Ix (d n) → ℚ)
    (hd : ∀ n, 0 < d n) (hq : ∀ n, 0 < q n)
    (hZ : ∀ n, Grid (b n) (Z n)) (hG : ∀ n, Multiple (q n) (G n))
    (hβ : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (hε : Tendsto (fun n => residualNorm (Z n) (G n) / Real.sqrt (d n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => (sliceRankOver ℂ (Z n) : ℝ) / d n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => errorSq (Z n + G n)) atTop (𝓝 0) := by
    simpa only [relative_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using hε.pow 2
  have hlow := asymptotic (fun n => sliceRankOver ℂ (Z n)) (fun n => d n) (fun n => q n)
    (fun n => b n) (fun n => errorSq (Z n + G n))
    (fun n => by change (1 : ℝ) ≤ (q n : ℝ); exact_mod_cast (show 1 ≤ q n from hq n)) (fun n => Nat.cast_nonneg _)
    hβ ht (fun n => complex_bound H (hd n) (hq n) (hZ n) (hG n))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hlow ((1 - a) / 2) (by linarith)] with n hn
    linarith
  · intro a ha
    apply Eventually.of_forall
    intro n
    have hd' : 0 < (d n : ℝ) := by exact_mod_cast hd n
    exact lt_of_le_of_lt ((div_le_one hd').mpr (by exact_mod_cast sliceRankOver_le_dim ℂ (Z n))) ha

/-- Same specialization as the note, lower bound only. The error in this
statement is squared, so its ceiling is 10⁻⁶. -/
theorem complex_lower_9900 (H : HeightInputAC) {Z G : Ix 10000 → ℚ}
    (hZ : Grid 10 Z) (hG : Multiple 990 G)
    (hε : errorSq (Z + G) ≤ 1 / 1000000) : 9900 ≤ sliceRankOver ℂ Z := by
  apply example_lower _ _ (error_nonneg _) hε
  have hf := complex_bound H (by decide) (by decide) hZ hG (by linarith)
  simp only [Nat.cast_ofNat] at hf
  exact hf

end
end ATG
end

section
-- ATG.Lift
/-! # Passage from integral to valuation-ring tests

A unimodular integer matrix stays invertible over any valuation ring.
Every divisibility witness used by the rational test maps into that ring.
Consequently the same height premise suffices in both versions.
-/

namespace ATG

variable {K : Type} [Field K] [CharZero K] {d : ℕ}

private theorem lift_test (O : ValuationSubring K) {T : Ix d → ℚ}
    {p : Fin d → ℝ} {g : ℝ} (h : TwoLower T p g) : ValuedLower O T p g := by
  obtain ⟨U, V, W, m, n, hu, hv, hw, hz, hcost⟩ := h
  let f := Int.castRingHom O
  have det (A : MatZ d) (ha : IsUnit A.det) : IsUnit (f.mapMatrix A).det := by
    rw [← f.map_det]
    exact ha.map f
  refine ⟨f.mapMatrix U, f.mapMatrix V, f.mapMatrix W, m, n,
    det U hu, det V hv, det W hw, ?_, hcost⟩
  intro i
  obtain ⟨z, hz⟩ := hz i
  refine ⟨(z : O), ?_⟩
  have cast (t : ℤ) : ((t : O) : K) = (t : K) := map_intCast O.subtype t
  have e := congrArg (fun t : ℚ => (t : K)) hz
  unfold change at e
  push_cast at e
  unfold localChange
  simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, cast]
  exact e

/-- The local comparison over the algebraic closure implies the integral
test form used for rational slices. -/
theorem rational_input (H : HeightInputAC) : HeightInput := by
  obtain ⟨O, _, H⟩ := H
  intro d b T p a g hd ht hg hmono hp hsum hfin hinf htwo
  exact H T p a g hd ht hg hmono hp hsum hfin hinf (lift_test O htwo)

end ATG
end

section
-- ATG.Result
/-! # Final statements. The same external hypothesis suffices throughout. -/

namespace ATG
open Filter Topology

/-- The answer to Dugongue, Open Question 1, under the stated one-prime
case of the common-marginal height theorem. No scaled-error assumption. -/
theorem answer (H : CommonMarginalHeight)
    (d b q : ℕ → ℕ) (Z G : (n : ℕ) → Ix (d n) → ℚ)
    (hd : ∀ n, 0 < d n) (hq : ∀ n, 0 < q n)
    (hZ : ∀ n, Grid (b n) (Z n)) (hG : ∀ n, Multiple (q n) (G n))
    (hβ : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (hε : Tendsto (fun n => residualNorm (Z n) (G n) / Real.sqrt (d n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => (sliceRank (Z n) : ℝ) / d n) atTop (𝓝 1) ∧
    Tendsto (fun n => (sliceRankOver ℂ (Z n) : ℝ) / d n) atTop (𝓝 1) := by
  have hc := from_common_height H
  exact ⟨open_question_one (rational_input hc) d b q Z G hd hq hZ hG hβ hε,
    complex_open_question_one hc d b q Z G hd hq hZ hG hβ hε⟩

/-- Original finite-dimensional estimate for the minimum complex slice count. -/
theorem finite_estimate (H : CommonMarginalHeight) {d b q : ℕ} {Z G : Ix d → ℚ}
    (hd : 0 < d) (hq : 0 < q) (hz : Grid b Z) (hg : Multiple q G) :
    (d : ℝ) * q / (q + (b : ℝ)) *
      (1 - errorSq (Z + G) - 1 / (4 * ((q : ℝ) * Real.log 2)^2)) ≤
      (sliceRankOver ℂ Z : ℝ) :=
  sharp_bound (from_common_height H) hd hq hz hg

/-- An example with exact rational inputs. This proves the lower bound. -/
theorem example_9900 (H : CommonMarginalHeight) {Z G : Ix 10000 → ℚ}
    (hZ : Grid 10 Z) (hG : Multiple 990 G)
    (hε : errorSq (Z + G) ≤ 1 / 1000000) :
    9900 ≤ sliceRank Z ∧ 9900 ≤ sliceRankOver ℂ Z := by
  have hc := from_common_height H
  exact ⟨lower_9900 (rational_input hc) hZ hG hε, complex_lower_9900 hc hZ hG hε⟩

end ATG
end

section
-- ATG
/-! # Audit. Read the explicit premise as well as the dependencies. -/
#print ATG.CommonMarginalHeight
#check ATG.answer
#check ATG.finite_estimate
#check ATG.example_9900
#print axioms ATG.integral_rows
#print axioms ATG.slice_cover
#print axioms ATG.transfer_slices
#print axioms ATG.valued_rows
#print axioms ATG.valued_test
#print axioms ATG.rotate_fiber
#print axioms ATG.archCertificate
#print axioms ATG.projection
#print axioms ATG.sharp_arch
#print axioms ATG.from_common_height
#print axioms ATG.answer
#print axioms ATG.finite_estimate
#print axioms ATG.example_9900
end
