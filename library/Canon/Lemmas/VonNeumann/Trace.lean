import Canon.Subfactor.Factor
import Canon.Lemmas.VonNeumann.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic

/-!
# Elementary properties of traces on von Neumann algebras

Consequences of `VonNeumannAlgebra.IsTrace M τ`: on `M` the functional `τ` is additive,
homogeneous, compatible with adjoints, positive and bounded by the operator norm, and every
isometry of `M` is unitary.
-/

open scoped ComplexConjugate ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- For a square-summable family of vectors, the inner products `⟪y (ξ n), x (ξ n)⟫` are
summable. -/
theorem summable_inner_apply {ξ : ℕ → H} (hξ : Summable fun n => ‖ξ n‖ ^ 2)
    (x y : H →L[ℂ] H) : Summable fun n => inner ℂ (y (ξ n)) (x (ξ n)) := by
  refine Summable.of_norm_bounded (g := fun n => ‖y‖ * ‖x‖ * ‖ξ n‖ ^ 2) (hξ.mul_left _) ?_
  intro n
  calc ‖inner ℂ (y (ξ n)) (x (ξ n))‖ ≤ ‖y (ξ n)‖ * ‖x (ξ n)‖ := norm_inner_le_norm _ _
    _ ≤ (‖y‖ * ‖ξ n‖) * (‖x‖ * ‖ξ n‖) :=
        mul_le_mul (y.le_opNorm _) (x.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = ‖y‖ * ‖x‖ * ‖ξ n‖ ^ 2 := by ring

omit [CompleteSpace H] in
/-- Summability of the diagonal matrix coefficients `⟪ξ n, x (ξ n)⟫`. -/
theorem summable_inner_self_apply {ξ : ℕ → H} (hξ : Summable fun n => ‖ξ n‖ ^ 2)
    (x : H →L[ℂ] H) : Summable fun n => inner ℂ (ξ n) (x (ξ n)) := by
  simpa using summable_inner_apply hξ x 1

namespace IsTrace

variable {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- A trace takes the value `1` at the identity. -/
theorem map_one (hτ : M.IsTrace τ) : τ 1 = 1 := hτ.2.1

/-- A trace is tracial on `M`. -/
theorem mul_comm (hτ : M.IsTrace τ) {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    τ (x * y) = τ (y * x) := hτ.2.2.1 x hx y hy

/-- A trace is faithful on `M`. -/
theorem eq_zero_of_star_mul_self (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M)
    (h : τ (star x * x) = 0) : x = 0 := hτ.2.2.2 x hx h

/-- A trace is additive on `M`. -/
theorem map_add (hτ : M.IsTrace τ) {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    τ (x + y) = τ x + τ y := by
  obtain ⟨⟨ξ, hξ, hval⟩, -⟩ := hτ
  rw [hval _ (add_mem hx hy), hval _ hx, hval _ hy,
    ← (summable_inner_self_apply hξ x).tsum_add (summable_inner_self_apply hξ y)]
  congr 1
  funext n
  rw [add_apply, inner_add_right]

/-- A trace is homogeneous on `M`. -/
theorem map_smul (hτ : M.IsTrace τ) (c : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    τ (c • x) = c * τ x := by
  obtain ⟨⟨ξ, hξ, hval⟩, -⟩ := hτ
  rw [hval _ (M.smul_mem c hx), hval _ hx, ← tsum_mul_left]
  congr 1
  funext n
  rw [smul_apply, inner_smul_right]

/-- A trace vanishes at `0`. -/
theorem map_zero (hτ : M.IsTrace τ) : τ 0 = 0 := by
  have h := hτ.map_smul 0 (zero_mem M)
  rwa [zero_smul, zero_mul] at h

/-- A trace commutes with negation on `M`. -/
theorem map_neg (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M) : τ (-x) = -τ x := by
  have h := hτ.map_smul (-1) hx
  rwa [neg_one_smul, neg_one_mul] at h

/-- A trace is subtractive on `M`. -/
theorem map_sub (hτ : M.IsTrace τ) {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    τ (x - y) = τ x - τ y := by
  rw [sub_eq_add_neg, hτ.map_add hx (neg_mem hy), hτ.map_neg hy, sub_eq_add_neg]

/-- A trace commutes with finite sums of elements of `M`. -/
theorem map_sum (hτ : M.IsTrace τ) {ι : Type*} (s : Finset ι) (x : ι → H →L[ℂ] H)
    (hx : ∀ i ∈ s, x i ∈ M) : τ (∑ i ∈ s, x i) = ∑ i ∈ s, τ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hτ.map_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hτ.map_add (hx a (Finset.mem_insert_self a s))
        (sum_mem fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

/-- A trace sends the adjoint of an element of `M` to the complex conjugate. -/
theorem map_star (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    τ (star x) = conj (τ x) := by
  obtain ⟨⟨ξ, hξ, hval⟩, -⟩ := hτ
  rw [hval _ (star_mem hx), hval _ hx, Complex.conj_tsum]
  congr 1
  funext n
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

/-- The value of a trace at `star x * x` is the real number `∑ ‖x (ξ n)‖ ^ 2 ≥ 0`. -/
theorem star_mul_self_nonneg (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    0 ≤ τ (star x * x) := by
  obtain ⟨⟨ξ, hξ, hval⟩, -⟩ := hτ
  rw [hval _ (mul_mem (star_mem hx) hx)]
  have h : ∀ n, inner ℂ (ξ n) ((star x * x) (ξ n)) = ((‖x (ξ n)‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [h]
  rw [← Complex.ofReal_tsum]
  exact Complex.zero_le_real.mpr (tsum_nonneg fun n => by positivity)

omit [CompleteSpace H] in
/-- A family of vectors whose vector functionals sum to `1` at the identity has total squared
norm `1`. -/
theorem tsum_norm_sq_eq_one {ξ : ℕ → H}
    (h1 : (1 : ℂ) = ∑' n, inner ℂ (ξ n) ((1 : H →L[ℂ] H) (ξ n))) : ∑' n, ‖ξ n‖ ^ 2 = 1 := by
  have h : ∀ n, inner ℂ (ξ n) ((1 : H →L[ℂ] H) (ξ n)) = ((‖ξ n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [h] at h1
  rw [← Complex.ofReal_tsum] at h1
  exact_mod_cast h1.symm

/-- A trace is bounded by the operator norm. -/
theorem norm_le (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M) : ‖τ x‖ ≤ ‖x‖ := by
  obtain ⟨⟨ξ, hξ, hval⟩, h1, -⟩ := hτ
  have hsum : ∑' n, ‖ξ n‖ ^ 2 = 1 := tsum_norm_sq_eq_one (by rw [← hval 1 (one_mem M), h1])
  rw [hval _ hx]
  have hb : ∀ n, ‖inner ℂ (ξ n) (x (ξ n))‖ ≤ ‖x‖ * ‖ξ n‖ ^ 2 := by
    intro n
    calc ‖inner ℂ (ξ n) (x (ξ n))‖ ≤ ‖ξ n‖ * ‖x (ξ n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ n‖ * (‖x‖ * ‖ξ n‖) := mul_le_mul_of_nonneg_left (x.le_opNorm _) (norm_nonneg _)
      _ = ‖x‖ * ‖ξ n‖ ^ 2 := by ring
  calc ‖∑' n, inner ℂ (ξ n) (x (ξ n))‖ ≤ ∑' n, ‖x‖ * ‖ξ n‖ ^ 2 :=
        tsum_of_norm_bounded (hξ.mul_left _).hasSum hb
    _ = ‖x‖ := by rw [tsum_mul_left, hsum, mul_one]

/-- In a von Neumann algebra with a trace every isometry is unitary. -/
theorem mul_star_eq_one_of_star_mul_eq_one (hτ : M.IsTrace τ) {v : H →L[ℂ] H} (hv : v ∈ M)
    (h : star v * v = 1) : v * star v = 1 := by
  have hq : (1 - v * star v) ∈ M := sub_mem (one_mem M) (mul_mem hv (star_mem hv))
  have hsq : star (1 - v * star v) * (1 - v * star v) = 1 - v * star v := by
    rw [star_sub, star_one, star_mul, star_star, sub_mul, one_mul, mul_sub, mul_one,
      mul_assoc v (star v) (v * star v), ← mul_assoc (star v) v (star v), h, one_mul, sub_self,
      sub_zero]
  have hzero : τ (star (1 - v * star v) * (1 - v * star v)) = 0 := by
    rw [hsq, hτ.map_sub (one_mem M) (mul_mem hv (star_mem hv)), hτ.mul_comm hv (star_mem hv), h,
      sub_self]
  have := hτ.eq_zero_of_star_mul_self hq hzero
  exact (sub_eq_zero.mp this).symm

end IsTrace

end VonNeumannAlgebra
