import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Bounded backward orbits of a contraction

Let `S` be a linear contraction of a finite-dimensional normed space and `c` a bounded sequence
with `S (c (n + 1)) = c n`. Then all `c n` have the same norm. If `S` is the compression `ι† ∘ κ`
of two isometries into a Hilbert space, it follows that `ι (c n) = κ (c (n + 1))`: a bounded
martingale for the two embeddings is constant.

## Main results

* `Links5.norm_eq_of_backwardOrbit`: the norms of a bounded backward orbit.
* `Links5.apply_eq_of_backwardOrbit`: a bounded backward orbit of a compression.
* `Links5.eq_of_backwardOrbit`: the same for two spaces that carry no norm, only inner products.
-/

open Filter Topology
open scoped InnerProductSpace

namespace Links5

/-- The members of a bounded backward orbit of a contraction have the same norm. -/
theorem norm_eq_of_backwardOrbit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (S : F →ₗ[ℂ] F) (hS : ∀ x, ‖S x‖ ≤ ‖x‖) {c : ℕ → F}
    (hc : ∀ n, S (c (n + 1)) = c n) {R : ℝ} (hR : ∀ n, ‖c n‖ ≤ R) (n : ℕ) :
    ‖c n‖ = ‖c (n + 1)‖ := by
  have hpow : ∀ k x, ‖(S ^ k) x‖ ≤ ‖x‖ := by
    intro k
    induction k with
    | zero => exact fun x => le_rfl
    | succ k ih =>
      intro x
      rw [pow_succ']
      exact (hS _).trans (ih x)
  have horb : ∀ k m, (S ^ k) (c (m + k)) = c m := by
    intro k
    induction k with
    | zero => exact fun m => rfl
    | succ k ih =>
      intro m
      rw [pow_succ]
      show (S ^ k) (S (c (m + k + 1))) = c m
      rw [hc, ih]
  have hmono : ∀ k m, ‖c m‖ ≤ ‖c (m + k)‖ := fun k m => (congrArg norm (horb k m)).ge.trans
    (hpow k _)
  refine le_antisymm (hmono 1 n) ?_
  -- a limit point of the orbit
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : F))
    (r := R)) fun m => mem_closedBall_zero_iff.2 (hR m)
  have hle : ∀ m, ‖c m‖ ≤ ‖a‖ := fun m => ge_of_tendsto ha.norm <|
    (eventually_ge_atTop m).mono fun k hk => by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hk.trans (hφ.id_le k))
      show ‖c m‖ ≤ ‖c (φ k)‖
      rw [hj]
      exact hmono j m
  -- close to the limit point, however far out
  have hclose : ∀ ε > 0, ∀ m, ∃ k, m ≤ φ k ∧ ‖c (φ k) - a‖ ≤ ε := fun ε hε m => by
    obtain ⟨k, hk1, hk2⟩ := ((eventually_ge_atTop m).and
      (Metric.tendsto_nhds.1 ha ε hε)).exists
    exact ⟨k, hk1.trans (hφ.id_le k), by rw [← dist_eq_norm]; exact hk2.le⟩
  -- the limit point is recurrent, so its orbit keeps the norm
  have hrec : ∀ m, ‖a‖ ≤ ‖(S ^ m) a‖ := fun m => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨k, -, hk⟩ := hclose (ε / 2) (half_pos hε) 0
    obtain ⟨l, hl, hl'⟩ := hclose (ε / 2) (half_pos hε) (φ k + m)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hl
    have h1 : (S ^ (m + j)) (c (φ l)) = c (φ k) := by
      rw [hj, add_assoc]
      exact horb _ _
    have h2 : a = (S ^ (m + j)) a - (c (φ k) - a) + (S ^ (m + j)) (c (φ l) - a) := by
      rw [map_sub, h1]
      abel
    have h3 : ‖(S ^ (m + j)) a‖ ≤ ‖(S ^ m) a‖ := by
      rw [add_comm, pow_add]
      exact hpow j _
    calc ‖a‖ = ‖(S ^ (m + j)) a - (c (φ k) - a) + (S ^ (m + j)) (c (φ l) - a)‖ := congrArg norm h2
      _ ≤ ‖(S ^ (m + j)) a‖ + ‖c (φ k) - a‖ + ‖(S ^ (m + j)) (c (φ l) - a)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ ‖(S ^ m) a‖ + ε / 2 + ε / 2 := add_le_add (add_le_add h3 hk) ((hpow _ _).trans hl')
      _ = ‖(S ^ m) a‖ + ε := by ring
  refine (hle _).trans (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨k, hk, hk'⟩ := hclose ε hε n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have h1 : (S ^ j) (c (φ k)) = c n := by
    rw [hj]
    exact horb _ _
  calc ‖a‖ ≤ ‖(S ^ j) a‖ := hrec j
    _ = ‖c n - (S ^ j) (c (φ k) - a)‖ := by rw [map_sub, h1, sub_sub_cancel]
    _ ≤ ‖c n‖ + ‖(S ^ j) (c (φ k) - a)‖ := norm_sub_le _ _
    _ ≤ ‖c n‖ + ε := add_le_add_right ((hpow _ _).trans hk') _

/-- **A bounded martingale for two embeddings of a finite-dimensional space is constant.** -/
theorem apply_eq_of_backwardOrbit {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι κ : F →ₗᵢ[ℂ] H) {c : ℕ → F} (hc : ∀ n x, ⟪ι x, κ (c (n + 1))⟫_ℂ = ⟪x, c n⟫_ℂ) {R : ℝ}
    (hR : ∀ n, ‖c n‖ ≤ R) (n : ℕ) : ι (c n) = κ (c (n + 1)) := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let S : F →L[ℂ] F := ContinuousLinearMap.adjoint ι.toContinuousLinearMap ∘L
    κ.toContinuousLinearMap
  have hS : ∀ x y, ⟪x, S y⟫_ℂ = ⟪ι x, κ y⟫_ℂ := fun x y =>
    ContinuousLinearMap.adjoint_inner_right ι.toContinuousLinearMap x (κ y)
  have hS1 : ∀ x, ‖S x‖ ≤ ‖x‖ := fun x => by
    rcases eq_or_ne (S x) 0 with h0 | h0
    · rw [h0, norm_zero]
      exact norm_nonneg x
    · have h1 : ‖S x‖ * ‖S x‖ ≤ ‖S x‖ * ‖x‖ := by
        rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), hS]
        refine (re_inner_le_norm _ _).trans_eq ?_
        rw [ι.norm_map, κ.norm_map]
      exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 h0)
  have hn := norm_eq_of_backwardOrbit S.toLinearMap hS1 (c := c)
    (fun n => ext_inner_left ℂ fun x => (hS x _).trans (hc n x)) hR n
  have h2 := @norm_sub_sq ℂ _ _ _ _ (ι (c n)) (κ (c (n + 1)))
  rw [hc, ι.norm_map, κ.norm_map, ← hn, inner_self_eq_norm_sq] at h2
  refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h2.trans ?_)))
  ring

/-- A linear map that multiplies the inner product by `r`, as an isometry. -/
theorem exists_linearIsometry_of_inner {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : F →ₗ[ℂ] H) {r : ℝ} (hr : 0 < r)
    (hι : ∀ x, ⟪ι x, ι x⟫_ℂ = r * ⟪x, x⟫_ℂ) :
    ∃ ι' : F →ₗᵢ[ℂ] H, ∀ x, ι' x = (√r : ℂ)⁻¹ • ι x := by
  have h0 : (√r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  refine ⟨⟨(√r : ℂ)⁻¹ • ι, fun x => ?_⟩, fun x => rfl⟩
  have h1 : ‖ι x‖ = √r * ‖x‖ := by
    have h2 : ‖ι x‖ ^ 2 = r * ‖x‖ ^ 2 := by
      have h3 := congrArg Complex.re (hι x)
      rw [Complex.re_ofReal_mul] at h3
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
        (h3.trans (congrArg (r * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _)))
    rw [← Real.sqrt_sq (norm_nonneg (ι x)), h2, Real.sqrt_mul hr.le, Real.sqrt_sq (norm_nonneg x)]
  rw [LinearMap.smul_apply, norm_smul, h1, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg r), inv_mul_cancel_left₀ (Real.sqrt_pos.2 hr).ne']

/-- A bounded martingale for two embeddings is constant: the version for inner products on spaces
without a norm, and for embeddings that multiply the inner products by a constant. -/
theorem eq_of_backwardOrbit {F H : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H] (cF : InnerProductSpace.Core ℂ F)
    (cH : InnerProductSpace.Core ℂ H) (ι κ : F →ₗ[ℂ] H) {r : ℝ} (hr : 0 < r)
    (hι : ∀ x, cH.inner (ι x) (ι x) = r * cF.inner x x)
    (hκ : ∀ x, cH.inner (κ x) (κ x) = r * cF.inner x x) {c : ℕ → F}
    (hc : ∀ n x, cH.inner (ι x) (κ (c (n + 1))) = r * cF.inner x (c n)) {R : ℝ}
    (hR : ∀ n, (cF.inner (c n) (c n)).re ≤ R) (n : ℕ) : ι (c n) = κ (c (n + 1)) := by
  let _ : NormedAddCommGroup F := cF.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore cF.toCore
  let _ : NormedAddCommGroup H := cH.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ H := InnerProductSpace.ofCore cH.toCore
  have : CompleteSpace H := FiniteDimensional.complete ℂ H
  have h0 : (√r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  obtain ⟨ι', hι'⟩ := exists_linearIsometry_of_inner ι hr hι
  obtain ⟨κ', hκ'⟩ := exists_linearIsometry_of_inner κ hr hκ
  have h1 : (√r : ℂ)⁻¹ * ((√r : ℂ)⁻¹ * r) = 1 := by
    rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
  have h2 := apply_eq_of_backwardOrbit ι' κ' (c := c) (fun n x => by
    rw [hι', hκ', inner_smul_left, inner_smul_right]
    refine (congrArg (fun z => _ * (_ * z)) (hc n x)).trans ?_
    rw [map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, mul_assoc (√r : ℂ)⁻¹, h1, one_mul])
    (R := √R) (fun n => Real.le_sqrt_of_sq_le (by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact hR n)) n
  rw [hι', hκ'] at h2
  exact smul_right_injective H (inv_ne_zero h0) h2

end Links5
