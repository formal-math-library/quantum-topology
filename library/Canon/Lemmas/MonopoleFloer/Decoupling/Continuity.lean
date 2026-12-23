/-
The method of continuity for a perturbation that lives on an invariant part.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Perturbations that live on an invariant part

Let `S` be an invertible operator and let `P` be a bounded operator whose values are in the closure
of `S T`, where `T` is a subspace. If `P` is bounded by `S + z P` on `T` for `z` in `[0, 1]`, then
the operators `S + z P` are invertible.

## Main result

* `MonopoleFloer.isInvertible_add_smul`
-/

open Set

namespace MonopoleFloer

/-- The method of continuity for the operators `1 + z P`. -/
private theorem isUnit_one_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} {C : ℝ}
    (hC : ∀ z ∈ Icc (0 : ℝ) 1, ∀ v, ‖P v‖ ≤ C * ‖v + z • P v‖) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 + z • P) := by
  refine isPreconnected_Icc.subset_of_closure_inter_subset (u := {z : ℝ | IsUnit (1 + z • P)})
    (Units.isOpen.preimage (by fun_prop)) ⟨0, by simp, by simp⟩ ?_ hz
  rintro z ⟨h1, h2⟩
  set K := 1 + |C|
  have hK : 0 < K := by positivity
  have h3 (v : E) : ‖v‖ ≤ K * ‖v + z • P v‖ := by
    have h4 := norm_sub_le (v + z • P v) (z • P v)
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg h2.1] at h4
    have h5 := mul_le_mul h2.2 (hC z h2 v) (norm_nonneg _) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (v + z • P v))]
  obtain ⟨y, ⟨x, hx⟩, hy⟩ := Metric.mem_closure_iff.1 h1 (1 / (2 * K * (1 + ‖P‖))) (by positivity)
  rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at hy
  have h4 : K * (|z - y| * ‖P‖) < 1 / 2 := by
    linarith [mul_nonneg hK.le (abs_nonneg (z - y))]
  have h5 (v : E) : ‖v‖ ≤ 2 * K * ‖x.1 v‖ := by
    have h6 : v + z • P v = x.1 v + (z - y) • P v := by
      rw [hx, sub_smul]
      simp
    have h7 := norm_add_le (x.1 v) ((z - y) • P v)
    rw [← h6, norm_smul, Real.norm_eq_abs] at h7
    have h8 := mul_le_mul_of_nonneg_left (P.le_opNorm v) (abs_nonneg (z - y))
    nlinarith [h3 v, mul_le_mul_of_nonneg_right h4.le (norm_nonneg v)]
  have h6 : ‖x⁻¹.1‖ ≤ 2 * K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (h5 _).trans_eq ?_
    rw [← mul_apply_eq_comp, x.mul_inv, one_apply_eq_self]
  nontriviality E →L[ℝ] E
  refine (x.ofNearby (1 + z • P) (lt_of_lt_of_le ?_ (inv_anti₀ x⁻¹.norm_pos h6))).isUnit
  rw [hx, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, ← one_div,
    lt_div_iff₀ (by positivity)]
  linarith

/-- **Perturbations that live on an invariant part**. -/
theorem isInvertible_add_smul {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S P : X →L[ℝ] Z}
    (hS : S.IsInvertible) {T : Submodule ℝ X} (hP : ∀ x, P x ∈ closure (S '' T)) {C : ℝ}
    (hC : ∀ z ∈ Icc (0 : ℝ) 1, ∀ v ∈ T, ‖P v‖ ≤ C * ‖(S + z • P) v‖) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : (S + z • P).IsInvertible := by
  obtain ⟨e, rfl⟩ := hS
  set Q : X →L[ℝ] X := e.symm.toContinuousLinearMap ∘L P
  have h1 (x : X) : Q x ∈ T.topologicalClosure := by
    have h2 := hP x
    change P x ∈ closure (e '' T) at h2
    rw [← e.image_closure] at h2
    obtain ⟨y, hy, hx⟩ := h2
    change e.symm (P x) ∈ closure _
    rwa [← hx, e.symm_apply_apply]
  have h2 {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {v : X} (hv : v ∈ T.topologicalClosure) :
      ‖P v‖ ≤ C * ‖(e.toContinuousLinearMap + z • P) v‖ :=
    closure_minimal (t := {v | ‖P v‖ ≤ C * ‖(e.toContinuousLinearMap + z • P) v‖})
      (fun v hv => hC z hz v hv) (isClosed_le (by fun_prop) (by fun_prop)) hv
  have h3 (z : ℝ) (v : X) : (e.toContinuousLinearMap + z • P) v = e (v + z • Q v) := by
    simp [Q]
  set R := (Q ∘L T.topologicalClosure.subtypeL).codRestrict T.topologicalClosure fun x => h1 x
  have h4 : Function.Bijective ⇑(1 + z • R) := by
    refine ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_one_add_smul
      (C := ‖e.symm.toContinuousLinearMap‖ * (|C| * ‖e.toContinuousLinearMap‖))
      (fun z hz v => ?_) hz)
    have h5 := h2 hz v.2
    rw [h3] at h5
    calc ‖R v‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖P v‖ :=
          e.symm.toContinuousLinearMap.le_opNorm (P v)
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * (|C| * (‖e.toContinuousLinearMap‖ * ‖v + z • R v‖)) := by
        gcongr
        refine h5.trans (mul_le_mul (le_abs_self C) ?_ (norm_nonneg _) (abs_nonneg C))
        exact e.toContinuousLinearMap.le_opNorm (v + z • R v : T.topologicalClosure)
      _ = _ := by ring
  have h5 : e.toContinuousLinearMap + z • P = e.toContinuousLinearMap ∘L (1 + z • Q) := by
    ext v
    exact h3 z v
  rw [h5, ContinuousLinearMap.isInvertible_equiv_comp]
  have h6 : IsUnit (1 + z • Q) := by
    refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨?_, fun w => ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun x (hx : x + z • Q x = 0) => ?_
      have h6 : x ∈ T.topologicalClosure := by
        rw [eq_neg_of_add_eq_zero_left hx]
        exact neg_mem (T.topologicalClosure.smul_mem z (h1 x))
      exact congrArg Subtype.val (h4.1 (a₁ := ⟨x, h6⟩) (a₂ := 0) (by
        rw [map_zero]
        exact Subtype.ext hx))
    · obtain ⟨v, hv⟩ := h4.2 ⟨z • Q w, T.topologicalClosure.smul_mem z (h1 w)⟩
      have h6 : (v : X) + z • Q v = z • Q w := congrArg Subtype.val hv
      refine ⟨w - v, ?_⟩
      change w - v + z • Q (w - v) = w
      rw [map_sub, smul_sub, ← h6]
      abel
  obtain ⟨u, hu⟩ := h6
  exact ⟨ContinuousLinearEquiv.ofUnit u, hu⟩

end MonopoleFloer
