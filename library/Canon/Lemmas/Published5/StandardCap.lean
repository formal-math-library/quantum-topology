/-
Explicit standard caps.
-/
import Canon.Lemmas.Published5.RotationalCap
import Canon.Published5.RicciSurgery.StandardCap

/-!
# Explicit standard caps

* `Published5.isStandardCap_of_inner_eq`: the round cylinder `2 |dy|² / |y|²` is closed by a ball
  such that the result is a standard cap.
* `Published5.exists_isStandardCap`: there are standard caps, and they can be as large as one likes.
-/

open scoped RealInnerProductSpace ContDiff Manifold
open Filter Set

namespace Published5

/-- A conformal metric that is a standard cap. -/
theorem isStandardCap_of_inner_eq {k : RicciSurgery.RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))}
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hk : ∀ y : EuclideanSpace ℝ (Fin 3), k.inner y = radialMetric (capFactor (closing a 2)) y) :
    RicciSurgery.IsStandardCap k := by
  have hψ := contDiff_closing ha zero_le_two
  refine ⟨fun A y u v => ?_, fun y u v => ?_, fun y hy => ?_⟩
  · rw [hk, hk]
    change capFactor _ (‖A y‖ ^ 2) * ⟪A u, A v⟫ = capFactor _ (‖y‖ ^ 2) * ⟪u, v⟫
    rw [A.norm_map, A.inner_map_map]
  · have h0 := closing_pos ha zero_le_two (‖y‖ ^ 2)
    have h1 := mul_closing_le_one ha le_rfl (‖y‖ ^ 2)
    have h2 := closing_add_mul_deriv_nonneg ha le_rfl (‖y‖ ^ 2)
    rw [show k.inner = radialMetric (capFactor (closing a 2)) from funext hk]
    refine sectionalCurvature_radialMetric_nonneg (φ := fun q => -closing a 2 q)
      (Eventually.of_forall fun q => ⟨capFactor_pos _ q, hasDerivAt_capFactor hψ.continuous q⟩)
      (hψ.differentiable (by simp) (‖y‖ ^ 2)).hasDerivAt.neg ?_ ?_ u v
    · nlinarith
    · linarith
  · have h1 : 1 ≤ ‖y‖ ^ 2 := one_le_pow₀ hy
    rw [hk, radialMetric, capFactor_eq (one_pos.trans_le h1) fun s hs => ?_]
    · rfl
    · rw [uIcc_of_le h1] at hs
      exact closing_eq_inv ha le_rfl (ha1.trans hs.1)

/-- There are standard caps. At the origin of `ℝ³` they can be as large as one likes. -/
theorem exists_isStandardCap (C : ℝ) :
    ∃ k : RicciSurgery.RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)), RicciSurgery.IsStandardCap k ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), C * ‖v‖ ^ 2 ≤ k.inner (0 : EuclideanSpace ℝ (Fin 3)) v v := by
  have ha : 0 < (max C 1)⁻¹ := by positivity
  have hψ := contDiff_closing ha zero_le_two
  obtain ⟨k, hk⟩ := exists_metric_capFactor (E := EuclideanSpace ℝ (Fin 3)) hψ
  refine ⟨k, isStandardCap_of_inner_eq ha (inv_le_one_of_one_le₀ (le_max_right _ _)) hk,
    fun v => ?_⟩
  have hd := hasDerivAt_capFactor hψ.continuous
  have h1 : Antitone (capFactor (closing (max C 1)⁻¹ 2)) :=
    antitone_of_deriv_nonpos (fun q => (hd q).differentiableAt) fun q => by
      rw [(hd q).deriv, neg_mul]
      exact neg_nonpos.2 (mul_pos (closing_pos ha zero_le_two q) (capFactor_pos _ q)).le
  have h2 := h1 ha.le
  rw [capFactor_eq ha fun s hs => closing_eq_inv ha le_rfl ?_, div_inv_eq_mul] at h2
  · rw [hk]
    change C * ‖v‖ ^ 2 ≤ capFactor _ (‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ⟪v, v⟫
    rw [norm_zero, zero_pow two_ne_zero, real_inner_self_eq_norm_sq]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h2) (by positivity)
    nlinarith [le_max_left C 1, le_max_right C 1]
  · rw [uIcc_of_ge (inv_le_one_of_one_le₀ (le_max_right _ _))] at hs
    exact hs.1

end Published5
