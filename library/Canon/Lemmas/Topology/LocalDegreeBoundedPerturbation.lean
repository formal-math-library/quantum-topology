import Canon.Lemmas.Topology.LocalDegreeDichotomy

/-!
# The local degree of a bounded perturbation of a linear isomorphism

An injective continuous self-map of a finite-dimensional inner product space that stays at
bounded distance from a linear map of positive determinant has local degree one at the origin: on a
large sphere its direction is deformed along segments to that of the linear map.
-/

open Metric Set

namespace LocalDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An injective continuous map at bounded distance from a linear map of positive determinant has
local degree one at the origin. -/
theorem isOrientationPreservingAt_zero_of_norm_sub_le {g : E → E} (hc : Continuous g)
    (hi : Function.Injective g) {L : E →L[ℝ] E} (hL : 0 < L.det) {C : ℝ}
    (hC : ∀ y, ‖g y - L y‖ ≤ C) : IsOrientationPreservingAt g 0 := by
  let Λ := L.toContinuousLinearEquivOfDetNeZero hL.ne'
  set K : ℝ := ‖(Λ.symm : E →L[ℝ] E)‖
  have hK : ∀ v, ‖v‖ ≤ K * ‖L v‖ := fun v => by
    calc ‖v‖ = ‖(Λ.symm : E →L[ℝ] E) (Λ v)‖ := by simp
      _ ≤ K * ‖L v‖ := (Λ.symm : E →L[ℝ] E).le_opNorm _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set r : ℝ := K * (2 * C) + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos
    (mul_nonneg (norm_nonneg _) (by linarith)) one_pos
  -- the directions of `g` and of `L` on the sphere of radius `r` are homotopic
  obtain ⟨f, hf⟩ := exists_sphereDir hc.continuousOn hi.injOn (x := 0) hr (subset_univ _)
  obtain ⟨f', hf', hid⟩ := exists_homotopic_id L.continuous.continuousOn
    Λ.injective.injOn (L.isOrientationPreservingAt_of_det_pos hL 0) hr (subset_univ _)
  let a : C(sphere (0 : E) 1, {z : E // z ≠ 0}) :=
    ⟨fun u => ⟨g (0 + r • (u : E)) - g 0, sub_ne_zero_of_injOn hi.injOn hr (subset_univ _) u⟩,
      ((hc.comp (by fun_prop)).sub continuous_const).subtype_mk _⟩
  let b : C(sphere (0 : E) 1, {z : E // z ≠ 0}) :=
    ⟨fun u => ⟨L (0 + r • (u : E)) - L 0,
      sub_ne_zero_of_injOn Λ.injective.injOn hr (subset_univ _) u⟩,
      ((L.continuous.comp (by fun_prop)).sub continuous_const).subtype_mk _⟩
  have hab : a.Homotopic b := by
    refine NonvanishingHomotopy.homotopic_of_segment fun t ht u h0 => ?_
    change (1 - t) • (g (0 + r • (u : E)) - g 0) + t • (L (0 + r • (u : E)) - L 0) = 0 at h0
    rw [zero_add, map_zero, sub_zero] at h0
    set y : E := r • (u : E)
    have hy : ‖y‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
    have e : L y = -((1 - t) • ((g y - L y) - g 0)) := by
      refine eq_neg_iff_add_eq_zero.2 ((Eq.trans ?_ h0))
      module
    have hg0 : ‖g 0‖ ≤ C := by simpa using hC 0
    have hLy : ‖L y‖ ≤ 2 * C := by
      calc ‖L y‖ = |1 - t| * ‖(g y - L y) - g 0‖ := by
            conv_lhs => rw [e, norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * (C + C) := mul_le_mul (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
            ((norm_sub_le _ _).trans (add_le_add (hC y) hg0)) (norm_nonneg _) zero_le_one
        _ = 2 * C := by ring
    have := (hK y).trans (mul_le_mul_of_nonneg_left hLy (norm_nonneg _))
    rw [hy] at this
    linarith
  have hfa : f = direction.comp a := hf.unique fun _ => rfl
  have hfb : f' = direction.comp b := hf'.unique fun _ => rfl
  refine isOrientationPreservingAt_of_homotopic_id hc.continuousOn hi.injOn hr (subset_univ _) hf
    ?_
  exact ((hfa ▸ (ContinuousMap.Homotopic.refl direction).comp hab :
    f.Homotopic (direction.comp b))).trans (hfb ▸ hid)

end LocalDegree
