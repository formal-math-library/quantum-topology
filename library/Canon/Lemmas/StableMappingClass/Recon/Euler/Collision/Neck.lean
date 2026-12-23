/-
A curve with two near points in a disc is plumbed from the curve with a sphere at the mark.
-/
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.CollisionMap
import Canon.Lemmas.StableMappingClass.Recon.Pinching.Plumbing

/-!
# The neck of a collision

The collision map of a small `t` plumbs the curve with the further mark at `t` from the curve
with a sphere at the mark: the parameter is `4 t` and the annulus is the round one in the disc.
So the curve is nearly within the curve with a sphere at the mark.

## Main results

* `StableMappingClass.Recon.DiscCurve.isPlumbedBy_collisionMap`.
* `StableMappingClass.Recon.DiscCurve.isNearlyWithinBy_collisionMap`.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace DiscCurve

variable {g m : ℕ} {i : Fin (m + 1)} {D D' : DiscCurve g (m + 1) i}

/-- **The curve with two near points is plumbed from the curve with a sphere at the mark.** -/
theorem isPlumbedBy_collisionMap {H : D.curve.carrier ≃ₜ D'.curve.carrier} {ε : ℝ}
    (hH : IsDiscMap ε H) (hε : 0 ≤ ε) {t : ℂ} (ht0 : t ≠ 0) (ht2 : ‖t‖ ≤ 2) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (ht : 8 * ‖t‖ < r ^ 2)
    {ζ : Fin (m + 1) → OpenPartialHomeomorph D.curve.carrier ℂ}
    (hζ : IsCoordinateSystem D.curve.mark ζ) :
    IsPlumbedBy (D.bubbleCoord ζ) r ε (D'.addPoint t ht0 ht2) (collisionMap H t)
      (fun _ => 4 * t) (fun _ => D'.point) := by
  obtain ⟨U, hU, hKU, hsm, hinj, hdil⟩ :=
    exists_isOpen_collisionMap (ζ := ζ) hH hε ht0 hr hr1 ht
  obtain ⟨-, -, hHm, hHd⟩ := hH
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have h4 : ‖4 * t‖ = 4 * ‖t‖ := by rw [norm_mul, Complex.norm_ofNat]
  have h2 : closedBall (0 : ℂ) r ⊆ closedBall 0 2 := closedBall_subset_closedBall (by linarith)
  have hr2 : r ^ 2 ≤ r := by nlinarith
  refine ⟨D'.nodes_eq, fun _ => mul_ne_zero (by norm_num) ht0,
    fun _ => by rw [h4]; linarith, ⟨U, hU, hKU, hsm, hinj⟩, hdil, fun j => ?_,
    fun _ => D'.continuousOn_point.mono (sdiff_subset.trans h2),
    fun _ => D'.point_injOn.mono (sdiff_subset.trans h2), fun _ w hw => ?_, fun _ w hw => ?_,
    fun _ => ?_, fun a b hab => absurd (Subsingleton.elim a b) hab, ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      rw [bubbleCoord_last]
      show collisionMap H t (Sum.inr ((nearCoord 1).symm 0)) = _
      rw [nearCoord_symm_apply, collisionMap_coe, zero_div, add_zero, mul_one]
      exact (Fin.snoc_last (α := fun _ => D'.curve.carrier) _ _).symm
    | cast k =>
      refine Eq.trans ?_ (Fin.snoc_castSucc (α := fun _ => D'.curve.carrier) _ _ k).symm
      rcases eq_or_ne k i with rfl | hk
      · rw [bubbleCoord_self]
        show collisionMap H t (Sum.inr ((nearCoord 0).symm 0)) = _
        rw [nearCoord_symm_apply, collisionMap_coe, zero_div, add_zero, mul_zero, point_zero]
      · rw [bubbleCoord_mark hk]
        show H ((ζ k).symm 0) = _
        rw [← (hζ.1 k).2.2.1, (ζ k).left_inv (hζ.1 k).2.1, hHm]
  · exact (hHd w (by rw [hw]; linarith)).symm
  · have hw0 : w ≠ 0 :=
      norm_pos_iff.1 (hw ▸ div_pos (norm_pos_iff.2 (mul_ne_zero (by norm_num) ht0)) hr)
    show D'.point w = collisionMap H t (Sum.inr (farCoord.symm (4 * t / w)))
    rw [farCoord_symm_apply, sphereInv_coe_of_ne (by simp [hw0, ht0]), collisionMap_coe]
    congr 1
    field_simp
  · rintro _ ⟨⟨u, ⟨hu, hu'⟩, rfl⟩, p, hp, he⟩
    rw [mem_closedBall_zero_iff] at hu
    rw [mem_ball_zero_iff, not_lt, h4] at hu'
    rcases (mem_core_inl_iff hr).1 hp with ⟨x, rfl, hx⟩ | ⟨w, rfl, hw⟩
    · change H x = D'.point u at he
      rw [← hHd u (by linarith)] at he
      obtain rfl := H.injective he
      refine Or.inl ⟨_, ⟨u, mem_sphere_zero_iff_norm.2 (le_antisymm hu (not_lt.1 fun hlt =>
        hx ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩)), rfl⟩, hHd u (by linarith)⟩
    · rw [collisionMap_coe] at he
      have htw : ‖t * w‖ ≤ 4 * ‖t‖ / r := by
        rw [norm_mul, le_div_iff₀ hr]
        nlinarith [mul_le_mul_of_nonneg_left hw htn.le]
      have hlt : 4 * ‖t‖ / r ≤ r := by rw [div_le_iff₀ hr]; nlinarith
      have := D'.point_injOn (h2 (mem_closedBall_zero_iff.2 (htw.trans hlt)))
        (h2 (mem_closedBall_zero_iff.2 hu)) he
      subst this
      have hn : ‖w‖ * r = 4 := by
        have h1 := le_antisymm htw hu'
        rw [norm_mul, eq_div_iff hr.ne'] at h1
        exact mul_left_cancel₀ htn.ne' (by linarith)
      have hw0 : w ≠ 0 := fun h => by simp [h] at hn
      refine Or.inr ⟨_, ⟨4 / w, mem_sphere_zero_iff_norm.2 ?_, rfl⟩, ?_⟩
      · rw [norm_div, Complex.norm_ofNat, div_eq_iff (norm_ne_zero_iff.2 hw0), ← hn, mul_comm]
      · show collisionMap H t (Sum.inr (farCoord.symm (4 / w))) = _
        rw [farCoord_symm_apply, sphereInv_coe_of_ne (by simp [hw0]), collisionMap_coe]
        congr 1
        field_simp
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := H.surjective y
    by_cases hx : x ∈ D.point '' ball 0 r
    · obtain ⟨u, hu, rfl⟩ := hx
      rw [mem_ball_zero_iff] at hu
      rw [hHd u (by linarith)]
      by_cases hua : ‖4 * t‖ / r ≤ ‖u‖
      · exact Or.inr (mem_iUnion.2 ⟨(), u, ⟨mem_closedBall_zero_iff.2 hu.le,
          fun hlt => (mem_ball_zero_iff.1 hlt).not_ge hua⟩, rfl⟩)
      · refine Or.inl ⟨Sum.inr ((u / t : ℂ) : OnePoint ℂ),
          (mem_core_inl_iff hr).2 (Or.inr ⟨_, rfl, ?_⟩), ?_⟩
        · rw [not_le, h4, lt_div_iff₀ hr] at hua
          rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ htn]
          linarith
        · rw [collisionMap_coe, mul_div_cancel₀ u ht0]
    · exact Or.inl ⟨_, (mem_core_inl_iff hr).2 (Or.inl ⟨x, rfl, hx⟩), rfl⟩

/-- **The curve with two near points is nearly within the curve with a sphere at the mark.** -/
theorem isNearlyWithinBy_collisionMap {H : D.curve.carrier ≃ₜ D'.curve.carrier} {ε : ℝ}
    (hH : IsDiscMap ε H) (hε : 0 ≤ ε) {t : ℂ} (ht0 : t ≠ 0) (ht2 : ‖t‖ ≤ 2) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (ht : 8 * ‖t‖ < r ^ 2)
    {ζ : Fin (m + 1) → OpenPartialHomeomorph D.curve.carrier ℂ}
    (hζ : IsCoordinateSystem D.curve.mark ζ) (hi : ζ i = D.chart) :
    IsNearlyWithinBy (D.bubbleCoord ζ) r ε (D'.addPoint t ht0 ht2) (collisionMap H t) :=
  (isPlumbedBy_collisionMap hH hε ht0 ht2 hr hr1 ht hζ).isNearlyWithinBy
    (isCoordinateSystem_bubbleCoord hζ hi) ⟨hr, hr1⟩

end DiscCurve

end StableMappingClass.Recon
