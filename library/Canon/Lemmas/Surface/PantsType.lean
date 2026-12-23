/-
The type of the interior of the standard pair of pants.
-/
import Canon.Lemmas.Surface.PantsSurface
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.DiscType

/-!
# The standard pair of pants is a pair of pants

Halving the standard pair of pants gives the unit disc with two round holes, so its interior is a
surface of genus zero with three punctures.

## Main results

* `Surface.PantsModel.isOfType_pantsSurface`: the type of the pair of pants.
* `Surface.PantsModel.isOfType_pantsInterior`: the type of its interior.
-/

open scoped Manifold
open Metric Set

noncomputable section

namespace Surface.PantsModel

/-- The centres of the holes of the halved pair of pants. -/
private def centres : Fin 2 → ℂ := ![-(1 / 2), 1 / 2]

private theorem isHoleConfiguration :
    Skein.IsHoleConfiguration centres (fun _ => (1 / 4 : ℝ)) := by
  refine ⟨fun i => ⟨by norm_num, closedBall_subset_ball' ?_⟩, fun i j hij => ?_⟩
  · fin_cases i <;> norm_num [centres, dist_eq_norm]
  · refine closedBall_disjoint_closedBall ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | norm_num [centres, dist_eq_norm]

/-- The standard pair of pants has type `(0, 3, 0)`. -/
theorem isOfType_pantsSurface : IsOfType Pants 0 3 0 := by
  have h := Skein.isOfType_discWithHoles isHoleConfiguration
  have himg : Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero ''
      Skein.discWithHoles centres (fun _ => (1 / 4 : ℝ)) = pants.carrier := by
    ext z
    obtain ⟨w, rfl⟩ := (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).surjective z
    rw [(Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).injective.mem_set_image, carrier_eq]
    have h1 : ‖2 * w‖ = 2 * ‖w‖ := by rw [norm_mul, Complex.norm_ofNat]
    have h2 : ∀ a : ℂ, dist (2 * w) (2 * a) = 2 * dist w a := fun a => by
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_ofNat]
    have h3 := h2 (-(1 / 2))
    have h4 := h2 (1 / 2)
    norm_num at h3 h4
    rw [Homeomorph.coe_mulLeft₀]
    norm_num at h3 h4 ⊢
    simp [Skein.discWithHoles, centres, Planar.holedDisc, Planar.pantsHoles, h1]
    rw [h3, h4]
    norm_num
    grind
  exact h.of_homeomorph
    (((Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).image _).trans (Homeomorph.setCongr himg))

/-- The interior of the standard pair of pants has type `(0, 0, 3)`. -/
theorem isOfType_pantsInterior : IsOfType (lift '' pants.inner : Set Pants) 0 0 3 := by
  refine (isOfType_pantsSurface.interior (𝓡∂ 2) finrank_euclideanSpace_fin).of_homeomorph
    (Homeomorph.setCongr ?_)
  rw [lift_image pants.inner_subset_carrier, ← ModelWithCorners.compl_boundary, boundary_eq]
  ext p
  simp

end Surface.PantsModel
