import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscMove
import Canon.Lemmas.FurtherTheorems.AnnularNets.Cylinder

/-!
# Rotations of the cylinder

## Main definitions and results

* `Published5.StringNet.rotation`: the rotation of the cylinder by an angle.
* `Published5.StringNet.isSurfaceAut_rotation`: it is an automorphism of the oriented surface.
-/

open Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

namespace Published5.StringNet

/-- The rotation of the cylinder by the angle `δ`. -/
noncomputable def rotation (δ : ℝ) : Cylinder ≃ₜ Cylinder where
  toFun x := (x.1 + (δ : AddCircle (1 : ℝ)), x.2)
  invFun x := (x.1 - (δ : AddCircle (1 : ℝ)), x.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := (continuous_fst.add continuous_const).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk continuous_snd

/-- The rotation of the cylinder is a translation of the plane. -/
theorem rotation_proj (δ : ℝ) (z : ℂ) : rotation δ (proj z) = proj (z + δ) := by
  refine Prod.ext ?_ ?_
  · change (z.re : AddCircle (1 : ℝ)) + (δ : AddCircle (1 : ℝ)) = ((z + δ).re : AddCircle (1 : ℝ))
    simp
  · change z.im = (z + δ).im
    simp

theorem isPositivelyPL_rotation {φ : Cylinder → Cylinder} (δ : ℝ)
    (h : ∀ z, φ (proj z) = proj (z + δ)) : IsPositivelyPL orientation φ := by
  intro e he e' he' x hx hx'
  replace he : ∀ p ∈ e.source, proj (e p) = p := he
  have hex : φ x = proj (e x + δ) := by rw [← h, he x hx]
  refine ⟨{(translation (e' (proj (e x + δ)) - (e x + δ))).comp (translation (δ : ℂ))},
    fun a ha => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 ha]
    simp [translation]
  · have hc : ContinuousAt (fun x' => e x' + (δ : ℂ)) x :=
      (e.continuousAt hx).add continuousAt_const
    filter_upwards [hc.eventually (chart_proj_eventually he' (hex ▸ hx')),
      e.open_source.mem_nhds hx] with x' hx' hs
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    rw [AffineMap.comp_apply, translation_apply (δ : ℂ), ← hx', ← h, he x' hs]

/-- **Rotations** are automorphisms of the cylinder. -/
theorem isSurfaceAut_rotation (δ : ℝ) : IsSurfaceAut orientation (rotation δ) := by
  refine isSurfaceAut_of_isPositivelyPL (isPositivelyPL_rotation δ (rotation_proj δ))
    (isPositivelyPL_rotation (-δ) fun z => ?_)
  rw [Homeomorph.symm_apply_eq, rotation_proj]
  simp

end Published5.StringNet
