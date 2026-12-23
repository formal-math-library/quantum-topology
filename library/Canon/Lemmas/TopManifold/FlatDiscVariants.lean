/-
A bent flat disc and a broken disc with the boundary curve of the standard one.
-/
import Canon.Lemmas.TopManifold.FlatDiscModel
import Canon.Manifold.ImmersedSurface

/-!
# Variants of the standard disc

The bent disc agrees with the standard flat disc over the circle and differs from it inside.
The broken disc agrees with the paraboloid on the circle and is constant inside; being
discontinuous it has no normal thickening.

## Main statements

* `TopManifold.FlatDiscModel.bend`: the shear of the solid cylinder fixing it over the circle.
* `TopManifold.FlatDiscModel.not_isNormalThickening_broken`: the broken disc has no thickening.
-/

open Set Metric Filter
open scoped Topology Manifold

noncomputable section

namespace TopManifold.FlatDiscModel

open Manifold.HalfSpace Manifold.HalfSpace.DiscModel

/-- The first unit vector of the plane. -/
abbrev unitVector : Plane := EuclideanSpace.single 0 1

/-- The shear moving the fibre coordinate by `1 - ‖x‖` along the first axis. -/
def bend : Disc × Plane ≃ₜ Disc × Plane where
  toFun p := (p.1, p.2 + (1 - ‖(p.1 : Plane)‖) • unitVector)
  invFun p := (p.1, p.2 - (1 - ‖(p.1 : Plane)‖) • unitVector)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Over the circle the shear is the identity. -/
theorem bend_edge (s : UnitCircle) (v : Plane) : bend (edge s, v) = (edge s, v) := by
  simp [bend, edge, show ‖(s : Plane)‖ = 1 from mem_sphere_zero_iff_norm.1 s.2]

/-- The paraboloid on the circle, its summit inside. -/
def broken (x : Plane) : EuclideanHalfSpace 4 := if ‖x‖ < 1 then disc 0 else disc x

/-- On the circle the broken disc is the paraboloid. -/
theorem broken_of_norm_eq {x : Plane} (hx : ‖x‖ = 1) : broken x = disc x := by simp [broken, hx]

/-- The broken disc has no normal thickening. -/
theorem not_isNormalThickening_broken (F : Plane × Plane → EuclideanHalfSpace 4) :
    ¬ Manifold.IsNormalThickening broken F := fun hF => by
  have hu : ‖unitVector‖ = 1 := by simp
  have hc : ContinuousOn (fun x => (broken x).1) (closedBall (0 : Plane) 1) :=
    ((continuous_subtype_val.comp_continuousOn hF.contMDiffOn.continuousOn).comp
      (f := fun x : Plane => (x, (0 : Plane))) (Continuous.prodMk_left 0).continuousOn
      fun x hx => Set.mk_mem_prod hx (mem_univ _)).congr fun x hx =>
        congrArg Subtype.val (hF.apply_zero x hx).symm
  have ht : Tendsto (fun t : ℝ => t • unitVector) (𝓝[<] 1) (𝓝[closedBall 0 1] unitVector) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.smul continuous_const).tendsto' 1 unitVector (one_smul ℝ _)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.le
  have h1 := (hc unitVector (mem_closedBall_zero_iff.2 hu.le)).tendsto.comp ht
  have h2 : Tendsto ((fun x => (broken x).1) ∘ fun t : ℝ => t • unitVector) (𝓝[<] 1) (𝓝 (disc 0).1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have : ‖t • unitVector‖ < 1 := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
    simp [broken, this]
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) (tendsto_nhds_unique h1 h2)
  have he : ∀ x : Plane, ‖x‖ ≤ 1 → (disc x).1 0 = thickCoord (x, 0) 0 := fun x hx =>
    congrArg (fun y => y 0) (val_thick (p := (x, 0)) hx)
  have h0 : (disc unitVector).1 0 = (disc 0).1 0 := broken_of_norm_eq hu ▸ h
  have h3 : thickCoord ((unitVector : Plane), (0 : Plane)) 0 = thickCoord ((0 : Plane), (0 : Plane)) 0 :=
    ((he _ hu.le).symm.trans h0).trans (he 0 (norm_zero.trans_le zero_le_one))
  rw [(thickCoord_zero_eq_zero_iff (p := ((unitVector : Plane), (0 : Plane)))).2 hu] at h3
  have h4 : ‖(0 : Plane)‖ = 1 :=
    (thickCoord_zero_eq_zero_iff (p := ((0 : Plane), (0 : Plane)))).1 h3.symm
  simp at h4

end TopManifold.FlatDiscModel

end
