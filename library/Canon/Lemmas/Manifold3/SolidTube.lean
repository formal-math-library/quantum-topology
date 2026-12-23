/-
The open solid tube, a quotient of three-space by unit vertical translations.
-/
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# The open solid tube

The product of the plane with a circle of length one, charted by the local inverses of the
projection from three-space.  The changes of coordinates are translations, so the tangent spaces
are those of three-space and forms can be computed on periodic forms upstairs.  It is the model
neighbourhood of a closed orbit.

## Main definitions

* `Manifold3.SolidTube`, `Manifold3.SolidTube.proj`, `Manifold3.SolidTube.orientation`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3

/-- The plane times the circle of length one. -/
def SolidTube : Type := (ℝ × ℝ) × UnitAddCircle

namespace SolidTube

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

instance : TopologicalSpace SolidTube := inferInstanceAs (TopologicalSpace ((ℝ × ℝ) × UnitAddCircle))

instance : T2Space SolidTube := inferInstanceAs (T2Space ((ℝ × ℝ) × UnitAddCircle))

/-- The projection from three-space. -/
def proj (x : E3) : SolidTube := ((x 0, x 1), (x 2 : UnitAddCircle))

/-- The representative whose height lies in `[0, 1)`. -/
def lift (q : SolidTube) : E3 := !₂[q.1.1, q.1.2, (AddCircle.equivIco (1 : ℝ) 0 q.2 : ℝ)]

/-- The chosen representative projects to its point. -/
theorem proj_lift (q : SolidTube) : proj (lift q) = q := by
  exact Prod.ext (Prod.ext (by simp [proj, lift]) (by simp [proj, lift]))
    (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)))

/-- Two points have the same image when they differ by an integer vertical translation. -/
theorem proj_eq_proj_iff {x y : E3} :
    proj x = proj y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ ∃ n : ℤ, y 2 - x 2 = n := by
  have key : (x 2 : UnitAddCircle) = (y 2 : UnitAddCircle) ↔ ∃ n : ℤ, y 2 - x 2 = n := by
    rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  constructor
  · intro h
    exact ⟨congrArg (fun q => q.1.1) h, congrArg (fun q => q.1.2) h,
      key.1 (congrArg (fun q => q.2) h)⟩
  · rintro ⟨h0, h1, h2⟩
    exact Prod.ext (Prod.ext h0 h1) (key.2 h2)

/-- The vertical translation between two points of a fibre commutes with the projection. -/
theorem proj_add_sub {x y : E3} (h : proj x = proj y) (z : E3) :
    proj (z + (y - x)) = proj z := by
  obtain ⟨h0, h1, n, hn⟩ := proj_eq_proj_iff.1 h
  refine (proj_eq_proj_iff.2 ⟨?_, ?_, n, ?_⟩).symm <;> simp [h0, h1, hn]

/-- The coordinates of three-space as a product of a plane and a line. -/
def coords : E3 ≃ₜ (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 1), x 2)
  invFun p := !₂[p.1.1, p.1.2, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj := by
  have h : IsLocalHomeomorph
      (fun p : (ℝ × ℝ) × ℝ => ((p.1, (p.2 : UnitAddCircle)) : SolidTube)) := fun p => by
    obtain ⟨e, he1, he2⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) p.2
    exact ⟨(OpenPartialHomeomorph.refl (ℝ × ℝ)).prod e, ⟨mem_univ _, he1⟩,
      funext fun q => Prod.ext rfl (congrFun he2 q.2)⟩
  exact h.comp coords.isLocalHomeomorph

instance : ChartedSpace E3 SolidTube :=
  isLocalHomeomorph_proj.chartedSpaceOfRightInverse proj_lift

/-- The points of a fibre are exchanged by translations. -/
theorem exists_deck (n : WithTop ℕ∞) (x y : E3) (h : proj x = proj y) :
    ∃ φ : E3 → E3, ContMDiffAt (𝓡 3) (𝓡 3) n φ x ∧ φ x = y ∧
      ∀ᶠ z in 𝓝 x, proj (φ z) = proj z :=
  ⟨fun z => z + (y - x), (contDiff_id.add contDiff_const).contMDiff.contMDiffAt, by simp,
    Eventually.of_forall (proj_add_sub h)⟩

instance (n : WithTop ℕ∞) : IsManifold (𝓡 3) n SolidTube :=
  isLocalHomeomorph_proj.isManifold_chartedSpaceOfRightInverse proj_lift (exists_deck n)

/-- The projection is smooth. -/
theorem contMDiff_proj (n : WithTop ℕ∞) : ContMDiff (𝓡 3) (𝓡 3) n proj :=
  isLocalHomeomorph_proj.contMDiff_of_chartedSpaceOfRightInverse proj_lift rfl (exists_deck n)

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj (n : WithTop ℕ∞) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) n proj :=
  isLocalHomeomorph_proj.isLocalDiffeomorph_of_chartedSpaceOfRightInverse proj_lift rfl
    (exists_deck n)

/-- Every point is the image of a point of three-space. -/
theorem proj_surjective : Function.Surjective proj := fun q => ⟨lift q, proj_lift q⟩

/-- The inverse of every preferred chart is the projection. -/
theorem extChartAt_symm_apply (q : SolidTube) (z : E3) : (extChartAt (𝓡 3) q).symm z = proj z := by
  have hc : chartAt E3 q =
      (isLocalHomeomorph_proj.localInverseAt (lift q)).trans (OpenPartialHomeomorph.refl E3) := rfl
  simp only [extChartAt, hc, mfld_simps]
  rw [isLocalHomeomorph_proj.localInverseAt_symm]

/-- Near a point over the domain of a preferred chart, that chart after the projection is a
translation. -/
theorem eventually_extChartAt_proj (q : SolidTube) {w₀ : E3}
    (h : proj w₀ ∈ (extChartAt (𝓡 3) q).source) :
    ∀ᶠ w in 𝓝 w₀, extChartAt (𝓡 3) q (proj w) = w + (extChartAt (𝓡 3) q (proj w₀) - w₀) := by
  have hc : ∀ z : SolidTube,
      extChartAt (𝓡 3) q z = isLocalHomeomorph_proj.localInverseAt (lift q) z := fun z => by
    have : chartAt E3 q =
        (isLocalHomeomorph_proj.localInverseAt (lift q)).trans (OpenPartialHomeomorph.refl E3) :=
      rfl
    simp only [extChartAt, this, mfld_simps]
  have hs : proj w₀ ∈ (isLocalHomeomorph_proj.localInverseAt (lift q)).source := by
    have : chartAt E3 q =
        (isLocalHomeomorph_proj.localInverseAt (lift q)).trans (OpenPartialHomeomorph.refl E3) :=
      rfl
    simpa only [extChartAt, this, mfld_simps] using h
  have key := isLocalHomeomorph_proj.localInverseAt_comp_eventuallyEq (x := w₀)
    (y := isLocalHomeomorph_proj.localInverseAt (lift q) (proj w₀))
    (φ := fun w => w + (isLocalHomeomorph_proj.localInverseAt (lift q) (proj w₀) - w₀))
    (continuous_id.add continuous_const).continuousAt (by simp)
    (Eventually.of_forall (proj_add_sub
      (isLocalHomeomorph_proj.apply_localInverseAt_of_mem hs).symm))
    ((isLocalHomeomorph_proj.localInverseAt (lift q)).map_source hs)
  filter_upwards [key] with w hw
  rw [hc, hc, hw]

/-- The changes of coordinates of tangent vectors are the identity. -/
theorem tangentCoordChange_eq_id {x y z : SolidTube} (hx : z ∈ (extChartAt (𝓡 3) x).source)
    (hy : z ∈ (extChartAt (𝓡 3) y).source) :
    tangentCoordChange (𝓡 3) x y z = ContinuousLinearMap.id ℝ E3 := by
  rw [tangentCoordChange_def]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hp : proj (extChartAt (𝓡 3) x z) = z := by
    rw [← extChartAt_symm_apply x]
    exact (extChartAt (𝓡 3) x).left_inv hx
  have hev : (extChartAt (𝓡 3) y ∘ (extChartAt (𝓡 3) x).symm) =ᶠ[𝓝 (extChartAt (𝓡 3) x z)]
      fun w => w + (extChartAt (𝓡 3) y (proj (extChartAt (𝓡 3) x z)) - extChartAt (𝓡 3) x z) := by
    filter_upwards [eventually_extChartAt_proj y (w₀ := extChartAt (𝓡 3) x z)
      (by rw [hp]; exact hy)] with w hw
    rw [Function.comp_apply, extChartAt_symm_apply, hw]
  rw [hev.fderiv_eq]
  simp

/-- The differential of the projection is the identity. -/
theorem mfderiv_proj (z : E3) :
    mfderiv (𝓡 3) (𝓡 3) proj z = ContinuousLinearMap.id ℝ E3 := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) proj z :=
    (contMDiff_proj 1 z).mdifferentiableAt one_ne_zero
  have h1 : mfderiv (𝓡 3) (𝓡 3) proj z =
      fderivWithin ℝ (extChartAt (𝓡 3) (proj z) ∘ proj) (range (𝓡 3)) z := hd.mfderiv
  have hev : (extChartAt (𝓡 3) (proj z) ∘ proj) =ᶠ[𝓝 z]
      fun w => w + (extChartAt (𝓡 3) (proj z) (proj z) - z) := by
    filter_upwards [eventually_extChartAt_proj (proj z) (mem_extChartAt_source (proj z))]
      with w hw
    exact hw
  rw [h1, modelWithCornersSelf_coe, range_id, fderivWithin_univ, hev.fderiv_eq]
  show fderiv ℝ (fun w : E3 => w + (extChartAt (𝓡 3) (proj z) (proj z) - z)) z = _
  simp

/-- The orientation of the tube that the projection preserves. -/
def orientation : Manifold.Orientation (𝓡 3) SolidTube where
  toFun _ := (Manifold.Orientation.euclidean 3).toFun 0
  locally_const x₀ := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx
    refine ⟨LinearEquiv.refl ℝ E3, fun v => ?_, ?_⟩
    · rw [tangentCoordChange_eq_id (mem_extChartAt_source x) hx]
      rfl
    · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
        (M := E3) (Fin (Module.finrank ℝ E3))) _

end SolidTube

end Manifold3
