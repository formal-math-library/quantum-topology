/-
The flat brane for a form with a magnetic term.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.SkeinCount.ConstantForm
import Canon.Lemmas.SkeinCount.Magnetic.Form
import Canon.Lemmas.SkeinCount.NonvanishingField
import Canon.Lemmas.SkeinCount.RayLaw

/-!
# The flat brane for a form with a magnetic term

`ℝ³`, with its vector field and its chain, is a brane also for the standard form with a magnetic
term.

## Main definition

* `SkeinsOnBranes.MagneticTerm.brane`: the brane.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace SkeinsOnBranes.MagneticTerm

open Flat

variable (T : MagneticTerm)

theorem chainMap_mem (w : Chain) : Flat.chainMap w ∈ T.space :=
  T.mem_space.2 fun h h' => T.chainMap_notMem w h' (frontier_subset_closure h)

/-- The two half-spaces over `ℝ³`. -/
def chainMap (w : Chain) : T.space :=
  ⟨Flat.chainMap w, T.chainMap_mem w⟩

theorem real_mem (x : EuclideanSpace ℝ (Fin 3)) : Flat.real x ∈ T.space :=
  Flat.chainMap_boundaryParam (Sum.inl x) ▸ T.chainMap_mem _

/-- The points of `ℝ³`. -/
def real (x : EuclideanSpace ℝ (Fin 3)) : T.space :=
  ⟨Flat.real x, T.real_mem x⟩

theorem contMDiff_real : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ T.real :=
  Holed.contMDiff_of_val Flat.real.contMDiff

theorem contMDiff_chainMap : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ T.chainMap :=
  Holed.contMDiff_of_val Flat.contMDiff_chainMap

theorem mfderiv_real (x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) T.real x = mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real x :=
  (Holed.mfderiv_val_comp (T.contMDiff_real.mdifferentiableAt (by simp))).symm

theorem mfderiv_chainMap (w : Chain) : mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) T.chainMap w =
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) Flat.chainMap w :=
  (Holed.mfderiv_val_comp (T.contMDiff_chainMap.mdifferentiableAt (by simp))).symm

/-- On `ℝ³` the form is the standard one. -/
theorem form_real (x : EuclideanSpace ℝ (Fin 3)) (v w : Fin 3 → ℂ) :
    T.form (Flat.real x) ![v, w] = Flat.form ![v, w] := by
  have h : T.factor (Flat.real x) = 0 := by
    rw [← show Flat.chainMap _ = Flat.real x from Flat.chainMap_boundaryParam (Sum.inl x), factor]
    split_ifs with hs
    · exact T.density_eq_zero _ fun h => T.chainMap_notMem _ h (subset_closure hs)
    · rfl
  rw [form_apply, h, zero_mul, add_zero]

theorem isLagrangian : T.symplectic.IsLagrangianEmbedding (𝓡 3) T.real := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := Flat.isLagrangian
  refine ⟨⟨.of_comp T.contMDiff_real.continuous continuous_subtype_val h1, T.contMDiff_real,
    fun y => ?_⟩, h4, fun y v w => ?_⟩
  · rw [mfderiv_real]
    exact h3 y
  · rw [mfderiv_real]
    exact (T.form_real y _ _).trans (h5 y v w)

theorem isProperMap_chainMap : IsProperMap T.chainMap :=
  isProperMap_of_comp_of_inj T.contMDiff_chainMap.continuous continuous_subtype_val
    Flat.isProperMap_chainMap Subtype.val_injective

theorem isClosedEmbedding_real : Topology.IsClosedEmbedding T.real := by
  have h : Topology.IsClosedEmbedding Flat.real :=
    Flat.real.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 real_injective)
  exact .of_continuous_injective_isClosedMap T.contMDiff_real.continuous
    (fun x y hxy => h.injective (congrArg Subtype.val hxy))
    (isProperMap_of_comp_of_inj T.contMDiff_real.continuous continuous_subtype_val
      h.isProperMap Subtype.val_injective).isClosedMap

theorem chainMap_boundaryParam (m : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :
    T.chainMap (boundaryParam m) = T.real (Sum.elim id id m) :=
  Subtype.ext (Flat.chainMap_boundaryParam m)

theorem chainMap_notMem_range (w : Chain) (hw : w ∉ range boundaryParam) :
    T.chainMap w ∉ range T.real :=
  fun ⟨x, hx⟩ => Flat.chainMap_notMem w hw ⟨x, congrArg Subtype.val hx⟩

/-- The half-spaces start along the rays. -/
theorem startsAlongRays : StartsAlongRays T.real (IM := 𝓡 3) (fun _ => field) T.chainMap
    boundaryParam (Holed.openStructure T.space) := fun m ν hν => by
  rw [mfderiv_chainMap, mfderiv_real]
  exact Flat.exists_inward m ν hν

theorem symplectic_dual (m : EuclideanSpace ℝ (Fin 3)) (w : TangentSpace (𝓡 3) m) :
    T.symplectic.toFun (T.real m) ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) T.real m w,
      Holed.openStructure T.space (T.real m) (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) T.real m field)] =
      metric.inner m field w := by
  rw [mfderiv_real]
  exact (T.form_real m _ _).trans (Flat.symplectic_dual m w)

theorem isPositiveOrientation :
    T.symplectic.IsPositiveOrientation (ambient.restrictOpens T.space) := by
  intro x
  have hs := (T.scale_sq x.1).1
  have hd := T.det_change_pos hs
  let e : (Fin 3 → ℂ) ≃ₗ[ℝ] Fin 3 → ℂ := LinearEquiv.ofIsUnitDet
    (f := T.change (T.scale x.1)) (v := frame) (v' := frame) (by
      rw [LinearMap.det_toMatrix]
      exact isUnit_iff_ne_zero.2 hd.ne')
  refine ⟨frame.map e, fun i j hij => ?_, ?_⟩
  · refine (T.form_change x.1 (frame i) (frame j)).trans ?_
    rw [frame_apply, frame_apply]
    exact form_frame (i.cast finrank_complex_three) (j.cast finrank_complex_three) hij
  · exact (Basis.orientation_map frame e).trans
      ((Orientation.map_eq_iff_det_pos frame.orientation e (by simp)).2 hd)

/-- The flat brane, constant in time, for the form with the magnetic term. -/
def brane : RadialBraneFamily (fun _ : ℝ => T.symplectic) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  contDiffAt_form := T.symplectic.contDiffAt_localTwoForm
  ambientOrientation := ambient.restrictOpens T.space
  isPositive_ambientOrientation _ := T.isPositiveOrientation
  map _ := T.real
  contMDiff_map := T.contMDiff_real.comp contMDiff_snd
  isClosedEmbedding_map := Topology.IsClosedEmbedding.id.prodMap T.isClosedEmbedding_real
  isLagrangian _ := T.isLagrangian
  orientation := Manifold.Orientation.euclidean 3
  metric _ := metric
  contMDiff_metric := metric.contMDiff.comp contMDiff_snd
  vectorField _ _ := field
  contMDiff_vectorField := contMDiff_field
  transverse_vectorField _ _ h := absurd h field_ne_zero
  Chain := Chain
  chainOrientation := chainOrientation
  chainWeight := LocallyConstant.const _ 1
  chainMap _ := T.chainMap
  contMDiff_chainMap := T.contMDiff_chainMap.comp contMDiff_snd
  isProperMap_chainMap := isProperMap_id.prodMap T.isProperMap_chainMap
  boundaryParam := boundaryParam
  boundaryOrientation := (Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)
  preserves_inl := Manifold.Orientation.preserves_inl _ _
  preserves_inr := Manifold.Orientation.preserves_inr _ _
  contMDiff_boundaryParam := contMDiff_boundaryParam
  isBoundary := isBoundary_boundaryParam
  chainWeight_boundaryParam _ := rfl
  chainMap_boundaryParam _ m := T.chainMap_boundaryParam m
  startsAlongCovectors _ := T.startsAlongRays.startsAlongCovectors T.isLagrangian T.symplectic_dual
  isTransverse _ w hw m h := absurd ⟨m, h.symm⟩ (T.chainMap_notMem_range w hw)
  eventually_vectorField_eq_zero _ _ := .of_forall fun w hw m h =>
    absurd ⟨m, h.symm⟩ (T.chainMap_notMem_range w hw)
  chainMap_notMem _ w hw := T.chainMap_notMem_range w hw
  chainComponent := LocallyConstant.const _ (0 : EuclideanSpace ℝ (Fin 3))
  chainComponent_boundaryParam _ := Subsingleton.elim _ _

end SkeinsOnBranes.MagneticTerm
