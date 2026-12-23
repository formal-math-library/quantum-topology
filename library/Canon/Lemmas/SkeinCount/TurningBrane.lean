/-
The flat brane with the radial field.
-/
import Canon.Lemmas.SkeinCount.FlatBrane
import Canon.Lemmas.SkeinCount.MovingField
import Canon.Lemmas.SkeinCount.TurningModel

/-!
# The turning brane

`ℝ³ ⊆ ℂ³` with the field `ξ(y) = y`, which has one zero.  The four-chain consists of the points
`e^{iπt} y` for `0 ≤ t ≤ 1`.  It turns about the zero from one copy of `ℝ³` to the other, and
between them it meets `ℝ³` in the zero only.

* `SkeinsOnBranes.Flat.turning`: the brane.
* `SkeinsOnBranes.Flat.startsAlongRays_turning`: the chain starts along the rays `±iξ`.
* `SkeinsOnBranes.Flat.eq_zero_of_turning`: between its ends it meets `ℝ³` in the zero only.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Flat

/-- The chain starts along the rays of the radial field. -/
theorem startsAlongRays_turning : StartsAlongRays (⇑real) (IM := 𝓡 3) (fun m => m) (turningMap 0)
    Slab.ends complexStructure := by
  intro m ν hν
  obtain ⟨r, w, hr, h⟩ := exists_inward_turningMap 0 m ν hν
  have hd (u : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (Sum.elim id id m) u = real u := by
    rw [mfderiv_eq_fderiv, real.fderiv]
    rfl
  exact ⟨r, w, hr, h.trans
    (congrArg₂ (fun p q : Fin 3 → ℂ => (sheetSign m * r) • mulI p + q) (hd _).symm (hd w).symm)⟩

/-- Between its ends the chain meets `ℝ³` in the zero of the field only. -/
theorem eq_zero_of_turning {w : Slab} (hw : w ∉ range Slab.ends) {m : EuclideanSpace ℝ (Fin 3)}
    (h : turningMap 0 w = real m) : m = 0 :=
  (turningMap_eq 0 hw h).2.2.trans (smul_zero _)

/-- The flat brane with the radial field `ξ(y) = y`, whose zero is the origin.  The chain turns
about the origin, from one copy of `ℝ³` to the other. -/
def turning : BraneFamily (fun _ : ℝ => symplectic) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  contDiffAt_form := symplectic.contDiffAt_localTwoForm
  ambientOrientation := ambient
  isPositive_ambientOrientation _ := isPositiveOrientation
  map _ := real
  contMDiff_map := real.contMDiff.comp contMDiff_snd
  isClosedEmbedding_map := isClosedEmbedding_track
  isLagrangian _ := isLagrangian
  orientation := Manifold.Orientation.euclidean 3
  metric _ := metric
  contMDiff_metric := metric.contMDiff.comp contMDiff_snd
  vectorField _ m := m
  contMDiff_vectorField := contMDiff_radial
  transverse_vectorField _ := surjective_sumDeriv_field (M := EuclideanSpace ℝ (Fin 3))
    (ξ := fun (_ : ℝ) m => m) contMDiff_radial transverse_radial
  Chain := Slab
  chainOrientation := Slab.orientation
  chainWeight := LocallyConstant.const _ 1
  chainMap _ := turningMap 0
  contMDiff_chainMap := (contMDiff_turningMap 0).comp contMDiff_snd
  isProperMap_chainMap := isProperMap_id.prodMap (isProperMap_turningMap 0)
  boundaryParam := Slab.ends
  boundaryOrientation := (Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)
  preserves_inl := Manifold.Orientation.preserves_inl _ _
  preserves_inr := Manifold.Orientation.preserves_inr _ _
  contMDiff_boundaryParam := Slab.contMDiff_ends
  isBoundary := Slab.isBoundary_ends
  chainWeight_boundaryParam _ := rfl
  chainMap_boundaryParam _ m := turningMap_ends 0 m
  startsAlongCovectors _ := exists_covector_turningMap 0 form_real form_real_mulI
  isTransverse _ _ hw _ h := surjective_sumDeriv_track
    (f := fun _ : ℝ => turningMap 0) (g := fun _ : ℝ => ⇑real)
    (((contMDiff_turningMap 0).comp contMDiff_snd).mdifferentiable (n := ∞) (by simp) _)
    ((real.contMDiff.comp contMDiff_snd).mdifferentiable (n := ∞) (by simp) _)
    (surjective_sumDeriv_turningMap 0 hw h)
  eventually_vectorField_eq_zero _ _ := .of_forall fun _ hw _ h => eq_zero_of_turning hw h

end SkeinsOnBranes.Flat
