import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Skein.StatedInsertion

/-!
# Oriented half-discs and embedded half-planes

The injective oriented half-discs are the positive open embeddings of the half-plane.  An oriented
half-disc which is injective on the standard half-disc only becomes one after the half-plane is
compressed into the standard half-disc, which does not move the points near the centre.

## Main results

* `Published3.Links.Tangles.isPositiveHalfPlaneChart_iff`
* `Published3.Links.Tangles.isPositiveHalfPlaneChart_comp_halfDiscCompress`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

/-- An injective oriented half-disc is an embedded oriented half-plane. -/
theorem isPositiveHalfPlaneChart_of_injective (h : Skein.IsOrientedHalfDisc o ψ)
    (hinj : Injective ψ) : IsPositiveHalfPlaneChart o.toOther ψ := by
  have hpos : ∀ p, Canon.IsPositiveFrame (o.toOther.orient (ψ p)) fun i =>
      Canon.differential (𝓡∂ 2) (𝓡∂ 2) ψ p
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)) := fun p => by
    obtain ⟨e, h'⟩ := (Manifold.Orientation.preserves_toOther_iff _ _ ψ).2 h.2.1 p
    refine (h' fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)).1 ?_
    show Canon.IsPositiveFrame (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr _) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) _
    rw [← Module.Basis.orientation_reindex, Canon.Basis.isPositiveFrame_orientation,
      Module.Basis.det_reindex]
    refine zero_lt_one.trans_eq ((Module.Basis.det_self _).symm.trans (congrArg _ ?_))
    funext i
    simp
  refine ⟨.of_continuous_injective_isOpenMap h.1.continuous hinj
    (IsLocalDiffeomorph.isOpenMap (I := 𝓡∂ 2) (J := 𝓡∂ 2) (n := ∞) fun p =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary h.1
        (StatedCharacter.bijective_of_isPositiveFrame (hpos p)) (.of_forall fun q hq => ?_)),
    h.1, hpos⟩
  exact (h.2.2.2 q).2 (le_antisymm (not_lt.1 fun h0 =>
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hq ((isInteriorPoint_halfPlane q).2 h0))
    q.2)

/-- **The embedded oriented half-planes** are the injective oriented half-discs. -/
theorem isPositiveHalfPlaneChart_iff :
    IsPositiveHalfPlaneChart o.toOther ψ ↔ Skein.IsOrientedHalfDisc o ψ ∧ Injective ψ :=
  ⟨fun h => ⟨Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart h, h.1.injective⟩,
    fun h => isPositiveHalfPlaneChart_of_injective h.1 h.2⟩

/-- **An oriented half-disc, compressed, is an embedded oriented half-plane.** -/
theorem isPositiveHalfPlaneChart_comp_halfDiscCompress (h : Skein.IsOrientedHalfDisc o ψ) :
    IsPositiveHalfPlaneChart o.toOther (ψ ∘ Skein.halfDiscCompress) := by
  have hinj : Injective (ψ ∘ Skein.halfDiscCompress) := fun x y e =>
    Skein.injective_halfDiscCompress (h.2.2.1 (Skein.halfDiscCompress_mem_standardHalfDisc x)
      (Skein.halfDiscCompress_mem_standardHalfDisc y) e)
  exact isPositiveHalfPlaneChart_of_injective ⟨h.1.comp Skein.contMDiff_halfDiscCompress,
    fun x => (h.2.1 (Skein.halfDiscCompress x)).comp (Skein.preserves_halfDiscCompress x)
      (h.1.mdifferentiableAt (by simp))
      (Skein.contMDiff_halfDiscCompress.mdifferentiableAt (by simp)),
    hinj.injOn, fun x => (h.2.2.2 _).trans (Skein.halfDiscCompress_val_zero_eq_zero_iff x)⟩ hinj

end Published3.Links.Tangles
