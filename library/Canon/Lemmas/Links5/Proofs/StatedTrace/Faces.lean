/-
The faces of a smooth triangulation as copies of a triangle with marked points.
-/
import Canon.Lemmas.Links5.Proofs.StatedTrace.FaceGluing
import Canon.Lemmas.Links5.Proofs.StatedTrace.Triangle
import Canon.Lemmas.Skein.TriangleCut

/-!
# The faces of a smooth triangulation as copies of a triangle with marked points

The characteristic maps of the faces of a smooth ideal triangulation, read on an ideal triangle with
marked points, project copies of this triangle onto the faces of the triangulation of the marked
surface that has the same edges.

## Main results

* `Links5.isFaceCover`: the characteristic maps as projections.
-/

open Set Canon
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {D : Type*} [TopologicalSpace D] {F E : Type*}
  {τ : Surface.IdealTriangulation D Unit (Fin 3)}

/-- The characteristic map of a face carries each side of the triangle bijectively to the edge of
this side. -/
theorem bijOn_edgeSet {X : Type*} [TopologicalSpace X] {lam : Surface.IdealTriangulation X F E}
    {χ : F → D → X} (hχ : lam.IsFaceMapFamily τ χ) (f : F) (k : Fin 3) :
    BijOn (χ f) (τ.edgeSet (τ.side () k)) (lam.edgeSet (lam.side f k)) := by
  refine ⟨fun x hx => hχ.image_edgeSet f k ▸ mem_image_of_mem _ hx, ?_,
    (hχ.image_edgeSet f k).superset⟩
  rintro _ ⟨⟨⟩, l, x, hl, hx, rfl⟩ _ ⟨⟨⟩, m, y, hm, hy, rfl⟩ h
  obtain rfl := τ.side_unit_injective hl
  obtain rfl := τ.side_unit_injective hm
  rw [hχ f x, hχ f y] at h
  have ht : (x : Fin 3 → ℝ) (m + 1) = (y : Fin 3 → ℝ) (m + 1) :=
    Surface.IdealTriangulation.IsSidePoint.param_eq (T := lam) ⟨x, hx, rfl, h⟩ ⟨y, hy, rfl, rfl⟩
  refine congrArg _ (Subtype.ext ?_)
  rw [Surface.eq_sideAt x.2 hx, Surface.eq_sideAt y.2 hy, ht]

variable [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {S P : MarkedSurface} {T : IdealTriangulation S}
  {U : IdealTriangulation P} {lam : Surface.IdealTriangulation S.punctured F E}
  {χ : F → D → S.punctured}

/-- The characteristic maps of a smooth triangulation, read on a triangle with marked points, are
projections onto the faces. -/
theorem isFaceCover (hlam : lam.IsSmooth (𝓡∂ 2) (puncturedOrientation S))
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (hχ : lam.IsFaceMapFamily τ χ) {eF : Fin T.numFaces ≃ F}
    {eE : Fin T.numEdges ≃ E} (hside : ∀ f k, eE (T.side f k) = lam.side (eF f) k)
    (hedge : ∀ i, (T.edge i).inner = Subtype.val '' lam.edgeSet (eE i)) (hP : P.IsIdealTriangle)
    {φ : P.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ D} (hφ : (puncturedOrientation P).Preserves o' φ)
    (hU : ∀ f k (x : P.punctured),
      (x : P.carrier) ∈ (U.edge (U.side f k)).inner ↔ φ x ∈ τ.edgeSet (τ.side () k)) :
    IsFaceCover T U fun f => χ (eF f) ∘ φ where
  isIdealTriangle := hP
  contMDiff f := (hχ.contMDiff hτ hlam _).comp φ.contMDiff
  orientation f := (Manifold.Orientation.preserves_ofOther_iff _ _ _).1
    ((hχ.preserves hτ hlam _).comp hφ
      ((hχ.contMDiff hτ hlam _).mdifferentiable (by simp)) (φ.mdifferentiable (by simp)))
  isQuotientMap := by
    have hq : Topology.IsQuotientMap (Sigma.map eF fun _ => φ :
        (_ : Fin T.numFaces) × P.punctured → (_ : F) × D) :=
      (isOpenMap_sigma_map.2 fun _ => φ.toHomeomorph.isOpenMap).isQuotientMap
        (Continuous.sigma_map fun _ => φ.continuous)
        (eF.surjective.sigma_map fun _ => φ.surjective)
    exact hχ.isQuotientMap.comp hq
  eq_or_mem_boundary f g x y h := by
    have hb : ∀ x : P.punctured, φ x ∈ (𝓡∂ 2).boundary D → (x : P.carrier) ∈ P.boundary :=
      fun x hx => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
        ((φ.isLocalDiffeomorph.preimage_boundary (by simp)).subset hx)
    exact (hχ.eq_or_mem_boundary h).imp (fun h => ⟨eF.injective h.1, φ.injective h.2⟩)
      fun h => ⟨hb x h.1, hb y h.2⟩
  bijOn f j k := by
    have h := bijOn_edgeSet hχ (eF f) k
    have he : lam.edgeSet (lam.side (eF f) k) =
        {y : S.punctured | (y : S.carrier) ∈ (T.edge (T.side f k)).inner} := by
      ext y
      rw [← hside, mem_ofPred_eq, hedge, Subtype.val_injective.mem_set_image]
    refine (he ▸ h).comp ⟨fun x hx => (hU j k x).1 hx, φ.injective.injOn, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := φ.surjective y
    exact ⟨x, (hU j k x).2 hy, rfl⟩

end Links5
