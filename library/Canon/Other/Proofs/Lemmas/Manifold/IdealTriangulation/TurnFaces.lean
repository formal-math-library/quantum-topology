import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.Quad
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SquareModel

/-!
# Turning the faces of a triangulation

Each face map of a triangulation may be preceded by a turn of the standard triangle. This gives a
triangulation with the same edges and faces, whose sides are numbered from other vertices.

## Main definitions

* `Canon.IdealTriangulation.turnFaces`: the triangulation with turned faces.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

/-- A turn is affine. -/
lemma hasFDerivAt_triangleTurn (d : Fin 3) (z : EuclideanPlane) :
    HasFDerivAt (triangleTurn d) (planeFrameMap (stdTriangleVertex (1 + d) - stdTriangleVertex d)
      (stdTriangleVertex (2 + d) - stdTriangleVertex d)) z :=
  ((planeFrameMap _ _).hasFDerivAt).const_add _

/-- A turn is smooth. -/
lemma contDiff_triangleTurn (d : Fin 3) : ContDiff ℝ ∞ (triangleTurn d) :=
  contDiff_const.add (planeFrameMap _ _).contDiff

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A triangulation with each face turned: the side `k` of the face `f` is the side `k + d f` of
before. -/
def turnFaces (d : Fin T.numFaces → Fin 3) : IdealTriangulation S where
  numEdges := T.numEdges
  numFaces := T.numFaces
  edge := T.edge
  side f k := T.side f (k + d f)
  face f := T.face f ∘ triangleTurn (d f)
  face_continuousOn f := (T.face_continuousOn f).comp (continuous_triangleTurn _).continuousOn
    fun _ => triangleTurn_mem _
  face_injOn f := (T.face_injOn f).comp (fun z _ w _ e => by
      simpa [triangleTurn_add, triangleTurn_zero] using congrArg (triangleTurn (-d f)) e)
    fun _ => triangleTurn_mem_interior _
  face_contMDiffOn f := (T.face_contMDiffOn f).comp (contDiff_triangleTurn _).contMDiff.contMDiffOn
    fun _ => triangleTurn_mem_interior _
  face_positive f z hz := by
    set w := triangleTurn (d f) z
    have hw : w ∈ stdTriangleInterior := triangleTurn_mem_interior _ hz
    set a := stdTriangleVertex (1 + d f) - stdTriangleVertex (d f)
    set b := stdTriangleVertex (2 + d f) - stdTriangleVertex (d f)
    set D : EuclideanPlane →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (T.face f) w
    have hc : HasMFDerivAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (T.face f ∘ triangleTurn (d f)) z
        (D.comp (planeFrameMap a b)) :=
      (((T.face_contMDiffOn f).contMDiffAt
        (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hw)).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp z (hasFDerivAt_triangleTurn _ z).hasMFDerivAt
    have hexp : ∀ v, D v =
        v 0 • D (EuclideanSpace.single 0 1) + v 1 • D (EuclideanSpace.single 1 1) := fun v => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext i
      fin_cases i <;> simp
    rw [hc.mfderiv]
    show MarkedSurface.IsPositiveFrame _ (D (planeFrameMap a b (EuclideanSpace.single 0 1)))
      (D (planeFrameMap a b (EuclideanSpace.single 1 1)))
    rw [hexp (planeFrameMap a b _), hexp (planeFrameMap a b (EuclideanSpace.single 1 1))]
    refine MarkedSurface.IsPositiveFrame.comp_det (T.face_positive f w hw) ?_
    simp only [a, b, planeFrameMap_apply]
    generalize d f = e
    fin_cases e <;> simp [stdTriangleVertex, Fin.add_def]
  face_side f k := by
    rw [← (T.face_side f (k + d f)).image_eq, ← triangleTurn_image_side (d f) k]
    refine ⟨fun z hz => mem_image_of_mem _ (mem_image_of_mem _ hz), ?_, ?_⟩
    · refine ((T.face_side f (k + d f)).injOn.comp (fun z _ w _ e => by
        simpa [triangleTurn_add, triangleTurn_zero] using congrArg (triangleTurn (-d f)) e)
        fun z hz => ?_)
      rw [← triangleTurn_image_side]
      exact mem_image_of_mem _ hz
    · rw [← image_comp]
      exact surjOn_image _ _
  notMem_marked f z hz := T.notMem_marked f _ (triangleTurn_mem_interior _ hz)
  edge_disjoint := T.edge_disjoint
  face_disjoint f g h := (T.face_disjoint h).mono
    (image_comp (T.face f) _ _ ▸ image_mono
      (mapsTo_iff_image_subset.1 fun _ => triangleTurn_mem_interior _))
    (image_comp (T.face g) _ _ ▸ image_mono
      (mapsTo_iff_image_subset.1 fun _ => triangleTurn_mem_interior _))
  edge_face_disjoint i f := (T.edge_face_disjoint i f).mono_right
    (image_comp (T.face f) _ _ ▸ image_mono
      (mapsTo_iff_image_subset.1 fun _ => triangleTurn_mem_interior _))
  cover x := by
    rcases T.cover x with h | h | ⟨f, z, hz, rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨f, triangleTurn (-d f) z, triangleTurn_mem_interior _ hz,
        by simp [triangleTurn_add, triangleTurn_zero]⟩)
  ncard_boundary i hi := by
    rw [← T.ncard_boundary i hi]
    exact ncard_preimage_of_injective_subset_range (s := {p | T.side p.1 p.2 = i})
      (f := fun p : Fin T.numFaces × Fin 3 => (p.1, p.2 + d p.1))
      (fun p q e => by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
        rw [h₁] at h₂
        exact Prod.ext h₁ (add_right_cancel h₂))
      fun p _ => ⟨(p.1, p.2 - d p.1), by simp⟩
  ncard_interior i hi := by
    rw [← T.ncard_interior i hi]
    exact ncard_preimage_of_injective_subset_range (s := {p | T.side p.1 p.2 = i})
      (f := fun p : Fin T.numFaces × Fin 3 => (p.1, p.2 + d p.1))
      (fun p q e => by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
        rw [h₁] at h₂
        exact Prod.ext h₁ (add_right_cancel h₂))
      fun p _ => ⟨(p.1, p.2 - d p.1), by simp⟩

end Canon.IdealTriangulation

end
