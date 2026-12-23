import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc
import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Images of triangulations

An isomorphism of marked surfaces carries ideal arcs and ideal triangulations to ideal arcs and
ideal triangulations.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

namespace MarkedSurface.Iso

variable {S T : MarkedSurface} (f : S.Iso T)

lemma mapsTo_boundary : MapsTo f.toDiffeomorph S.boundary T.boundary := fun _ hx =>
  (f.toDiffeomorph.image_boundary (by simp)).subset (mem_image_of_mem _ hx)

lemma mapsTo_interior : MapsTo f.toDiffeomorph S.interior T.interior := fun x hx => by
  show f.toDiffeomorph x ∈ (𝓡∂ 2).interior T.carrier
  rw [← ModelWithCorners.compl_boundary]
  intro h
  obtain ⟨y, hy, e⟩ := (f.toDiffeomorph.image_boundary (by simp)).superset h
  exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hx (f.toDiffeomorph.injective e ▸ hy)

lemma apply_mem_marked_iff {x : S.carrier} : f.toDiffeomorph x ∈ T.marked ↔ x ∈ S.marked := by
  rw [← Finset.mem_coe, ← f.image_marked, (EquivLike.injective f.toDiffeomorph).mem_set_image,
    Finset.mem_coe]

/-- An isomorphism carries positive frames to positive frames. -/
lemma isPositiveFrame_iff (x : S.carrier) (v w : EuclideanSpace ℝ (Fin 2)) :
    MarkedSurface.IsPositiveFrame x v w ↔ MarkedSurface.IsPositiveFrame (f.toDiffeomorph x)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x w) := by
  obtain ⟨h, hf⟩ := f.isOrientationPreserving x
  refine (hf _).trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
  show mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x (![v, w] (Fin.cast finrank_euclideanSpace_fin i)) = _
  generalize Fin.cast finrank_euclideanSpace_fin i = j
  fin_cases j <;> rfl

end MarkedSurface.Iso

namespace IdealArc

variable {S T : MarkedSurface}

/-- The image of an ideal arc under an isomorphism of marked surfaces. -/
def map (f : S.Iso T) (a : IdealArc S) : IdealArc T where
  toFun := f.toDiffeomorph ∘ a.toFun
  continuousOn := f.toDiffeomorph.continuous.comp_continuousOn a.continuousOn
  zero_mem := f.apply_mem_marked_iff.2 a.zero_mem
  one_mem := f.apply_mem_marked_iff.2 a.one_mem
  injOn := f.toDiffeomorph.injective.comp_injOn a.injOn
  notMem_marked t ht h := a.notMem_marked t ht (f.apply_mem_marked_iff.1 h)
  contMDiffOn := f.toDiffeomorph.contMDiff.comp_contMDiffOn a.contMDiffOn
  immersion t ht := by
    rw [mfderiv_comp t (f.toDiffeomorph.mdifferentiable (by simp) _)
      ((a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp))]
    intro h
    refine a.immersion t ht
      ((f.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (a.toFun t)).injective ?_)
    exact h.trans (map_zero (f.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) _)).symm
  interior_or_boundary := a.interior_or_boundary.imp (fun h => f.mapsTo_interior.comp h)
    fun h => f.mapsTo_boundary.comp h

lemma inner_map (f : S.Iso T) (a : IdealArc S) :
    (a.map f).inner = f.toDiffeomorph '' a.inner :=
  image_comp f.toDiffeomorph a.toFun _

lemma IsBoundary.of_map {f : S.Iso T} {a : IdealArc S} (h : (a.map f).IsBoundary) :
    a.IsBoundary := a.isInterior_or_isBoundary.resolve_left fun hi =>
  (a.map f).not_isInterior_and_isBoundary
    ⟨(inner_map f a).subset.trans ((image_mono hi).trans f.mapsTo_interior.image_subset), h⟩

lemma IsInterior.of_map {f : S.Iso T} {a : IdealArc S} (h : (a.map f).IsInterior) :
    a.IsInterior := a.isInterior_or_isBoundary.resolve_right fun hb =>
  (a.map f).not_isInterior_and_isBoundary
    ⟨h, (inner_map f a).subset.trans ((image_mono hb).trans f.mapsTo_boundary.image_subset)⟩

end IdealArc

namespace IdealTriangulation

variable {S U : MarkedSurface}

/-- The image of an ideal triangulation under an isomorphism of marked surfaces. -/
def map (f : S.Iso U) (T : IdealTriangulation S) : IdealTriangulation U where
  numEdges := T.numEdges
  numFaces := T.numFaces
  edge i := (T.edge i).map f
  side := T.side
  face k := f.toDiffeomorph ∘ T.face k
  face_continuousOn k := f.toDiffeomorph.continuous.comp_continuousOn (T.face_continuousOn k)
  face_injOn k := f.toDiffeomorph.injective.comp_injOn (T.face_injOn k)
  face_contMDiffOn k := f.toDiffeomorph.contMDiff.comp_contMDiffOn (T.face_contMDiffOn k)
  face_positive k z hz := by
    have ho : IsOpen stdTriangleInterior :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).and
        ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).and
          (isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
            continuous_const))
    rw [mfderiv_comp z (f.toDiffeomorph.mdifferentiable (by simp) _)
      (((T.face_contMDiffOn k).contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))]
    exact (f.isPositiveFrame_iff _ _ _).1 (T.face_positive k z hz)
  face_side k n := by
    rw [IdealArc.inner_map]
    exact (f.toDiffeomorph.injective.injOn.bijOn_image).comp (T.face_side k n)
  notMem_marked k z hz h := T.notMem_marked k z hz (f.apply_mem_marked_iff.1 h)
  edge_disjoint i j hij := by
    show Disjoint _ _
    rw [IdealArc.inner_map, IdealArc.inner_map]
    exact (disjoint_image_iff (EquivLike.injective f.toDiffeomorph)).2 (T.edge_disjoint hij)
  face_disjoint i j hij := by
    show Disjoint _ _
    rw [image_comp, image_comp]
    exact (disjoint_image_iff (EquivLike.injective f.toDiffeomorph)).2 (T.face_disjoint hij)
  edge_face_disjoint i k := by
    rw [IdealArc.inner_map, image_comp]
    exact (disjoint_image_iff (EquivLike.injective f.toDiffeomorph)).2 (T.edge_face_disjoint i k)
  cover y := by
    obtain ⟨x, rfl⟩ := EquivLike.surjective f.toDiffeomorph y
    simp only [IdealArc.inner_map, image_comp, (EquivLike.injective f.toDiffeomorph).mem_set_image,
      f.apply_mem_marked_iff]
    exact T.cover x
  ncard_boundary i hi := T.ncard_boundary i hi.of_map
  ncard_interior i hi := T.ncard_interior i hi.of_map

end IdealTriangulation

end Canon

end
