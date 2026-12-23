import Canon.Lemmas.Manifold.Orientation.Homeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Euclidean
import Canon.Surface.Torus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Isometry

/-!
# Products of the circle with an orientable surface

The product of the circle with an orientable surface charted over the half-plane, with or without
boundary, has an atlas of class `C¹` over the half-space of dimension 3 for which it is
orientable; so has the open solid torus `ℂ × S¹`. The atlas is written out, so that the file does
not depend on the notion of an orientable 3-manifold used for Seifert fibrations.
-/

open scoped Manifold

namespace Manifold3

/-- The product of the circle with an orientable surface charted over the half-plane, with or
without boundary, has an atlas of class `C¹` over the half-space of dimension 3 for which it is
orientable: the product is charted with the two coordinates of the surface first, and oriented by
the product orientation. -/
theorem exists_isOrientable_circle_prod {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) 1 P]
    (h : Manifold.IsOrientableB (𝓡∂ 2) P) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (Circle × P))
      (_ : IsManifold (𝓡∂ 3) 1 (Circle × P)), Manifold.IsOrientableB (𝓡∂ 3) (Circle × P) := by
  obtain ⟨o⟩ := h
  -- the coordinates of the surface first, the coordinate of the circle last
  obtain ⟨e, he⟩ : ∃ e : Fin 1 ⊕ Fin 2 ≃ Fin 3, e (Sum.inr 0) = 0 :=
    ⟨(Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv, rfl⟩
  exact Manifold.exists_isOrientable_of_homeomorph
    (Manifold.EuclideanProdOverHalfSpace.diffeomorph e he (Circle × P) 1).toHomeomorph.symm
    ((Manifold.EuclideanProdOverHalfSpace.isOrientable_iff e he (Circle × P)).2
      ⟨Surface.circleOrientation.prod o⟩)

/-- The open solid torus `ℂ × S¹` has an atlas of class `C¹` over the half-space of dimension 3
for which it is orientable: it is the product of the circle and the plane. -/
theorem exists_isOrientable_complex_prod_circle :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (ℂ × Circle))
      (_ : IsManifold (𝓡∂ 3) 1 (ℂ × Circle)), Manifold.IsOrientableB (𝓡∂ 3) (ℂ × Circle) := by
  obtain ⟨cs, hman, ho⟩ := exists_isOrientable_circle_prod
    (P := Manifold.OverHalfSpace 2 (EuclideanSpace ℝ (Fin 2)))
    ⟨Manifold.OverHalfSpace.orientation 2 (Manifold.Orientation.euclidean 2)⟩
  exact Manifold.exists_isOrientable_of_homeomorph
    (((Homeomorph.refl Circle).prodCongr
      ((Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) 1).toHomeomorph.symm.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.symm)).trans (Homeomorph.prodComm _ _)) ho

end Manifold3
