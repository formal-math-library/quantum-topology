/-
The common eigenvalues of a surface of genus two and of a point on instanton homology.
-/
import Canon.Lemmas.Supplements.InstantonKnot.ProductValues

/-!
# The eigenvalues for a surface of genus two

In the product of a surface of genus two with the circle the operators of the surface and of a point
have the common eigenvalues `(0, 2)`, `(2, 2)` and `(-2, 2)` and their turns `(0, -2)`, `(2 i, -2)`
and `(-2 i, -2)`, for all data.

## Main result

* `Supplements.exists_hasValues_genusTwo`: the eigenvalues.
-/

open scoped Manifold ContDiff
open Module InstantonFloer.Admissible FurtherProofs.InstantonKnot

noncomputable section

namespace Supplements

attribute [local instance] Marked.finiteDimensional_homology

/-- **The common eigenvalues of a surface of genus two and of a point** in some closed
three-manifold with an oriented frame, for all data.  The value `2` of the surface occurs once. -/
theorem exists_hasValues_genusTwo :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡 3) M) (w : Set M) (R : FibreSurface (𝓡 3) M),
      Surface.IsOfType R.carrier 2 0 0 ∧ MeetsOddly R w ∧
        Nonempty (InstantonFloer.Closed.OrientedFrame o) ∧
          (∃ a : FloerData o w, Nonempty (OrientationData a)) ∧
            ∀ (a : FloerData o w) (d : OrientationData a), finrank ℂ d.homology = 8 ∧
              (∀ z p : ℂ, (∃ x ≠ 0, d.mu R x = z • x ∧ d.muPoint x = p • x) ↔
                p = 2 ∧ (z = 0 ∨ z = 2 ∨ z = -2) ∨
                  p = -2 ∧ (z = 0 ∨ z = 2 * Complex.I ∨ z = -(2 * Complex.I))) ∧
                finrank ℂ ↥(End.maxGenEigenspace (d.mu R) 2) = 1 := by
  obtain ⟨A, -, hA, -⟩ := Marked.exists_isTwistedProduct_finrank_le
  have hF := hA.isProductOf.nonempty_orientedFrame
  refine ⟨A.Y, _, _, inferInstance, inferInstance, inferInstance, inferInstance, A.orientation,
    A.curve, .ofMap A.contMDiff_surface A.norm_surface A.regular_surface, hA.1.isOfType,
    ⟨A.isTransverseCurve, A.odd_ncard⟩, hF, A.exists_orientationData hF, fun a d => ?_⟩
  obtain ⟨h8, hv⟩ := values_of_isTwistedProduct hA d
  refine ⟨h8, exists_eigenvector_iff hA d, ?_⟩
  have h1 := (finrank_jointEigenspace_of_isTwistedProduct hA d 1).1
  rw [Int.cast_one, mul_one, if_neg one_ne_zero, if_pos abs_one] at h1
  exact (maxGenEigenspace_two_eq (hA.isProductOf.commute_muPoint d A.isCircleMap_surface)
    hv).symm ▸ h1

end Supplements
