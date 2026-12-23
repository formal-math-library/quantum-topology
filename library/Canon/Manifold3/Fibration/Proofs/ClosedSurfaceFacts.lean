/-
Closed surfaces other than the sphere and the projective plane.
-/
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Lemmas.Surface.ClosedClassification
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Closed surfaces other than the sphere and the projective plane

A compact connected surface without boundary has plane charts; when it is neither the sphere nor
has fundamental group of order two, its fundamental group has a non-trivial homomorphism to the
integers.

## Main results

* `Manifold3.hasPlaneCharts_of_boundary_eq_empty`
* `Manifold3.exists_hom_of_closed_surface`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]

omit [T2Space P] [CompactSpace P] [ConnectedSpace P] [IsManifold (𝓡∂ 2) ∞ P] in
/-- The interior of a surface without boundary is everything. -/
theorem manifoldInterior_eq_univ_of_boundary_eq_empty (hP : (𝓡∂ 2).boundary P = ∅) :
    Canon.manifoldInterior 2 P = univ := by
  refine compl_empty_iff.1 ?_
  rw [← hP, ← Canon.manifoldBoundary_eq_boundary]
  rfl

omit [T2Space P] [CompactSpace P] [ConnectedSpace P] [IsManifold (𝓡∂ 2) ∞ P] in
/-- A surface without boundary has plane charts. -/
theorem hasPlaneCharts_of_boundary_eq_empty (hP : (𝓡∂ 2).boundary P = ∅) :
    Canon.HasPlaneCharts P :=
  Canon.hasPlaneCharts_of_manifoldInterior_eq_univ
    (manifoldInterior_eq_univ_of_boundary_eq_empty hP)

omit [IsManifold (𝓡∂ 2) ∞ P] in
/-- **A closed surface other than the sphere and the projective plane** has a non-trivial
homomorphism of its fundamental group to the integers. -/
theorem exists_hom_of_closed_surface (hP : (𝓡∂ 2).boundary P = ∅)
    (hsph : IsEmpty (P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hP2 : ∀ x, IsEmpty (FundamentalGroup P x ≃* Multiplicative (ZMod 2))) (x : P) :
    ∃ χ : FundamentalGroup P x →* Multiplicative ℤ, χ ≠ 1 := by
  obtain ⟨cs, hcs⟩ := Canon.exists_chartedSpace_isManifold_of_surface
    (manifoldInterior_eq_univ_of_boundary_eq_empty hP)
  rcases @Surface.sphere_or_projectivePlane_or_exists_hom P _ _ _ _ cs hcs with
    ⟨⟨e⟩⟩ | ⟨q, hq, hfib⟩ | h
  · exact hsph.elim e
  · have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    obtain ⟨e⟩ := AlgebraicTopology.nonempty_mulEquiv_zmod_two_of_card_eq_two
      (AlgebraicTopology.card_fundamentalGroup_of_antipodal hq hfib x)
    exact (hP2 x).elim e
  · exact h x

end Manifold3
