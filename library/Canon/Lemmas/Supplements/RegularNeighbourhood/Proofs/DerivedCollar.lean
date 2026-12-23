/-
Derived neighbourhoods in 3-manifolds are collar neighbourhoods.
-/
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.Derived
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.HalfLevel
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.JoinCollar

/-!
# Derived neighbourhoods as collar neighbourhoods

Let `X` be a finite subcomplex of a triangulated 3-manifold.  The complement of `X` in a derived
neighbourhood of `X` is the product of a surface and a half-line.

## Main result

* `Supplements.RegularNeighbourhood.exists_isCollarAround_derived`
-/

open Geometry Manifold3 Published2.DerivedSubdivision Set

namespace Supplements.RegularNeighbourhood

/-- **Derived neighbourhoods are collar neighbourhoods.**  Let `L` be a finite subcomplex of a
triangulation of a 3-manifold, and take the closed simplices of a second derived subdivision that
meet `L`.  There is a collar around the image of `L`, over a space with charts in the plane, such
that the image of the union of these simplices consists of the image of `L` and the points of the
collar up to height zero. -/
theorem exists_isCollarAround_derived {M E : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : SpaceTriangulation M E) {L : SimplicialComplex ℝ E} (hL : L ≤ T.complex)
    (hLf : L.faces.Finite) {c d : Finset E → E} (hc : IsCentreMap T.complex c)
    (hd : IsCentreMap (derivedSubdivision T.complex c hc) d) :
    ∃ (S : Set M) (G : S × ℝ → M), (∀ s : S, ∃ e : OpenPartialHomeomorph S ℂ, s ∈ e.source) ∧
      IsCollarAround (T.homeo '' {p | p.1 ∈ L.space}) G ∧
      T.homeo '' {p | ∃ s ∈ (derivedSubdivision (derivedSubdivision T.complex c hc) d hd).faces,
        (convexHull ℝ (s : Set E) ∩ L.space).Nonempty ∧ p.1 ∈ convexHull ℝ (s : Set E)} =
        T.homeo '' {p | p.1 ∈ L.space} ∪ G '' {z | z.2 ≤ 0} := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨f, hbij, hcont, hfin, W, A, -, hW, hX, hD⟩ := exists_weights_derived T hL hLf hc hd
  obtain ⟨G, hG, hG0⟩ := exists_isCollarAround_height W A
  refine ⟨{p | height W A p = 1 / 2}, G, exists_planeChart_level hbij hcont hfin hW A
    (by norm_num) (by norm_num), hX ▸ hG, ?_⟩
  rw [← hX]
  refine Eq.trans (congrArg _ (ext fun p => ?_)) (hD.symm.trans hG0)
  simp [and_assoc]

end Supplements.RegularNeighbourhood
