/-
Spaces with the homology of a point are acyclic.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.CellComplement

/-!
# A space with the homology of a point is acyclic

The predicate `AlgebraicTopology.HasHomologyOfPoint R X` compares the singular homology of `X`
with coefficients in `R`, in every degree, with that of the one-point space.  The lemmas on
complements of cells, discs and knots are stated with the predicate
`SingularHomology.IsAcyclic` on subspaces: path-connected, and no homology in positive degrees
for a coefficient module.  This file passes from the first to the second.

## Main results

* `AlgebraicTopology.HasHomologyOfPoint.isZero_singularHomologyFunctor`: its homology with
  coefficients in the module `R` vanishes in positive degrees.
* `AlgebraicTopology.HasHomologyOfPoint.isAcyclic_univ`: the whole space, as a subspace of
  itself, is acyclic for the coefficient module `R`.
-/

universe v

open CategoryTheory

namespace AlgebraicTopology

namespace HasHomologyOfPoint

variable {R : Type v} [CommRing R] {X : Type} [TopologicalSpace X]

/-- The singular homology, with coefficients in the module `R`, of a space with the homology
of a point vanishes in positive degrees. -/
theorem isZero_singularHomologyFunctor (h : HasHomologyOfPoint R X) {i : ℕ} (hi : i ≠ 0) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{v} R) i).obj (ModuleCat.of R R)).obj
      (TopCat.of X)) := by
  have hsub : Subsingleton (singularHomology R i X) := by
    have : Subsingleton (singularHomology R i Unit) :=
      subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of R (ULift.{0} R)) hi Unit
    exact (h i).some.toEquiv.subsingleton
  have hz : Limits.IsZero (singularHomology R i X) := ModuleCat.isZero_of_subsingleton _
  -- the coefficient module `R` and its lift to the universe of the space are isomorphic
  let c : ModuleCat.of R R ≅ ModuleCat.of R (ULift.{0} R) := ULift.moduleEquiv.symm.toModuleIso
  exact hz.of_iso (((singularHomologyFunctor (ModuleCat.{v} R) i).mapIso c).app (TopCat.of X))

/-- **A space with the homology of a point is acyclic.**  Over a nontrivial ring `R`, a space
with the `R`-homology of a point is, as a subspace of itself, acyclic for the coefficient module
`R`: it is path-connected, since its zeroth homology is free of rank one on the set of path
components, and its homology vanishes in positive degrees. -/
theorem isAcyclic_univ [Nontrivial R] (h : HasHomologyOfPoint R X) :
    SingularHomology.IsAcyclic (ModuleCat.of R R) (Set.univ : Set X) := by
  refine ⟨?_, fun _ hi => (h.isZero_singularHomologyFunctor hi).of_iso
    (singularHomologyIsoOfHomeomorph (ModuleCat.of R R) _ (Homeomorph.Set.univ X))⟩
  -- the path components of `X` and of the point are in bijection
  obtain ⟨e⟩ := nonempty_zerothHomotopy_equiv_of_singularHomologyZero
    (A := ModuleCat.of R (ULift.{0} R)) (B := ModuleCat.of R (ULift.{0} R))
    ULift.moduleEquiv ULift.moduleEquiv (h 0).some
  have hu := pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace Unit)
  exact pathConnectedSpace_iff_univ.1
    (pathConnectedSpace_iff_zerothHomotopy.2 ⟨hu.1.map e.symm, e.subsingleton⟩)

end HasHomologyOfPoint

end AlgebraicTopology
