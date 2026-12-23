/-
Relative singular homology of a pair whose subspace is the whole space.
-/
import Canon.AlgebraicTopology.Manifold.PoincareDuality

/-!
# Relative singular homology of a space modulo itself

For a subspace `A` of `X` which contains every point of `X`, the relative singular homology
`H_n(X, A; R)` of `TopCat.relativeSingularHomologyFunctor` vanishes in every degree.
-/

universe u

open CategoryTheory Limits

namespace TopCat

variable (R : Type u) [CommRing R] {X : TopCat.{u}}

/-- The relative singular homology of a space modulo a subspace which contains every point
vanishes. -/
theorem isZero_relativeSingularHomologyFunctor_obj_pair_of_forall_mem (A : Set X)
    (hA : ∀ p, p ∈ A) (n : ℤ) :
    IsZero ((relativeSingularHomologyFunctor R n).obj (pair X A)) := by
  obtain rfl : A = Set.univ := Set.eq_univ_of_forall hA
  have : IsIso (pair X Set.univ).hom :=
    (isoOfHomeo (X := of (Set.univ : Set X)) (Y := X) (Homeomorph.Set.univ X)).isIso_hom
  have hz : IsZero (cokernel ((normalizedSingularChainFunctor R).map (pair X Set.univ).hom)) :=
    isZero_cokernel_of_epi _
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    ((HomologicalComplex.eval _ _ n).map_isZero hz)

end TopCat
