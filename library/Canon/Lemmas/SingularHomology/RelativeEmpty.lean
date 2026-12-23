/-
Relative singular homology of a pair with an empty subspace.
-/
import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.Lemmas.SingularHomology.NormalizedChainValues

/-!
# Relative singular homology of a pair with an empty subspace

For an empty subspace `A` of `X`, the relative singular homology `H_n(X, A; R)` of
`TopCat.relativeSingularHomologyFunctor` is the homology of the normalized singular chain complex
of `X`.  For a space `X` with one point it is therefore `R` in degree `0` and zero in the other
degrees.

## Main definitions

* `TopCat.homologyIsoRelativeSingularHomologyOfIsEmpty`: `H_n(X; R) ≅ H_n(X, A; R)` for empty `A`.
* `TopCat.relativeSingularHomologyZeroIsoOfUnique`: `H_0(X, A; R) ≅ R` for a one-point space `X`
  and empty `A`.
-/

universe u

open CategoryTheory Limits

namespace TopCat

variable (R : Type u) [CommRing R] {X : TopCat.{u}}

/-- For an empty subspace `A`, the chains of `X` map isomorphically onto the relative chains of
the pair `(X, A)`. -/
theorem isIso_cokernel_π_normalizedSingularChainFunctor_map_pair_hom (A : Set X) [IsEmpty A] :
    IsIso (cokernel.π ((normalizedSingularChainFunctor R).map (pair X A).hom)) := by
  have h : (normalizedSingularChainFunctor R).map (pair X A).hom = 0 :=
    (isZero_normalizedSingularChainComplex_of_isEmpty R (of A)).eq_of_src _ _
  rw [h]
  infer_instance

/-- For an empty subspace `A`, the homology of the normalized singular chain complex of `X` is
the relative singular homology of the pair `(X, A)`. -/
noncomputable def homologyIsoRelativeSingularHomologyOfIsEmpty (A : Set X) [IsEmpty A] (n : ℤ) :
    (normalizedSingularChains R X).homology n ≅
      (relativeSingularHomologyFunctor R n).obj (pair X A) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (@asIso _ _ _ _ (cokernel.π ((normalizedSingularChainFunctor R).map (pair X A).hom))
      (isIso_cokernel_π_normalizedSingularChainFunctor_map_pair_hom R A))

/-- The relative singular homology of a space with at most one point, relative to an empty
subspace, vanishes in every degree other than `0`. -/
theorem isZero_relativeSingularHomologyFunctor_obj_pair_of_subsingleton [Subsingleton X]
    (A : Set X) [IsEmpty A] {n : ℤ} (hn : n ≠ 0) :
    IsZero ((relativeSingularHomologyFunctor R n).obj (pair X A)) :=
  (isZero_normalizedSingularChainComplex_homology_of_ne_zero R X hn).of_iso
    (homologyIsoRelativeSingularHomologyOfIsEmpty R A n).symm

/-- The relative singular homology in degree `0` of a one-point space, relative to an empty
subspace, is the ring of coefficients. -/
noncomputable def relativeSingularHomologyZeroIsoOfUnique [Unique X] (A : Set X) [IsEmpty A] :
    (relativeSingularHomologyFunctor R 0).obj (pair X A) ≅ ModuleCat.of R R :=
  (homologyIsoRelativeSingularHomologyOfIsEmpty R A 0).symm ≪≫
    normalizedSingularChainComplexHomologyZeroIso R X

end TopCat
