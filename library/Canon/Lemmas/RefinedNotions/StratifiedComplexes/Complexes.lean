import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Complexes with stratified constructible cohomology

The complexes of `D_{T,L}` are closed under isomorphisms and shifts.

## Main results

* `RefinedNotions.StratifiedComplexes.stratifiedConstructibleComplexes_singleFunctor_iff`: a sheaf in
  one degree lies in `D_{T,L}` exactly when it is `(T, L)`-constructible.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry

namespace RefinedNotions.StratifiedComplexes

variable {R : Type u} [CommRing R] {X S : Scheme.{u}} {s : X ⟶ S}
  [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]
  {T : Scheme.EtaleConstructibilityPair R s}

/-- A sheaf placed in one degree lies in `D_{T,L}` exactly when it is `(T, L)`-constructible. -/
theorem stratifiedConstructibleComplexes_singleFunctor_iff (n : ℤ)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    Scheme.stratifiedConstructibleComplexes T ((DerivedCategory.singleFunctor _ n).obj F) ↔
      T.IsConstructible F := by
  have e := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) n).app F
  refine ⟨fun h => isConstructible_of_iso e.symm (h.2 n), fun h =>
    ⟨⟨⟨n, inferInstanceAs (((DerivedCategory.singleFunctor _ n).obj F).IsGE n)⟩,
      ⟨n, inferInstanceAs (((DerivedCategory.singleFunctor _ n).obj F).IsLE n)⟩⟩, fun i => ?_⟩⟩
  rcases lt_trichotomy i n with hi | rfl | hi
  · exact isConstructible_of_isZero T (DerivedCategory.isZero_of_isGE _ n i hi)
  · exact isConstructible_of_iso e h
  · exact isConstructible_of_isZero T (DerivedCategory.isZero_of_isLE _ n i hi)

/-- The complexes of `D_{T,L}` may be replaced by isomorphic ones. -/
instance : (Scheme.stratifiedConstructibleComplexes T).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨ObjectProperty.prop_of_iso _ e h.1, fun i =>
    isConstructible_of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm) (h.2 i)⟩

/-- The shifts of the complexes of `D_{T,L}` lie in `D_{T,L}`. -/
instance : (Scheme.stratifiedConstructibleComplexes T).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K h => ⟨ObjectProperty.le_shift _ n _ h.1, fun i =>
    isConstructible_of_iso (((DerivedCategory.homologyFunctor _ 0).shiftIso n i (n + i) rfl).app K)
      (h.2 (n + i))⟩⟩

end RefinedNotions.StratifiedComplexes
