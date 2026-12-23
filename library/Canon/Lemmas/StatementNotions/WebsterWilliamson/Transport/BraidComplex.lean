import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BraidConstructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Equivariant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Extension

/-!
# The complex of a closed braid, on charts and on the lisse-étale site

## Main results

* `WebsterWilliamson.nonempty_foldr_toSystem_iso`: the iterated extensions of the constant sheaf
  from the open cells of the crossings.
* `WebsterWilliamson.Weil.latticeComplex_foldr`: they are equivariant constructible complexes.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] (s : Fin w.length → Bool)

/-- The complexes of a closed braid on the charts and on the lisse-étale site. -/
theorem nonempty_foldr_toSystem_iso [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
    {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) :
    Nonempty ((toSystem (braidStack w k) F R).mapDerivedPlus.obj ((List.finRange w.length).foldr
        (fun a ↦ (extension F R (braidStack.letter w k a).openPart (s a)).obj)
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ ∅))) ≅
      (List.finRange w.length).foldr
        (fun a ↦ ((Weil.restriction F (braidStack.letter w k a).openPart R).mapDerivedPlus ⋙
          Weil.extension F R _ (s a)).obj)
        ((Plus.singleFunctor _ 0).obj (Weil.constantSystem _ F θ))) := by
  let T := toSystem (braidStack w k) F R
  obtain ⟨e⟩ := nonempty_foldr_obj_iso T.mapDerivedPlus
    (fun a ↦ nonempty_extension_toSystem_iso F R (braidStack.letter w k a).openPart (s a))
    (List.finRange w.length) ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ ∅))
  obtain ⟨e'⟩ := nonempty_foldr_mapIso (fun a ↦
    (Weil.restriction F (braidStack.letter w k a).openPart R).mapDerivedPlus ⋙
      Weil.extension F R _ (s a)) (List.finRange w.length)
      ((singlePlusIso T).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso θ))
  exact ⟨e ≪≫ e'⟩

/-- The complex of a closed braid is an equivariant constructible complex. -/
theorem Weil.latticeComplex_foldr [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] :
    latticeComplex (braidStack w k) F E ((List.finRange w.length).foldr
      (fun a ↦ ((restriction F (braidStack.letter w k a).openPart _).mapDerivedPlus ⋙
        extension F _ _ (s a)).obj)
      ((Plus.singleFunctor _ 0).obj (constantSystem _ F (1 : Aut (adicQuotients ℓ _))))) := by
  obtain ⟨e⟩ := nonempty_foldr_toSystem_iso (k := k) w F s
    (1 : Aut (adicQuotients ℓ (IntegerRing E)))
  have h := constructibleComplex_foldr_extension (k := k) w F ℓ (1 : (IntegerRing E)ˣ) s
  rw [map_one] at h
  have : (Weil.latticeComplex (braidStack w k) F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  exact ObjectProperty.prop_of_iso _ e ((inverseImage_latticeComplex _ F E).ge _ h)

end WebsterWilliamson
