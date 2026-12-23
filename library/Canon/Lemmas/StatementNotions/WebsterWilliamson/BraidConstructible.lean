import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.UnitShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ExtensionMember
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible

/-!
# Extensions from the open cells of a closed braid are constructible

## Main results

* `WebsterWilliamson.constructibleComplex_foldr_extension`,
  `WebsterWilliamson.constructibleComplex_foldr_unitShift`: the iterated extensions of the constant
  sheaf from the open cells of the crossings, also with twists and shifts, are equivariant
  constructible complexes.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [IsAlgClosure k F] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type}
  [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CharZero O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] (v : Oˣ) (s : Fin w.length → Bool)

/-- An iterated extension of a constant sheaf from the open cells of the crossings of a closed braid
is an equivariant constructible complex. -/
theorem constructibleComplex_foldr_extension :
    constructibleComplex (braidStack w k) F O ℓ ((List.finRange w.length).foldr
      (fun a ↦ (extension F O (braidStack.letter w k a).openPart (s a)).obj)
      ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v) ∅))) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ O
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have h := prop_foldr_extension (ℓ := ℓ) (P := constructibleComplex (braidStack w k) F O ℓ)
    (fun S u ↦ (isConstructible_quotients ℓ _ _).constructibleComplex) s (List.nodup_finRange _)
      v (S := ∅) (by simp)
  rwa [Finset.coe_empty, Set.image_empty] at h

/-- An iterated extension of the constant sheaf from the open cells of the crossings of a closed
braid, with twists and shifts, is an equivariant constructible complex. -/
theorem constructibleComplex_foldr_unitShift :
    constructibleComplex (braidStack w k) F O ℓ ((List.finRange w.length).foldr
      (fun a ↦ (unitShift _ F v ⋙ extension F O (braidStack.letter w k a).openPart (s a)).obj)
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ O
  obtain ⟨e⟩ := nonempty_foldr_unitShift_constantSheaf_iso (F := F) v ℓ (braidStack.letter w k) s
    (List.finRange w.length)
  exact (constructibleComplex _ F O ℓ).prop_of_iso e.symm
    ((constructibleComplex _ F O ℓ).le_shift _ _ (constructibleComplex_foldr_extension w F ℓ _ s))

end WebsterWilliamson
