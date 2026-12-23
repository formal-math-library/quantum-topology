import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ConstantSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.PureTerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Purity

/-!
# Extensions of scalars of the pieces of a closed braid

The pieces of the filtration of the complex of a closed braid are finite sums of shifted constant
sheaves on closed strata. So their extensions of scalars are equivariant constructible complexes.

## Main results

* `WebsterWilliamson.constructibleComplex_extension_wordComplex`
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

theorem Charts.IsPureSum.prop {P : ObjectProperty (WeilComplex (braidStack w k) F ℓ)}
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {v : ℤ} {E : WeilComplex (braidStack w k) F ℓ}
    (hE : IsPureSum v E) (h : ∀ (S : Finset (Fin w.length)) (b : ℤ),
      P ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ (braidStack.letter w k '' S) b))) :
    P E := by
  obtain ⟨r, S, b, -, ⟨e⟩⟩ := hE
  refine P.prop_of_iso e.symm (P.prop_of_isLimit (biproduct.isLimit _) fun i ↦ ?_)
  exact P.le_shift _ _ (h _ _)

variable {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] (u : Oˣ)

/-- The extensions of scalars of the pieces of the complex of a closed braid lie in the triangulated
category that the constant sheaves on closed strata generate. -/
theorem prop_extension_wordComplex [IsAlgClosed F]
    {P : ObjectProperty (Plus (WeilSheaf (braidStack w k) F O))} [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (hP : ∀ θ (S : Finset (Fin w.length)), P ((Plus.singleFunctor _
      0).obj (locallyConstantSheaf F (adicQuotients ℓ O) θ (braidStack.letter w k '' S)))) (p : ℤ) :
    P ((twistedExtension _ F ℤ_[ℓ] u).mapDerivedPlus.obj
      (((wordComplex w F ℓ).X p)⟦(w.length : ℤ)⟧)) :=
  (ObjectProperty.prop_inverseImage_iff _ _ _).1
    ((ObjectProperty.prop_shift_iff_of_isStableUnderShift _ _ (-p)).1
      ((isPureSum_wordComplex (hasPurity w k F ℓ) p).prop fun S b ↦ by
        obtain ⟨e⟩ := nonempty_twistedExtension_constantSheaf_iso F ℓ u
          (braidStack.letter w k '' S) b
        exact P.prop_of_iso ((singlePlusIso _).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso e).symm
          (hP _ S)))

/-- The extensions of scalars of the pieces are equivariant constructible complexes. -/
theorem constructibleComplex_extension_wordComplex [IsAlgClosed F] (p : ℤ) :
    constructibleComplex (braidStack w k) F O ℓ ((twistedExtension _ F ℤ_[ℓ] u).mapDerivedPlus.obj
      (((wordComplex w F ℓ).X p)⟦(w.length : ℤ)⟧)) :=
  prop_extension_wordComplex u
    (fun _ _ ↦ IsConstructible.constructibleComplex (isConstructible_quotients ℓ _ _)) p

end WebsterWilliamson
