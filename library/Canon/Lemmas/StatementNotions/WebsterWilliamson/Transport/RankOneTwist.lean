import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenStratum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LatticeEquivalence

/-!
# Twists of constant Weil sheaves of rank one

## Main results

* `WebsterWilliamson.Weil.nonempty_twist_rankOneSheaf_iso`: the twists of the constant sheaves of
  rank one.
* `WebsterWilliamson.Weil.eq_of_nonempty_rankOneSheaf_iso`: constant sheaves of rank one on which
  the Frobenius automorphism acts by different units are not isomorphic.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {v u u' : (IntegerRing E)ˣ}

/-- The twists and shifts of a constant sheaf of rank one. -/
theorem nonempty_twist_rankOneSheaf_iso {S : QuotientStack k} [S.IsAlgebraic] {d : ℤ}
    {G : RationalComplex S F E ⥤ RationalComplex S F E}
    (hG : G = complexTwist S F v ⋙ shiftFunctor _ d) (h : v * u = u') :
    Nonempty (G.obj (rankOneSheaf S F u) ≅ (rankOneSheaf S F u')⟦d⟧) := by
  subst hG
  exact ⟨(shiftFunctor _ d).mapIso ((complexTwistIso S F v).app _ ≪≫
    (ofLattice S F E).mapIso (ObjectProperty.isoMk _ ((singlePlusIso _).app _ ≪≫
      (Plus.singleFunctor _ 0).mapIso (constantSystemTwistIso S F _ h))))⟩

/-- On a closed braid, the constant sheaves of rank one on which the Frobenius automorphism acts by
different units are not isomorphic, and neither are those in different degrees. -/
theorem eq_of_nonempty_rankOneSheaf_iso {n : ℕ} {w : List (Fin (n - 1) × Bool)} {d e : ℤ}
    (h : Nonempty ((rankOneSheaf (braidStack w k) F u)⟦d⟧ ≅ (rankOneSheaf _ F v)⟦e⟧)) :
    u = v ∧ d = e := by
  obtain ⟨i⟩ := h
  have c (d : ℤ) := (ofLattice (braidStack w k) F E).commShiftIso d
  have r := (isSummandUpTo_of_retract
    (.ofIso ((c d).app _ ≪≫ i ≪≫ (c e).symm.app _))).map (latticeComplex _ F E).ι
  have s (d : ℤ) := (latticeComplex (braidStack w k) F E).ι.commShiftIso d
  exact eq_of_isSummandUpTo (nonempty_stratumPart_iso ∅ false ((s d).app _))
    (nonempty_stratumPart_iso ∅ false ((s e).app _)) r

end WebsterWilliamson.Weil
