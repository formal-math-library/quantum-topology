import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.HypercohomologyValues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemPushforward
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RightDerived

/-!
# Hypercohomology, on charts and on the lisse-étale site

The hypercohomology of complexes of sheaves on the charts is that of the corresponding complexes on
the lisse-étale site.

## Main results

* `WebsterWilliamson.nonempty_derivedPushforward_iso`: the derived direct images to a point.
* `WebsterWilliamson.nonempty_hypercohomology_iso`: the hypercohomology.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]

section

variable (R : Type) [CommRing R]

theorem preservesFiniteLimits_pushforward_systems [Algebra.IsAlgebraic k F] :
    PreservesFiniteLimits (Weil.pushforward S F R) := by
  have := preservesFiniteLimits_pushforward S F R
  exact preservesFiniteLimits_of_natIso (F := (toSystem S F R).inv ⋙ pushforward S F R)
    (Functor.isoWhiskerLeft _ (asIso (pushforwardHom S F R)) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (toSystem S F R).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)

theorem nonempty_derivedPushforward_iso [IsAlgClosure k F] (j : ℤ) :
    Nonempty (derivedPushforward S F R j ≅
      (toSystem S F R).mapDerivedPlus ⋙ Weil.derivedPushforward S F R j) := by
  let _ := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  have := preservesFiniteLimits_pushforward_systems S F R
  obtain ⟨e⟩ := nonempty_rightDerivedFunctorPlus_iso (toSystem S F R)
    (asIso (pushforwardHom S F R)).symm
  exact ⟨Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _⟩

end

variable {S F} [S.IsAlgebraic] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The hypercohomology on the charts is that on the lisse-étale site. -/
theorem nonempty_hypercohomology_iso {Ψ : RationalComplex S F E ⥤ Weil.RationalComplex S F E}
    [Ψ.Additive] [Ψ.Linear (AlgebraicClosure ℚ_[ℓ])]
    (i : Nonempty (ofLattice S F E ⋙ Ψ ≅ toSystemComplex S F E ⋙ Weil.ofLattice S F E)) (j : ℤ) :
    Nonempty (hypercohomology S F E j ≅ Ψ ⋙ Weil.hypercohomology S F E j) := by
  let P := constructibleComplex S F (IntegerRing E) ℓ
  let G := extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℤ)
  obtain ⟨i⟩ := i
  obtain ⟨e⟩ := nonempty_derivedPushforward_iso S F (IntegerRing E) j
  have e' : ofLattice S F E ⋙ Ψ ⋙ Weil.hypercohomology S F E j ≅ toSystemComplex S F E ⋙
      (Weil.latticeComplex S F E).ι ⋙ Weil.derivedPushforward S F (IntegerRing E) j ⋙ G :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Weil.hypercohomologyLatticeIso S F E j)
  exact ⟨ScalarExtension.karoubiNatIso (hypercohomologyLatticeIso S F E j ≪≫
    Functor.isoWhiskerLeft P.ι (Functor.isoWhiskerRight e G) ≪≫ e'.symm)⟩

end WebsterWilliamson
