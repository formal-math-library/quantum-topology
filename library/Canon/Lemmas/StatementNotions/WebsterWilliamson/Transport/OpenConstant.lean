import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreSums
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointwiseWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RankOneStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Extension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex

/-!
# Constant sheaves on open substacks

## Main results

* `WebsterWilliamson.Weil.hasStalkWeights_scalarAut`: the weights of a constant sheaf of rank
  one.
* `WebsterWilliamson.Weil.latticeComplex_extension`: the extension by zero of a constant sheaf
  of rank one from an open substack is an equivariant complex.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  {u : (IntegerRing E)ˣ}

/-- The fibre of a constant sheaf of rank one is the `ℓ`-adic system of the ring of integers. -/
theorem nonempty_constantSystem_scalarAut_iso :
    Nonempty (constantSystem S F (scalarAut (adicQuotients ℓ (IntegerRing E)) u) ≅
      rankOneSystem S F u) := by
  have hℓ : Charts.adicSystem (IntegerRing E) ℓ = Weil.adicSystem ℓ := rfl
  obtain ⟨e⟩ := nonempty_fibre_scalarSheaf (S := S) (F := F) (ℓ := ℓ) ∅ u
  rw [hℓ] at e
  exact ⟨(toSystemConstantIso _).symm ≪≫ (toSystem S F _).mapIso e.symm ≪≫ toSystemConstantIso _⟩

variable [FiniteDimensional ℚ_[ℓ] E]

/-- The weights of a constant sheaf of rank one. -/
theorem hasStalkWeights_scalarAut {v : ℤ} (h : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u))
    {U : Set ℤ} (hv : v ∈ U) :
    HasStalkWeights (constantSystem S F (scalarAut (adicQuotients ℓ (IntegerRing E)) u)) U := by
  obtain ⟨e⟩ := nonempty_constantSystem_scalarAut_iso (S := S) (F := F) (u := u)
  refine HasStalkWeights.of_iso (fun P n f hn α hα ↦ ⟨v, hv, ?_⟩) e
  rw [← (withEigenvalue_rankOneSystem_iff u f).1 hα]
  exact isWeilNumber_pow h n

/-- The extension by zero of a constant sheaf of rank one from an open substack is an equivariant
complex. -/
theorem latticeComplex_extension [S.IsAlgebraic] (c : SemiInvariant S) :
    latticeComplex S F E (((restriction F c.openPart _).mapDerivedPlus ⋙
      extension F _ c.openPart false).obj ((Plus.singleFunctor _ 0).obj
        (constantSystem S F (scalarAut (adicQuotients ℓ _) u)))) := by
  let O := IntegerRing E
  let P := Charts.constructibleComplex S F O ℓ
  let K (Z : Set (SemiInvariant S)) : Plus (Charts.WeilSheaf S F O) :=
    (Plus.singleFunctor _ 0).obj (locallyConstantSheaf F _ (scalarAut (adicQuotients ℓ O) u) Z)
  have hK (Z) : P (K Z) := (isConstructible_quotients ℓ _ Z).constructibleComplex
  let A := Charts.extension F O c.openPart false
  let B := Charts.closedPart F O c.openPart false
  have h₁ : P (B.obj (K ∅)) := by
    obtain ⟨e⟩ := nonempty_closedPart_false_iso (F := F) (adicQuotients ℓ O) (scalarAut _ u) ∅ c 0
    exact P.prop_of_iso (B.mapIso ((shiftFunctorZero _ ℤ).app (K ∅)).symm ≪≫ e ≪≫
      (shiftFunctorZero _ ℤ).app _).symm (hK _)
  have h₂ : P (A.obj (K ∅)) := by
    obtain ⟨δ, hδ⟩ := (isLocalisation_extension (extensionByZeroAdjunction F O c.openPart)
      (restrictionAdjunction F O c.openPart)).1 (K ∅)
    exact P.ext_of_isTriangulatedClosed₁ _ hδ (hK ∅) h₁
  obtain ⟨e⟩ := nonempty_extension_toSystem_iso F O c.openPart false
  have : (latticeComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  exact ObjectProperty.prop_of_iso _ (e.app (K ∅) ≪≫ ((restriction F c.openPart O).mapDerivedPlus ⋙
    extension F O c.openPart false).mapIso (mapRankOneIso S F u))
      (latticeComplex_toSystem S F E ⟨_, h₂⟩)

end WebsterWilliamson.Weil
