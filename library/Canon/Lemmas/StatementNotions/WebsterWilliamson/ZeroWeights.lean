import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantPurity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SupportStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StrataFunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteType
import Canon.StatementNotions.WebsterWilliamson.Charts.Weights

/-!
# The zero complex is perverse and pure

On the stack of a closed braid, the restrictions of the zero complex to the strata are zero, and so
are its stalks. So it is perverse and pure of every weight.

## Main results

* `WebsterWilliamson.isPerverse_of_isZero`, `WebsterWilliamson.isPure_of_isZero`
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F]

theorem isZero_stratumPart [Algebra.IsAlgebraic k F] {O : Type} [CommRing O]
    {J : Finset (Fin w.length)} {b : Bool} {K : Plus (WeilSheaf (braidStack w k) F O)}
    (hK : IsZero K) : IsZero (stratumPart J b K) := by
  obtain ⟨G, _, _, hG⟩ := exists_isTriangulated_stratumPart (k := k) (F := F) (O := O) J b
  rw [← hG]
  exact G.map_isZero hK

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

open ZeroObject in
theorem hasLattice_of_isZero {S : QuotientStack k}
    {P : ObjectProperty (Plus (WeilSheaf S F (IntegerRing E)))} (hP : ∀ L, IsZero L → P L)
    {K : RationalComplex S F E} (hK : IsZero K) : HasLattice P K :=
  hasLattice_iff.2 ⟨0, hP _ ((constructibleComplex S F (IntegerRing E) ℓ).ι.map_isZero
    (isZero_zero _)), ⟨hK.retract _⟩⟩

variable {K : RationalComplex (braidStack w k) F E} (hK : IsZero K)

include hK

theorem isPerverse_of_isZero : IsPerverse K :=
  hasLattice_of_isZero (fun _ h ↦ ⟨Weil.isConstructibleAlongStrata_of_strataSystem
    ((strataComplex w k F _).prop_of_isZero h), fun _ _ _ ↦
      ⟨Plus.TStructure.t.isLE_of_isZero (isZero_stratumPart h) _,
        Plus.TStructure.t.isGE_of_isZero (isZero_stratumPart h) _⟩⟩) hK

theorem isConstantPure_of_isZero (v : ℤ) : IsConstantPure v K :=
  hasLattice_of_isZero (fun _ h ↦ ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, 0, fun i ↦ i.elim0,
    ⟨h.iso ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i ↦ i.elim0))⟩⟩) hK

theorem hasWeightLE_of_isZero (v : ℤ) : HasWeightLE v K :=
  hasLattice_of_isZero (fun _ h j ↦ hasPointwiseWeights_of_isZero ((Plus.homologyFunctor _ j).map_isZero
    ((toSystem _ F _).mapDerivedPlus.map_isZero h)) _) hK

theorem isDualPure_of_isZero (v : ℤ) : IsDualPure v K :=
  ⟨hasWeightLE_of_isZero hK v, hasLattice_of_isZero (fun _ h j ↦ hasPointwiseWeights_of_isZero
    ((Weil.dualHomology _ F _ ℓ j).map_isZero ((toSystem _ F _).mapDerivedPlus.map_isZero h).op) _) hK⟩

end WebsterWilliamson
