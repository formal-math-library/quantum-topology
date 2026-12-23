import Canon.Lemmas.StatementNotions.WebsterWilliamson.PureSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PerverseMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Weights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StratumMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ZeroWeights

/-!
# Pure complexes on the lisse-étale site

The zero complex is pure, and so are the constant sheaves on the closures of strata. There are no
maps from a perverse complex to such a sheaf of larger weight.

## Main results

* `WebsterWilliamson.Weil.hasWeight_stratumSheaf`
* `WebsterWilliamson.Weil.eq_zero_of_hasWeightLE`
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

attribute [local instance] Abelian.hasFiniteBiproducts

namespace WebsterWilliamson.Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : RationalComplex (braidStack w k) F E} {v : ℤ}

/-- A zero complex is perverse, and pure of every weight. -/
theorem isPerverse_isPure_of_isZero (hK : IsZero K) (v : ℤ) : IsPerverse K ∧ IsPure v K := by
  obtain ⟨Ψ, _, _, _, -, h⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  have h₀ : IsZero (Ψ.objPreimage K) := (IsZero.iff_id_eq_zero _).2
    (Ψ.map_injective ((hK.of_iso (Ψ.objObjPreimageIso K)).eq_of_src _ _))
  exact ⟨IsPerverse.prop_of_iso (Ψ.objObjPreimageIso K)
    ((isPerverse_obj_iff h _).2 (isPerverse_of_isZero h₀)),
      (IsPure v).prop_of_iso (Ψ.objObjPreimageIso K)
        ((isPure_obj_iff h v _).2 (isDualPure_of_isZero h₀ v))⟩

/-- Let `r` be a square root of the number of elements of the finite field. The constant sheaf on
the closure of a stratum on which the Frobenius automorphism acts by `r ^ v` has the weight `v`, and
a shift adds to the weight. -/
theorem hasWeight_stratumSheaf {S : Finset (Fin w.length)} (r : SquareRoot E k) {a b c : ℤ}
    (hb : v + c ≤ b) (ha : a ≤ v + c) : HasWeightLE b ((stratumSheaf k F S (r.1 ^ v))⟦c⟧) ∧
      HasWeightGE a ((stratumSheaf k F S (r.1 ^ v))⟦c⟧) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hu := isWeilNumber_algebraMap_zpow (AlgebraicClosure (FractionRing (IntegerRing E))) r.2 v
  have hS := S.finite_toSet.image (braidStack.letter w k)
  refine ⟨hasLattice_stratumSheaf c fun j ↦
    (hasStalkWeights_constant hS hu c j).hasPointwiseWeights ?_, hasLattice_stratumSheaf c fun j ↦
      (hasPointwiseWeights_dualHomology_sum (v := v + c) (m := 1) (S := fun _ ↦ S)
        (u := fun _ ↦ r.1 ^ v) (d := fun _ ↦ c) ?_ ⟨(biproductUniqueIso _).symm⟩ j).mono ?_⟩
  · simpa
  · rw [add_sub_cancel_right]
    exact fun _ ↦ hu
  · exact Set.Iic_subset_Iic.2 (by lia)

theorem isPure_stratumSheaf {S : Finset (Fin w.length)} (r : SquareRoot E k) (v : ℤ) :
    IsPure v (stratumSheaf k F S (r.1 ^ v)) :=
  (IsPure v).prop_of_iso ((shiftFunctorZero _ ℤ).app _)
    (hasWeight_stratumSheaf r (add_zero v).le (add_zero v).ge)

/-- There are no maps from a perverse complex to a perverse shift of a constant sheaf on the closure
of a stratum, if the latter has a larger weight. -/
theorem eq_zero_of_hasWeightLE {S : Finset (Fin w.length)} (r : SquareRoot E k) {a c : ℤ}
    (hK : IsPerverse K) (hL : IsPerverse ((stratumSheaf k F S (r.1 ^ v))⟦c⟧)) (h : HasWeightLE a K)
    (hab : a < v + c) (f : K ⟶ (stratumSheaf k F S (r.1 ^ v))⟦c⟧) : f = 0 := by
  obtain ⟨Ψ, _, _, _, -, i⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  let e₁ := Ψ.objObjPreimageIso K
  let e₂ := (Ψ.commShiftIso c).app _ ≪≫
    (shiftFunctor _ c).mapIso (nonempty_stratumSheaf_iso (S := S) (u := r.1 ^ v) i.some).some
  have hu := (isPerverse_isConstantPure_stratumSheaf (F := F) (S := S)
    (isWeilNumber_algebraMap_zpow _ r.2 v)).2.hasConstantWeightGE
  have h₁ := (isPerverse_obj_iff i _).1 (IsPerverse.prop_of_iso e₁.symm hK)
  have h₂ := (isPerverse_obj_iff i _).1 (IsPerverse.prop_of_iso e₂.symm hL)
  have h₃ := (hasWeightLE_obj_iff i a _).1 ((HasWeightLE a).prop_of_iso e₁.symm h)
  exact eq_zero_of_full Ψ e₁ e₂ (h₁.eq_zero_of_hasStratumWeights h₂ h₃ (hu.shift c) hab) f

end WebsterWilliamson.Weil
