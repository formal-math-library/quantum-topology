import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantPurity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftedConstants
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SumWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumDimension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteType

/-!
# Perverse sheaves and weights on the strata of a closed braid

Let `K` be a complex on the stack of a closed braid. If its restrictions to the strata are constant,
in the right degrees and of the right weights, then with rational coefficients `K` is perverse and
pure.

## Main results

* `WebsterWilliamson.isPerverse_shift_of_strata`
* `WebsterWilliamson.Charts.IsConstantPure.isDualPure`
* `WebsterWilliamson.isPerverse_isConstantPure_stratumSheaf`: the constant sheaves of rank one on
  the closures of the strata.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section

variable {K : Plus (WeilSheaf (braidStack w k) F (IntegerRing E))}

/-- A complex is shifted perverse, if its cohomology on the strata is locally constant and lies in
the right degrees. -/
theorem isPerverse_shift_of_strata
    (hK : constructibleComplex (braidStack w k) F (IntegerRing E) ℓ K)
    (h₀ : strataComplex w k F (IntegerRing E) K)
    (h : ∀ J : Finset (Fin w.length), (stratumPart J false K).IsLE (J.card - w.length) ∧
      (stratumPart J true K).IsGE (J.card - w.length)) :
    IsPerverse (((ofLattice _ _ _).obj ⟨K, hK⟩ :
      RationalComplex _ F E)⟦(w.length * (n + 1) + n : ℤ)⟧) := by
  refine hasLattice_ofLattice_shift ⟨Weil.isConstructibleAlongStrata_of_strataSystem
    (ObjectProperty.le_shift _ _ _ h₀), fun J d hd ↦ ?_⟩
  rw [neg_eq_of_stratumDim_eq hd]
  exact ⟨isLE_stratumPart_shift (by ring) (h J).1, isGE_stratumPart_shift (by ring) (h J).2⟩

omit [NeZero (ℓ : k)] in
/-- A sum of shifted constant sheaves of rank one on the closures of the strata is locally constant
on the strata. -/
theorem strataComplex_of_sum {m : ℕ} {S : Fin m → Finset (Fin w.length)}
    {u : Fin m → (IntegerRing E)ˣ} {d : Fin m → ℤ}
    (e : Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ _) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦d i⟧)) :
    strataComplex w k F (IntegerRing E) K := by
  have (m : ℕᵒᵖ) : Finite ((adicQuotients ℓ (IntegerRing E)).obj m) :=
    finite_quotient_span_pow ℓ (IntegerRing E) m.unop
  obtain ⟨e⟩ := e
  exact ObjectProperty.prop_of_iso _ e.symm (ObjectProperty.prop_of_isLimit _ (biproduct.isLimit _)
    fun _ ↦ ObjectProperty.le_shift _ _ _ (strataComplex_constant _ _))

end

variable {v : ℤ} {K : RationalComplex (braidStack w k) F E}

/-- A sum of shifted constant sheaves of rank one on the closures of the strata is pure, if the
Frobenius automorphisms have the right weights. -/
theorem Charts.IsConstantPure.isDualPure (hK : IsConstantPure v K) : IsDualPure v K := by
  obtain ⟨X, ⟨m, S, u, c, hu, e⟩, r⟩ := hasLattice_iff.1 hK
  exact ⟨hasLattice_iff.2 ⟨X, fun j ↦ (hasStalkWeights_sum j
    (fun i ↦ (S i).finite_toSet.image _) hu e).hasPointwiseWeights Set.self_mem_Iic, r⟩,
      hasLattice_iff.2 ⟨X, hasPointwiseWeights_dualHomology_sum hu e, r⟩⟩

/-- Such a sum is also constant on the strata. -/
theorem Charts.IsConstantPure.hasConstantWeightGE (hK : IsConstantPure v K) :
    HasConstantWeightGE v K := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  obtain ⟨X, ⟨m, S, u, c, hu, e⟩, r⟩ := hasLattice_iff.1 hK
  refine hasLattice_iff.2 ⟨X, fun J j ↦ ?_, r⟩
  obtain ⟨V, φ, h, h'⟩ := hasStratumWeights_of_sum J hu e true j
  refine ⟨V, φ, h, fun α hα ↦ ?_⟩
  obtain ⟨_, rfl, hα⟩ := h' α hα
  exact ⟨_, Set.self_mem_Ici, hα⟩

/-- The constant sheaf of rank one on the closure of a stratum is shifted perverse, and it is pure
of the weight of its Frobenius automorphism. -/
theorem isPerverse_isConstantPure_stratumSheaf {S : Finset (Fin w.length)} {u : (IntegerRing E)ˣ}
    (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) :
    IsPerverse ((stratumSheaf k F S u)⟦(w.length * (n + 2) + n - S.card : ℤ)⟧) ∧
      IsConstantPure v (stratumSheaf k F S u) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  have (m : ℕᵒᵖ) : Finite ((adicQuotients ℓ (IntegerRing E)).obj m) :=
    finite_quotient_span_pow ℓ (IntegerRing E) m.unop
  refine ⟨hasLattice_stratumSheaf _ ⟨Weil.isConstructibleAlongStrata_of_strataSystem
    ((strataComplex w k F (IntegerRing E)).le_shift _ _ (strataComplex_constant _ _)),
      fun J d hd ↦ ?_⟩, ?_⟩
  · rw [neg_eq_of_stratumDim_eq hd]
    have hJ (h : S ⊆ J) := Finset.card_sdiff_add_card_eq_card h
    exact ⟨isLE_stratumPart_constant J S u _ fun hS ↦ by lia,
      isGE_stratumPart_constant J S u _ fun hS ↦ by lia⟩
  · rw [stratumSheaf]
    exact hasLattice_ofLattice ⟨1, fun _ ↦ S, fun _ ↦ u, S.card,
      fun _ ↦ by rwa [sub_self, sub_zero], ⟨(shiftFunctorZero' _ _ (sub_self _)).symm.app _ ≪≫
        (biproductUniqueIso fun _ : Fin 1 ↦ _⟦(S.card - S.card : ℤ)⟧).symm⟩⟩

end WebsterWilliamson
