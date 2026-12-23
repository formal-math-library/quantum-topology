import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PureSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Cones

/-!
# Lower and upper bounds for the weights of a complex

## Main results

* `WebsterWilliamson.le_of_hasWeight`: a lower bound for the weights of a perverse complex that is
  not zero is at most an upper bound.
-/

open CategoryTheory Limits Pretriangulated StatementNotions.WebsterWilliamson ZeroObject

namespace WebsterWilliamson

open QuotientStack Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- A lower bound for the weights of a complex that is perverse up to a shift and not zero is at
most an upper bound. -/
theorem le_of_hasWeight {K : RationalComplex (braidStack w k) F E} (hK : ¬ IsZero K) {d : ℤ}
    (h : IsPerverse (K⟦d⟧)) {a b : ℤ} (ha : HasWeightGE a K) (hb : HasWeightLE b K) : a ≤ b := by
  by_contra! hab
  have hJ (P : GeometricPoint (braidStack w k) F) : ∃ (J : Finset (Fin w.length)) (m : ℕ),
      stratumDim k J = m ∧ ∀ a, P.point ∈ (braidStack.openCell w k a).1 F ↔ a ∉ J := by
    classical exact ⟨Finset.univ.filter fun a ↦ P.point ∉ (braidStack.openCell w k a).1 F, _,
      stratumDim_eq _, by simp⟩
  choose J m hm hJ using hJ
  have h₀ := isZero_zero (RationalComplex (braidStack w k) F E)
  obtain ⟨h₁, -⟩ := isPerverse_isPure_of_isZero ((shiftFunctor _ d).map_isZero h₀) 0
  have hX {X : RationalComplex (braidStack w k) F E} (hX : IsPerverse (X⟦d⟧))
      (hX' : HasWeightLE b X) := HasStalkBounds.of_isPerverse (v := a - 1) hm hJ hX hX' (by lia)
  have := isIso_of_distTriang (f := 0) hm hJ (contractible_distinguished₁ K)
    (contractible_distinguished K) zero_comp (hX h₁ (isPerverse_isPure_of_isZero h₀ b).2.1)
      (hX h hb) h h₁ (by simpa using ha) fun _ ↦
        { isZero φ _ _ := ((toLarge _ F E ⋙ largeDual E φ _).map_isZero h₀).unop
          isKilledBy φ _ _ := .of_isZero ((toLarge _ F E ⋙ largeDual E φ _).map_isZero h₀).unop }
  exact hK (h₀.of_iso (asIso (0 : (0 : RationalComplex (braidStack w k) F E) ⟶ K)).symm)

end WebsterWilliamson
