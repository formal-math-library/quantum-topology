/-
Operators on the states of closed manifolds.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.CoefficientSeries

/-!
# Operators on the states of closed manifolds

On a closed manifold the operators that generate changes of data are zero on states, so their flow
is the identity.

## Main results

* `QuantisationTheory.BVBFV.seriesOperator_eq_zero_of_isEmpty`: simple operators are zero.
* `QuantisationTheory.BVBFV.isOrderSum_flowTerm_of_isEmpty`: their flow is the identity.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} [T2Space N] [CompactSpace N] {ρ : Type} {aPart : Set N}
  {deg : ρ → ℕ} [IsEmpty N] (oN : Manifold.Orientation (𝓡 n) N)
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- Integrals over the empty boundary are zero. -/
theorem integral_eq_zero_of_isEmpty {q : ℕ} (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.integral (𝓡 n) oN σ = 0 := by
  unfold Manifold.integral
  split_ifs
  exacts [finsum_of_isEmpty _, rfl]

/-- Simple operators are zero on states. -/
theorem seriesOperator_eq_zero_of_isEmpty
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (L : OperatorCoefficients n N ι) (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    seriesOperator oN L F l e = 0 := by
  have h0 : ∀ (inA : Bool) (J : List ι) {k : ℕ}
      (L : (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) S q rest,
      substitutedValue (aPart := aPart) (deg := deg) oN inA J L S q F rest = 0 := by
    intro inA J k L S q rest
    unfold substitutedValue
    dsimp only
    split_ifs with h₁ h₂
    · exact (congrArg (fun α => F (⟨Sum.inr (inA, ⟨J, h₁⟩, q), α⟩ :: rest))
        (Subtype.ext (funext isEmptyElim))).trans (AddMonoidHom.mk' (fun v : sideForms n N _ q =>
          F (⟨Sum.inr (inA, ⟨J, h₁⟩, q), v⟩ :: rest)) fun v v' =>
            hF.1 [] rest (Sum.inr (inA, ⟨J, h₁⟩, q)) v v').map_zero
    · rfl
    · exact (congrArg (fun r : ℝ => (r : ℂ) • F rest) (integral_eq_zero_of_isEmpty oN _)).trans
        (by rw [Complex.ofReal_zero, zero_smul])
  unfold seriesOperator
  simp [h0]

/-- **The flow of simple operators is the identity.** -/
theorem isOrderSum_flowTerm_of_isEmpty
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (L : ℕ → OperatorCoefficients n N ι) :
    IsOrderSum (flowTerm (fun i F => functionalOfValues (seriesOperator oN (L i) F)) F) F := by
  have h0 : ∀ i, ∀ F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ),
      functionalOfValues (seriesOperator oN (L i) F) = 0 := fun i F hF => by
    rw [show seriesOperator oN (L i) F = fun _ _ => 0 from funext fun l => funext fun e =>
      seriesOperator_eq_zero_of_isEmpty oN hF (L i) l e]
    funext l
    ext e
    simp [functionalOfValues]
  have h : ∀ k, flowTerm (fun i F => functionalOfValues (seriesOperator oN (L i) F)) F k =
      if k = 0 then F else 0 := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => exact flowTerm_zero
      | k + 1 =>
        rw [flowTerm, if_neg k.succ_ne_zero, Finset.sum_eq_zero, smul_zero]
        refine fun i _ => h0 i _ ?_
        rw [ih _ (by omega)]
        split_ifs
        exacts [hF, Submodule.zero_mem _]
  intro l e
  have h' : ∀ k ≠ 0, ((flowTerm (fun i F =>
      functionalOfValues (seriesOperator oN (L i) F)) F k) l).coeff e = 0 := fun k hk => by
    rw [h, if_neg hk]
    rfl
  refine ⟨(Set.finite_singleton 0).subset fun k hk => by_contra fun h => hk (h' k h), ?_⟩
  rw [finsum_eq_single _ 0 h', h, if_pos rfl]

end QuantisationTheory.BVBFV
