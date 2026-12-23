/-
The weight of two graphs side by side.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.VacuumFubini
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.PatternSum

/-!
# The weight of two graphs side by side

The integrals over configurations of two graphs side by side multiply, and so do their weights, up
to the Koszul sign of the division of the variables.

## Main results

* `Supplements.graphWeight_splitGraph`
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union QuantisationTheory.BVBFV.ClusterLimit

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length}
  {Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length}

/-- **The weights of two graphs side by side multiply**, with the Koszul sign of the division of the
variables. -/
theorem graphWeight_splitGraph (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hm : n ≠ 0 ∨ IsEmpty (Fin (boundaryCount G S)))
    (h₁ : IsGraph V G _ R Q₁) (h₂ : IsGraph V G _ S Q₂)
    (hi₁ : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V G _ R Q₁))
    (hi₂ : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V G _ S Q₂)) :
    graphWeight V G P.orientation P.boundaryOrientation τ l (splitGraph L e Q₁ Q₂) =
      ((splittingSign L : ℤ) : LaurentPolynomial ℂ) *
        (graphWeight V G P.orientation P.boundaryOrientation _ S Q₂ *
          graphWeight V G P.orientation P.boundaryOrientation _ R Q₁) := by
  set σ : Fin o ⊕ Fin a ≃ Fin K := (Equiv.sumComm _ _).trans e
  set ρ : Fin (boundaryCount G R) ⊕ Fin (boundaryCount G S) ≃ Fin (boundaryCount G l) :=
    (Equiv.sumComm _ _).trans L.vertexEquiv
  set c : ℂ := (((splittingSign L * L.unitsSign e : ℤˣ) : ℤ) : ℂ)
  obtain ⟨-, hI⟩ := configurationIntegral_twoGroups σ ρ
    (F := graphIntegrand V G τ l (splitGraph L e Q₁ Q₂)) hm isTopForm_graphIntegrand c hi₁ hi₂
    fun x₁ x₂ y₁ y₂ _ _ _ w₁ w₂ => by
      rw [Supplements.graphIntegrand_splitGraph L e hdeg h₁ h₂
        (splitFamily σ x₁ x₂) (splitFamily ρ y₁ y₂) (w₁ := w₁) (w₂ := w₂)
        (fun i => Prod.ext (funext fun v => ?_) (funext fun v => ?_))
        (fun i => Prod.ext (funext fun v => ?_) (funext fun v => ?_)),
        show splitFamily σ x₁ x₂ ∘ e ∘ Sum.inr = x₁ from funext fun i => splitFamily_inl σ _ _ i,
        show splitFamily σ x₁ x₂ ∘ e ∘ Sum.inl = x₂ from funext fun i => splitFamily_inr σ _ _ i,
        show splitFamily ρ y₁ y₂ ∘ L.outer.vertex = y₁ from
          funext fun i => splitFamily_inl ρ _ _ i,
        show splitFamily ρ y₁ y₂ ∘ L.inner.vertex = y₂ from
          funext fun i => splitFamily_inr ρ _ _ i]
      all_goals
        simp only [comp_apply, pairedFrame, splitVector_apply, VariableEmbedding.restrict,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_pi',
          ContinuousLinearMap.coe_comp, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
        refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast (dimension_split L e) i) <;>
          simp only [Fin.append_left, Fin.append_right]
        all_goals first
          | exact splitFamily_inl σ _ _ v
          | exact splitFamily_inr σ _ _ v
          | exact splitFamily_inl ρ _ _ v
          | exact splitFamily_inr ρ _ _ v
  have hc : (splitSign n σ ρ : ℂ) * c = ((splittingSign L : ℤ) : ℂ) := by
    rw [show (splitSign n σ ρ : ℂ) = ((L.unitsSign e : ℤ) : ℂ) by
      rw [splitSign_eq_unitsSign, signValue]
      exact Complex.ofReal_intCast _]
    simp only [c, ← Int.cast_mul, ← Units.val_mul, mul_left_comm _ (splittingSign L),
      Int.units_mul_self, mul_one]
  rw [hc] at hI
  obtain ⟨hcst, hexp⟩ := graphConstant_splitGraph L e (Q₂ := Q₂) h₁
  have hs : ((splittingSign L : ℤ) : LaurentPolynomial ℂ) =
      hbarMonomial ((splittingSign L : ℤ) : ℂ) 0 := by
    simp [hbarMonomial]
  show hbarMonomial (graphConstant (splitGraph L e Q₁ Q₂) * _)
      (graphExponent (splitGraph L e Q₁ Q₂)) = _ *
    (hbarMonomial (graphConstant Q₂ * _) (graphExponent Q₂) *
      hbarMonomial (graphConstant Q₁ * _) (graphExponent Q₁))
  rw [hs, hbarMonomial_mul, hbarMonomial_mul, hcst, hexp, hI]
  exact congrArg₂ hbarMonomial (by ring) (by ring)

end Supplements
