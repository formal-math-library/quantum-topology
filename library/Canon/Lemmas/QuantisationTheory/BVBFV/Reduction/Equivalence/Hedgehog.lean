/-
Hedgehog fibrations of residual fields give equivalent theories.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogSection
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# Hedgehog fibrations of residual fields give equivalent theories

If one choice of the residual fields fibres over another one as a hedgehog, the BV pushforward along
the fibres is an equivalence of the two quantum theories.

## Main result

* `QuantisationTheory.BVBFV.exists_quasiIso_of_isHedgehog`
-/

open scoped Manifold ContDiff Classical Matrix
open CategoryTheory BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [Nonempty ι]
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- **If the residual fields of `W` fibre over those of `W'` as a hedgehog, the two theories are
equivalent by the BV pushforward.**  Let `π` be the fibration and `M` its section orthogonal to the
fibres, along which closed `A`-fields keep their classes, and let `L` be a gauge fixing: a
Lagrangian subspace of the fibre, made of one subspace of the `A`-fields and one of the `B`-fields,
over which the free state integrates to the free state.  Then the fibre integral over `L` is a
linear map `I` of the spaces of states and a quasi-isomorphism for `ħ² Δ + t Ω` for every `t`. -/
theorem exists_quasiIso_of_isHedgehog (hn : n ≠ 0) (hV : V.toInteraction.IsUnimodular)
    (hhidden : HiddenFacesVanish V.toInteraction W.gaugeData)
    {π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g}
    (hπ : IsHedgehog (residualForm W ι) (residualForm W' ι) π)
    (hs : ∀ g x, ∃ v, v.1 = x.1 ᵥ* reductionMatrix W W' ι M ∧ π g v = x ∧
      ∀ h u, π h u = 0 → residualForm W ι g h v u = 0)
    (hC : ∀ (q : ℕ) (i : ι) (v : residualPart W ι (1 - q)) (α α' : P.closedA q),
      α.1 = formA W q (fun r => v.1 (true, i, r)) →
        α'.1 = formA W' q (fun t => (π _ v).1 (true, i, t)) → P.classA q α = P.classA q α')
    {K : Bool → Submodule ℝ (W.Res → ℝ)} {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    (hK : ∀ v, v ∈ L ↔ ∀ b i, (fun r => v (b, i, r)) ∈ K b) {κ : LaurentSeries ℂ}
    (hL : IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
      (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ) :
    ∃ I : gaussianFunctionals W ι →ₗ[StateRing] gaussianFunctionals W' ι,
      (∀ F : gaussianFunctionals W ι, (∀ l, (∀ x ∈ l, CompositeIndex.block? x.1 = none) →
          PowerSeries.coeff 0 (F.1 l) = PowerSeries.coeff 0 (exp W.residualAction l)) →
        ∀ Ψ κ', IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L F.1 Ψ κ' ↔
          Ψ = (I F).1 ∧ κ' = κ) ∧
      ∀ t, ∃ φ : stateComplex hn hV hhidden W t ⟶ stateComplex hn hV hhidden W' t,
        QuasiIso φ ∧ ∀ (d : ℤ) (F : gaussianPart W ι d), (φ.f d F).1 = (I ⟨F.1, F.2.1⟩).1 := by
  obtain ⟨M₁, hM₁, hsub, -⟩ := exists_isResidualReduction_of_isHedgehog hπ hs hC hK hL
  have hM : IsSymplecticEmbedding n W.deg W'.deg (componentMatrix ι M) :=
    let ⟨hdeg, _, hs⟩ := exists_fibration_eq_of_section hπ hs
    isSymplecticEmbedding_of_fibration hdeg hs
  have hM' : IsSymplecticEmbedding n W.deg W'.deg (componentMatrix ι M₁) :=
    isSymplecticEmbedding_componentMatrix hM₁
  have key : ∀ F ∈ gaussianFunctionals W ι, (∀ l, (∀ x ∈ l, CompositeIndex.block? x.1 = none) →
      PowerSeries.coeff 0 (F l) = PowerSeries.coeff 0 (exp W.residualAction l)) → ∀ Ψ κ',
      IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L F Ψ κ' ↔
        IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M₁) L F Ψ κ' := by
    rintro _ ⟨X, hX, rfl⟩ hF Ψ κ'
    have hX₁ := fun (l : List (W.gaugeData.variables ι).Point) => coeff_zero_factor hF (l := l)
    exact ⟨isFibreIntegral_of_sub_mem hM hM'.1 hsub hX.1.1 hX.2 hX₁,
      isFibreIntegral_of_sub_mem hM' hM.1
        (fun x => (neg_sub (componentMatrix ι M₁ x) (componentMatrix ι M x)) ▸ neg_mem (hsub x))
        hX.1.1 hX.2 hX₁⟩
  obtain ⟨I, hI, hφ⟩ := exists_quasiIso_isFibreIntegral hn hV hhidden hM₁
    (isFibreIntegral_exp_of_sub_mem hM hM'.1 hsub hL)
  exact ⟨I, fun F hF Ψ κ' => (key F.1 F.2 hF Ψ κ').trans (hI F hF Ψ κ'), hφ⟩

end QuantisationTheory.BVBFV
