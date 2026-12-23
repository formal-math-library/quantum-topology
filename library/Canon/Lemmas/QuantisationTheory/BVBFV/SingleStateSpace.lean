/-
The normalised state in the space of states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.StateSymmetry
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteTensor

/-!
# Normalised states as states

A normalised state is a formal functional symmetric in the letters with orders bounded below on
given words, so it is a state as soon as each of its orders and of those of its derivation is a
sum of configuration integrals.  It is then closed.

## Main results

* `QuantisationTheory.BVBFV.mem_stateSpace_of_isLogSum`
* `QuantisationTheory.BVBFV.isClosedState_normalisedState`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {W : ResidualSpace P}

/-- The state is symmetric in the letters. -/
theorem isLetterSymmetric_state (V : Interaction n P.M ι) (W : ResidualSpace P) :
    IsLetterSymmetric (W.state V) := by
  refine isLetterSymmetric_mul (exp_mem (residualAction_mem W))
    (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V))
    (fun pre post inA u v a b q α => ?_)
    (isWordSymmetric_feynmanState V W.gaugeData W.deg_le _ _)
  rw [isResidualOnly_exp_residualAction W _ ⟨_, List.mem_append_right _ List.mem_cons_self,
      by simp [CompositeIndex.block?]⟩,
    isResidualOnly_exp_residualAction W _ ⟨_, List.mem_append_right _ List.mem_cons_self,
      by simp [CompositeIndex.block?]⟩, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- The derivation of the fields keeps a lower bound on given words. -/
theorem coeff_fieldDerivationAux_eq_zero {ρ : Type} {deg : ρ → ℕ} {a : ℤ}
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ} :
    ∀ (pre l : List (compositeSpace n P.N ι ρ P.aPart deg).Point),
      (∀ m, (m.map fun x => CompositeIndex.block? x.1) =
          ((pre ++ l).map fun x => CompositeIndex.block? x.1) → (F m).coeff a = 0) →
        (fieldDerivationAux F pre l).coeff a = 0
  | pre, [], _ => by simp [fieldDerivationAux]
  | pre, x :: l, h => by
    rw [fieldDerivationAux, HahnSeries.coeff_add,
      coeff_fieldDerivationAux_eq_zero (pre ++ [x]) l
        fun m hm => h m (by rw [hm, List.append_assoc]; rfl),
      add_zero, koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul]
    obtain ⟨r | ⟨b, I, q⟩, α⟩ := x
    · simp [fieldDifferential]
    · simp only [fieldDifferential, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      rw [h _ (by simp [CompositeIndex.block?]), smul_zero]

/-- **A normalised state is a state once its orders are sums of configuration integrals.** -/
theorem mem_stateSpace_of_isLogSum (hV : ∀ t, 3 ≤ V.arity t)
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState V W ψ)
    (hreg : ∀ (f : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ),
      IsValueAtOne (W.state V) f →
      ∀ (r : List ((Bool × ι × W.Res) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
        IsLogSum P.boundaryOrientation c (orderCoefficient f r c e) ∧
        IsLogSum P.boundaryOrientation c (orderCoefficient (fieldDerivation f) r c e)) :
    ψ ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation := by
  obtain ⟨κ, f, -, hf, rfl⟩ := hψ
  refine Submodule.smul_mem _ κ
    ⟨valueAtOne_mem (G := W.gaugeData) (state_mem_formalFunctionals V W) hf,
      fun pre post inA u v a b q α => ?_, (isRegularState_iff P.isClopen_aPart).2 fun r k c => ?_⟩
  · ext e
    rw [koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul, (hf _ e).2, (hf _ e).2,
      smul_finsum' _ (hf _ e).1]
    refine finsum_congr fun K => ?_
    rw [isLetterSymmetric_state V W pre post inA u v a b q α, koszulSign, ← zsmul_eq_mul,
      map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  · obtain ⟨B, -, -, hlow⟩ := exists_lower_of_hasWeightBound (G := W.gaugeData)
      (hasWeightBound_state V hV W) hf
      (Set.finite_singleton (List.replicate r.length none ++
        List.ofFn fun a => some ((c a).1, (c a).2.1)))
    have hshape : ∀ (q : Fin k → ℕ) β, wordShape (G := W.gaugeData)
        (variableList r (fun a => (c a).inDegree (q a)) β) =
          List.replicate r.length none ++ List.ofFn fun a => some ((c a).1, (c a).2.1) := by
      intro q β
      simp [wordShape, variableList, Function.comp_def, residualVariable, CompositeIndex.block?,
        List.map_const']
    refine ⟨-B, fun e => ⟨fun he q β => ⟨hlow _ (hshape q β) e he, ?_⟩, hreg f hf r k c e⟩⟩
    exact coeff_fieldDerivationAux_eq_zero [] _ fun m hm =>
      hlow m (show wordShape (G := W.gaugeData) m = _ from hm.trans (hshape q β)) e he

/-- **The normalised states of BF-like models are closed states** once they are states. -/
theorem isClosedState_normalisedState {Vs : ∀ Q : PolarisedManifold n, Interaction n Q.M ι}
    {S : ∀ Q : PolarisedManifold n, Set (ResidualSpace Q)} {Z : Set (LaurentSeries ℂ)}
    (h : IsBFOrSplitChernSimons Vs S Z) (hhidden : HiddenFacesVanish (Vs P) W.gaugeData)
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState (Vs P) W ψ)
    (hmem : ψ ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation) :
    IsClosedState (Vs P) W ψ :=
  ⟨hmem, isFormalImage_master_normalisedState h W hhidden hψ⟩

end QuantisationTheory.BVBFV
