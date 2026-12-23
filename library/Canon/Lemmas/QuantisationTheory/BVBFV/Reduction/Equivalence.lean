/-
The BV pushforward to a smaller space of residual fields as an equivalence.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.Factors
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.Pushforward

/-!
# The BV pushforward to a smaller space of residual fields is an equivalence

The fibre integral over a Lagrangian subspace takes the states with residual fields in `W` to those
with residual fields in a smaller space `W'`.  It commutes with the Laplacian of the residual fields
and with the boundary operator, and it is an isomorphism on the cohomology of the Laplacian and on
that of the operator of the master equation.

## Main result

* `QuantisationTheory.BVBFV.exists_quasiIso_isFibreIntegral`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open CategoryTheory BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

omit [DecidableEq ι] in
/-- The restriction of the residual fields to a smaller space, as a linear map. -/
def restrictFactor (A : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) :
    boundedFunctionals W ι →ₗ[StateRing] boundedFunctionals W' ι where
  toFun X := ⟨comap (substitutionMap A) X.1, comap_mem_boundedFunctionals X.2 A⟩
  map_add' X Y := Subtype.ext (comap_add _ X.1 Y.1)
  map_smul' a X := Subtype.ext (comap_smul _ a X.1)

/-- The pushforward of states: the exponential of a contraction is applied to the factor, then the
residual fields are restricted. -/
def statePushforward (A : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0) :
    gaussianFunctionals W ι →ₗ[StateRing] gaussianFunctionals W' ι :=
  (gaussianEquiv W' ι).toLinearMap ∘ₗ restrictFactor A ∘ₗ (wickEquiv c hc).toLinearMap ∘ₗ
    (gaussianEquiv W ι).symm.toLinearMap

/-- The pushforward of a product with the exponential of the action. -/
theorem statePushforward_apply (A : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)
    {c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0)
    {X : List (W.gaugeData.variables ι).Point → StateRing} (hX : X ∈ boundedFunctionals W ι) :
    (statePushforward A c hc ⟨mul (exp W.residualAction) X, mul_exp_mem_gaussianFunctionals hX⟩).1 =
      mul (exp W'.residualAction) (comap (substitutionMap A) (wickTransform c X)) := by
  have h : (gaussianEquiv W ι).symm ⟨mul (exp W.residualAction) X,
      mul_exp_mem_gaussianFunctionals hX⟩ = ⟨X, hX⟩ :=
    (gaussianEquiv W ι).symm_apply_apply ⟨X, hX⟩
  simp only [statePushforward, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

/-- **The BV pushforward to a smaller space of residual fields is an equivalence of the spaces of
states.**  For every gauge fixing `L` of the fibre there is a linear map `I` from the states with
residual fields in `W` to those with residual fields in `W'` such that

* `I F` is the fibre integral of `F` over `L` for every `F` whose part of order zero on the residual
  fields is the exponential of the action, so for the states of all theories.  This determines `I`:
  for any `F` and the vertex variable `x`, `exp S + x F` is such a functional.
* `I` is a quasi-isomorphism of the complexes with the differentials `ħ² Δ + t Ω`, for every `t`.
  For `t = 0` these are the Laplacians of the residual fields, for `t = 1` the operators of the
  master equation, so `I` keeps degrees and commutes with `Δ` and with `Ω`.

On both sides `Ω` is the boundary operator for the gauge fixing of `W`.  Gauge fixings exist
(`QuantisationTheory.BVBFV.exists_isFibreIntegral_exp`). -/
theorem exists_quasiIso_isFibreIntegral (hn : n ≠ 0) (hV : V.toInteraction.IsUnimodular)
    (hhidden : HiddenFacesVanish V.toInteraction W.gaugeData) (hM : IsResidualReduction W W' M)
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {Ψ₁ : List (W'.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
    (hL : IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (exp W.residualAction)
      Ψ₁ κ) :
    ∃ I : gaussianFunctionals W ι →ₗ[StateRing] gaussianFunctionals W' ι,
      (∀ F : gaussianFunctionals W ι, (∀ l, (∀ x ∈ l, CompositeIndex.block? x.1 = none) →
          PowerSeries.coeff 0 (F.1 l) = PowerSeries.coeff 0 (exp W.residualAction l)) →
        ∀ Ψ κ', IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L F.1 Ψ κ' ↔
          Ψ = (I F).1 ∧ κ' = κ) ∧
      ∀ t, ∃ φ : stateComplex hn hV hhidden W t ⟶ stateComplex hn hV hhidden W' t,
        QuasiIso φ ∧ ∀ (d : ℤ) (F : gaussianPart W ι d), (φ.f d F).1 = (I ⟨F.1, F.2.1⟩).1 := by
  obtain rfl : ‹DecidableEq ι› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨c, hc, hfib⟩ := exists_homotopyTensor_isFibreIntegral_iff hM hL
  have hI := fun {X} (hX : X ∈ boundedFunctionals W ι) =>
    statePushforward_apply (componentMatrix ι M) hc.homogeneous hX
  set I := statePushforward (componentMatrix ι M) c hc.homogeneous
  refine ⟨I, ?_, fun t => ?_⟩
  · rintro ⟨_, X, hX, rfl⟩ hF Ψ κ'
    rw [hI hX]
    exact hfib hX.1.1 hX.2 (fun res hres => coeff_zero_factor hF hres)
      (eventuallyAgree_wickTransform hX.2) Ψ κ'
  · have hd : ∀ (d : ℤ) F, HasDegree d F.1 → HasDegree d (I F).1 := by
      rintro d ⟨_, X, hX, rfl⟩ hF
      rw [hI hX]
      exact hasDegree_mul_exp_iff.2 (hasDegree_comap _
        (hasDegree_wickTransform hc.homogeneous hX (hasDegree_mul_exp_iff.1 hF)))
    have hD : ∀ F F', F'.1 = stateOperator V W t F.1 → (I F').1 = stateOperator V W t (I F).1 := by
      rintro ⟨_, X, hX, rfl⟩ ⟨_, X', hX', rfl⟩ hF
      have h := hF.trans (stateOperator_mul_exp_residualAction hn hX)
      rw [hI hX, hI hX', stateOperator_mul_exp_residualAction hn (comap_mem_boundedFunctionals
        (wickTransform_mem_boundedFunctionals hX) _)]
      have h' : X' = twistedOperator V W t (pairingMatrix n W.deg) X :=
        mul_exp_residualAction_injective W h
      rw [h', wickTransform_twistedOperator hn hV hhidden hM hc hX,
        comap_twistedOperator hn hM (wickTransform_mem_boundedFunctionals hX)]
    refine ⟨stateMap hn hV hhidden I hd hD, quasiIso_of_forall ?_ ?_, fun d F => stateMap_apply ..⟩
    · rintro d ⟨_, ⟨Y, hY, rfl⟩, hG⟩ hG₀
      have hY₀ : twistedOperator V W t (pairingMatrix n W'.deg) Y = 0 :=
        mul_exp_residualAction_injective W' <|
          (stateOperator_mul_exp_residualAction hn hY).symm.trans (hG₀.trans (mul_zero' _).symm)
      obtain ⟨X, hX, hXY, hX₀, hXd⟩ := exists_comap_componentMatrix_eq hn hM hc hY hY₀
        (hasDegree_mul_exp_iff.1 hG)
      obtain ⟨Z, hZ, hZX, hZd⟩ := exists_wickTransform_eq hc.homogeneous hX
      have hZ₀ : twistedOperator V W t (pairingMatrix n W.deg) Z = 0 :=
        eq_of_wickTransform_eq hc.homogeneous (twistedOperator_mem hn hV hhidden hZ _)
          (zero_mem _) <| by
            rw [wickTransform_twistedOperator hn hV hhidden hM hc hZ, hZX, wickTransform_zero]
            exact hX₀
      refine ⟨⟨mul (exp W.residualAction) Z, mul_exp_mem_gaussianFunctionals hZ,
        hasDegree_mul_exp_iff.2 (hZd _ hXd)⟩, ?_, Subtype.ext ?_⟩
      · refine (stateOperator_mul_exp_residualAction hn hZ).trans ?_
        exact (congrArg (mul _) hZ₀).trans (mul_zero' _)
      · rw [stateMap_apply, hI hZ, hZX, hXY]
    · rintro d ⟨_, ⟨X, hX, rfl⟩, hF⟩ ⟨_, ⟨Y, hY, rfl⟩, hH⟩ hF₀ hFH
      rw [stateMap_apply, hI hX, stateOperator_mul_exp_residualAction hn hY] at hFH
      have hX₀ : twistedOperator V W t (pairingMatrix n W.deg) X = 0 :=
        mul_exp_residualAction_injective W <|
          (stateOperator_mul_exp_residualAction hn hX).symm.trans (hF₀.trans (mul_zero' _).symm)
      have hE := wickTransform_twistedOperator hn hV hhidden hM hc (t := t) hX
      rw [hX₀, wickTransform_zero] at hE
      obtain ⟨Z, hZ, hZX, hZd⟩ := exists_twistedOperator_eq hn hV hhidden hM hc
        (wickTransform_mem_boundedFunctionals hX) hE.symm hY
        (mul_exp_residualAction_injective W' hFH)
        (hasDegree_wickTransform hc.homogeneous hX (hasDegree_mul_exp_iff.1 hF))
        (hasDegree_mul_exp_iff.1 hH)
      obtain ⟨U, hU, rfl, hUd⟩ := exists_wickTransform_eq hc.homogeneous hZ
      have hUX : twistedOperator V W t (pairingMatrix n W.deg) U = X :=
        eq_of_wickTransform_eq hc.homogeneous (twistedOperator_mem hn hV hhidden hU _) hX <| by
          rw [wickTransform_twistedOperator hn hV hhidden hM hc hU]
          exact hZX
      refine ⟨⟨mul (exp W.residualAction) U, mul_exp_mem_gaussianFunctionals hU,
        hasDegree_mul_exp_iff.2 (hUd _ hZd)⟩, ?_⟩
      exact (congrArg (mul _) hUX.symm).trans (stateOperator_mul_exp_residualAction hn hU).symm

end QuantisationTheory.BVBFV

end
