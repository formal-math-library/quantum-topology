/-
Functionals of Gaussian type and the operator of the master equation.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.Space

/-!
# Functionals of Gaussian type

On a space of residual fields the states are products of the exponential of the residual action with
functionals that carry boundedly many residual fields at each order.  The Laplacian `ħ² Δ` of the
residual fields and the boundary operator `Ω` keep these products.

## Main definitions

* `QuantisationTheory.BVBFV.gaussianFunctionals W ι`: these products.
* `QuantisationTheory.BVBFV.gaussianEquiv W ι`: a product is given by its factor.

## Main results

* `QuantisationTheory.BVBFV.residualLaplacian_mul_exp_residualAction`,
  `QuantisationTheory.BVBFV.boundaryOperator_mul_exp_residualAction`: the operators on a product.
* `QuantisationTheory.BVBFV.residualLaplacian_mem_gaussianFunctionals`,
  `QuantisationTheory.BVBFV.boundaryOperator_mem_gaussianFunctionals`: they keep the products.
* `QuantisationTheory.BVBFV.state_mem_gaussianFunctionals`: the states of the theory are among them.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [hd : DecidableEq ι]
  {W W' : ResidualSpace P} {V : Interaction n P.M ι}
  {X F : List (W.gaugeData.variables ι).Point → StateRing}

/-- **The Laplacian past the exponential of the action.** -/
theorem residualLaplacian_mul_exp_residualAction
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    constantCoefficient 1 2 • residualLaplacian W.gaugeData (mul (exp W.residualAction) X) =
      mul (exp W.residualAction)
        (twistedLaplacian W (pairingMatrix (ι := ι) n W.deg) X) := by
  funext l
  rw [Pi.smul_apply, smul_eq_mul, residualLaplacian_mul_exp, ← smul_eq_mul, ← Pi.smul_apply,
    ← BVBFV.mul_smul']
  refine congrArg (fun Z => mul (exp W.residualAction) Z l) (funext fun k => ?_)
  rw [twistedLaplacian, ← residualLaplacian_eq_secondOrder hX]
  show constantCoefficient 1 2 * (crossTerm W X k + residualLaplacian W.gaugeData X k) =
    _ * _ + _ * _
  rw [mul_add, crossTerm_eq_derivation W hX k, add_comm]

omit [Fintype ι] in
/-- **The boundary operator passes the exponential of the action.** -/
theorem boundaryOperator_mul_exp_residualAction (hn : n ≠ 0) :
    boundaryOperator V { W.gaugeData with eta := W'.propagator } P.boundaryOrientation
        (mul (exp W.residualAction) X) =
      mul (exp W.residualAction)
        (boundaryOperator V { W.gaugeData with eta := W'.propagator } P.boundaryOrientation X) :=
  funext fun l => boundaryOperator_mul_left (G := { W.gaugeData with eta := W'.propagator }) V
    P.isClopen_aPart hn _ (isResidualOnly_exp_residualAction W) (hasDegree_exp_residualAction W) l

omit [Fintype ι] in
/-- The products of the exponential of the residual action with the functionals that have boundedly
many residual fields. -/
def gaussianFunctionals (W : ResidualSpace P) (ι : Type) [DecidableEq ι] :
    Submodule StateRing (List (W.gaugeData.variables ι).Point → StateRing) where
  carrier := {F | ∃ X ∈ boundedFunctionals W ι, F = mul (exp W.residualAction) X}
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X + Y, add_mem hX hY, (mul_add' _ _ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, (mul_zero' _).symm⟩
  smul_mem' := by
    rintro a _ ⟨X, hX, rfl⟩
    exact ⟨a • X, Submodule.smul_mem _ a hX, (BVBFV.mul_smul' _ _ _).symm⟩

omit [Fintype ι] in
/-- The product with the exponential of the action is one of them. -/
theorem mul_exp_mem_gaussianFunctionals (hX : X ∈ boundedFunctionals W ι) :
    mul (exp W.residualAction) X ∈ gaussianFunctionals W ι :=
  ⟨X, hX, rfl⟩

/-- The Laplacian keeps these products. -/
theorem residualLaplacian_mem_gaussianFunctionals (hF : F ∈ gaussianFunctionals W ι) :
    constantCoefficient 1 2 • residualLaplacian W.gaugeData F ∈ gaussianFunctionals W ι := by
  obtain ⟨X, hX, rfl⟩ := hF
  rw [residualLaplacian_mul_exp_residualAction hX.1.1]
  exact mul_exp_mem_gaussianFunctionals (twistedLaplacian_mem_boundedFunctionals hX _)

/-- **The boundary operator keeps these products.** -/
theorem boundaryOperator_mem_gaussianFunctionals (hn : n ≠ 0) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W'.gaugeData)
    (hF : F ∈ gaussianFunctionals W ι) :
    boundaryOperator V { W.gaugeData with eta := W'.propagator } P.boundaryOrientation F ∈
      gaussianFunctionals W ι := by
  obtain ⟨X, hX, rfl⟩ := hF
  rw [boundaryOperator_mul_exp_residualAction hn]
  exact mul_exp_mem_gaussianFunctionals
    (boundaryOperator_mem_boundedFunctionals hn hcme hV hhidden hX)

/-- **The states of the theory are such products.** -/
theorem state_mem_gaussianFunctionals (V : Interaction n P.M ι) (W : ResidualSpace P) :
    W.state V ∈ gaussianFunctionals W ι :=
  mul_exp_mem_gaussianFunctionals (feynmanState_mem_boundedFunctionals V)

omit [Fintype ι] in
/-- The exponential of the residual action is invertible. -/
theorem mul_exp_neg_residualAction (X : List (W.gaugeData.variables ι).Point → StateRing) :
    mul (exp (-W.residualAction)) (mul (exp W.residualAction) X) = X := by
  have h : ∀ b, twist b (-W.residualAction : List (W.gaugeData.variables ι).Point → StateRing) =
      -W.residualAction := twist_eq_self_of_hasDegree fun l hl =>
    neg_eq_zero.2 (hasDegree_residualAction W l hl)
  rw [← mul_assoc', ← exp_add h (twist_residualAction W), neg_add_cancel, exp_zero', one_mul']

omit [Fintype ι] in
/-- The factor of a product with the exponential of the action is determined. -/
theorem mul_exp_residualAction_injective (W : ResidualSpace P) :
    Function.Injective (mul (exp (W.residualAction :
      List (W.gaugeData.variables ι).Point → StateRing))) :=
  Function.LeftInverse.injective mul_exp_neg_residualAction

omit [Fintype ι] in
/-- A product with the exponential of the action has the degree of the factor. -/
theorem hasDegree_mul_exp_iff {d : ℤ} :
    HasDegree d (mul (exp W.residualAction) X) ↔ HasDegree d X := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ : HasDegree 0 (exp (-W.residualAction :
        List (W.gaugeData.variables ι).Point → StateRing)) :=
      HasDegree.exp fun l hl => neg_eq_zero.2 (hasDegree_residualAction W l hl)
    have h₂ := h₁.mul h
    rwa [mul_exp_neg_residualAction, zero_add] at h₂
  · have h₁ := (hasDegree_exp_residualAction (ι := ι) W).mul h
    rwa [zero_add] at h₁

omit [Fintype ι] in
/-- If a functional agrees with the exponential of the action at order zero on the residual fields,
its factor is one there. -/
theorem coeff_zero_factor
    (h : ∀ l : List (W.gaugeData.variables ι).Point, (∀ x ∈ l, CompositeIndex.block? x.1 = none) →
      PowerSeries.coeff 0 (mul (exp W.residualAction) X l) =
        PowerSeries.coeff 0 (exp W.residualAction l))
    {l : List (W.gaugeData.variables ι).Point} (hl : ∀ x ∈ l, CompositeIndex.block? x.1 = none) :
    PowerSeries.coeff 0 (X l) = if l = [] then 1 else 0 := by
  have e : X - one = mul (exp (-W.residualAction))
      (mul (exp W.residualAction) X - exp W.residualAction) := by
    have h₁ := mul_exp_neg_residualAction (W := W) (X - one)
    rwa [sub_eq_add_neg, mul_add', ← neg_one_smul StateRing one, BVBFV.mul_smul', mul_one',
      neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, eq_comm] at h₁
  have h₀ := congrArg (PowerSeries.coeff 0) (congrFun e l)
  have h₃ : PowerSeries.coeff 0 (mul (exp (-W.residualAction))
      (mul (exp W.residualAction) X - exp W.residualAction) l) = 0 := by
    rw [mul, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    have h₂ := h s.2.1 fun x hx => hl x (mem_of_mem_splits_snd hs x hx)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at h₂
    simp [h₂]
  rw [h₃, Pi.sub_apply, map_sub, sub_eq_zero] at h₀
  rw [h₀, one]
  split_ifs <;> simp_all

omit [Fintype ι] in
/-- The factor of a functional of Gaussian type, and its product with the exponential. -/
def gaussianEquiv (W : ResidualSpace P) (ι : Type) [DecidableEq ι] :
    boundedFunctionals W ι ≃ₗ[StateRing] gaussianFunctionals W ι where
  toFun X := ⟨mul (exp W.residualAction) X.1, mul_exp_mem_gaussianFunctionals X.2⟩
  map_add' X Y := Subtype.ext (mul_add' _ X.1 Y.1)
  map_smul' a X := Subtype.ext (BVBFV.mul_smul' a _ X.1)
  invFun F := ⟨mul (exp (-W.residualAction)) F.1, by
    obtain ⟨X, hX, e⟩ := F.2
    rwa [e, mul_exp_neg_residualAction]⟩
  left_inv X := Subtype.ext (mul_exp_neg_residualAction X.1)
  right_inv F := by
    obtain ⟨_, X, hX, rfl⟩ := F
    exact Subtype.ext (congrArg (mul _) (mul_exp_neg_residualAction X))

end QuantisationTheory.BVBFV

end
