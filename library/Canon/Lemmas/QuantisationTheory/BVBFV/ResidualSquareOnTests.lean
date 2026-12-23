/-
The boundary operator of a space of residual fields squares to zero on states with test
coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualProbeDifferential
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal

/-!
# `Ω` squares to zero on the states with test coordinates

For any space of residual fields the state with test coordinates satisfies `(Ω + E) ψ = 0` with
`E = ħ² Δ + (-1)^d i ħ L`, where `L` is the differential of the residual fields and test
coordinates.  As `E` squares to zero on the state and anticommutes with `Ω`, also `Ω Ω ψ = 0`.

## Main results

* `QuantisationTheory.BVBFV.coeff_master_withTests_add_derivation_eq_zero`
* `QuantisationTheory.BVBFV.coeff_boundaryOperator_boundaryOperator_withTests`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)

include hcme hV hhidden hβ hβ0

/-- **The master equation with test coordinates.** -/
theorem coeff_master_withTests_add_derivation_eq_zero (K : ℕ)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    PowerSeries.coeff K (masterOperator V (withTests W inA hp β) P.boundaryOrientation
        (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation) l +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        derivation (testsDifferential W inA hp β ι)
          (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation) l) = 0 :=
  coeff_masterOperator_add_derivation_eq_zero (isStokesGaugeData_withTests W hβ)
    (isBoundaryAdapted_withTests W hβ hβ0) hcme hV
    ((hiddenFacesVanish_withTests_iff W V).mpr hhidden) _
    (carriesDifferentialSum_testsDifferential W hβ) K l

/-- **`Ω` squares to zero on the state with test coordinates**, to every order. -/
theorem coeff_boundaryOperator_boundaryOperator_withTests (hn : n ≠ 0) (j : ℕ)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    PowerSeries.coeff j (boundaryOperator V (withTests W inA hp β) P.boundaryOrientation
      (boundaryOperator V (withTests W inA hp β) P.boundaryOrientation
        (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation)) l) = 0 := by
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  revert l
  set G := withTests W inA hp β
  set oN := P.boundaryOrientation
  have hA : IsClopen G.aPart := hG.isClopen_aPart
  set ψ := feynmanState V G P.orientation oN
  have hψ : ψ ∈ formalFunctionals (G.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  set a := constantCoefficient 1 2
  set b := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := testsDifferential W inA hp β ι
  set Ω := truncatedOperator G V hA oN j
  have hΩ : ∀ f m, AgreeUpTo j (boundaryOperator V G oN f m) (Ω f m) :=
    agreeUpTo_boundaryOperator G hA V hn oN j
  intro l
  -- `E ψ` is minus `Ω ψ` to the order
  have hmaster : ∀ m, AgreeUpTo j (boundaryOperator V G oN ψ m)
      (((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) m) := fun m i _ => by
    have h := coeff_master_withTests_add_derivation_eq_zero W (hp := hp) hcme hV hhidden hβ hβ0 i m
    simp only [masterOperator, Pi.add_apply, map_add] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, map_add, map_neg]
    linear_combination h
  have h₁ : AgreeUpTo j (boundaryOperator V G oN (boundaryOperator V G oN ψ) l)
      ((-a) * Ω (residualLaplacian G ψ) l + (-b) * Ω (derivation D ψ) l) := fun i hi => by
    rw [hΩ _ l i hi, agreeUpTo_truncatedOperator G V hA oN j hmaster l i hi,
      truncatedOperator_smul_add]
    rfl
  have hE₁ : AgreeUpTo j (residualLaplacian G (Ω ψ) l)
      (residualLaplacian G ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l) :=
    agreeUpTo_residualLaplacian (fun m i hi => ((hΩ ψ m i hi).symm.trans (hmaster m i hi))) l
  have hE₂ : AgreeUpTo j (derivation D (Ω ψ) l)
      (derivation D ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l) :=
    AgreeUpTo.derivation D (fun m i hi => ((hΩ ψ m i hi).symm.trans (hmaster m i hi))) l
  have hpair : residualLaplacian G (derivation D ψ) l = -derivation D (residualLaplacian G ψ) l :=
    residualLaplacian_testsDifferential_feynmanState W hβ V l
  have hsq : SquaresToZero D StateRing := squaresToZero_testsDifferential W
  have hLap : Ω (residualLaplacian G ψ) l = -residualLaplacian G (Ω ψ) l :=
    eq_neg_of_add_eq_zero_left (truncatedOperator_residualLaplacian V hA oN j hn hψ l)
  have hDer : Ω (derivation D ψ) l = -derivation D (Ω ψ) l :=
    truncatedOperator_derivation_eq_neg V hA oN j hn hψ D
      (isResidualField_testsDifferential W inA hp β) hsq l
  have hflat : a * residualLaplacian G ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l +
      b * derivation D ((-a) • residualLaplacian G ψ + (-b) • derivation D ψ) l = 0 := by
    simp only [residualLaplacian_add, residualLaplacian_smul, derivation_add, derivation_smul,
      residualLaplacian_residualLaplacian hψ,
      derivation_derivation_eq_zero odd_neg_one hsq hψ, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination (-(a * b)) * hpair
  rw [h₁ j le_rfl, hLap, hDer, neg_mul_neg, neg_mul_neg, map_add, hE₁.mul_left a j le_rfl,
    hE₂.mul_left b j le_rfl, ← map_add, hflat, map_zero]

end QuantisationTheory.BVBFV
