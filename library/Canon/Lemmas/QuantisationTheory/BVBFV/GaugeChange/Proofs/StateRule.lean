/-
Equivalent states are the ends of a path that follows the infinitesimal rule.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SmoothGaugeChange
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.ConjugationRule
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.InfinitesimalRule
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Proofs.StateEquivalence

/-!
# Equivalent states come from the infinitesimal rule

In the source the boundary operator and the state change along a path of data by `dΩ/dt = Ω τ - τ Ω`
and `dψ/dt = (ħ² Δ + Ω) χ - τ ψ`.  By
`QuantisationTheory.BVBFV.areEquivalentUpToSign_of_infinitesimalRule` the states at the two ends of
such a path are equivalent up to a sign.  Here is the converse: states that are equivalent up to a
sign are the ends of such a path, up to that sign.

## Main definitions

* `BVBFV.operatorAt`: the operator of a family at one time.
* `BVBFV.extendFamily`: a family of operators on boundary fields acts on functionals of all fields.
* `QuantisationTheory.BVBFV.FollowsRule`: a path of states follows the infinitesimal rule.

## Main results

* `BVBFV.exists_states`: the path of states.
* `QuantisationTheory.BVBFV.AreEquivalentUpToSign.exists_followsRule`,
  `QuantisationTheory.BVBFV.IsNormalisedFeynmanState.exists_followsRule`: equivalent states come from
  the rule.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Polynomial
open FurtherNotions.BVBFVTests QuantisationTheory.BVBFV StatementNotions.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- An identity of functions for the derivative of the path of states. -/
theorem pathIdentity {R α : Type*} [CommRing R] (c s x : R) (a b d e f h : α → R) :
    -(x • a) + ((c • b + d) + s • (x • f - x • h)) =
      c • (b + (s * x) • e) + (d + (s * x) • f) - x • (a + s • (c • e + h)) := by
  funext l
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

/-- The operator of a family of operators at the time `t`. -/
def operatorAt (t : LaurentPolynomial ℂ) (Ω : symmetricFunctionals ι G →ₛₗ[
      constTime (A := LaurentPolynomial ℂ)] timeFunctionals ι G) :
    (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing :=
  Function.extend Subtype.val (fun F => (atTime t (Ω F)).1) 0

/-- Its values. -/
theorem operatorAt_apply (t) (Ω : symmetricFunctionals ι G →ₛₗ[
      constTime (A := LaurentPolynomial ℂ)] timeFunctionals ι G) (F : symmetricFunctionals ι G) :
    operatorAt t Ω F.1 = (atTime t (Ω F)).1 :=
  Subtype.val_injective.extend_apply _ _ F

variable {Ω : symmetricFunctionals ι G →ₛₗ[constTime (A := LaurentPolynomial ℂ)]
    timeFunctionals ι G} {t : LaurentPolynomial ℂ} {F F' : List (G.variables ι).Point → StateRing}

/-- The operator of a family at one time keeps the symmetric functionals. -/
theorem operatorAt_mem (hF : F ∈ symmetricFunctionals ι G) :
    operatorAt t Ω F ∈ symmetricFunctionals ι G := by
  rw [operatorAt_apply t Ω ⟨F, hF⟩]
  exact (atTime t (Ω ⟨F, hF⟩)).2

/-- It is additive. -/
theorem operatorAt_add (hF : F ∈ symmetricFunctionals ι G) (hF' : F' ∈ symmetricFunctionals ι G) :
    operatorAt t Ω (F + F') = operatorAt t Ω F + operatorAt t Ω F' := by
  rw [operatorAt_apply t Ω ⟨F, hF⟩, operatorAt_apply t Ω ⟨F', hF'⟩]
  refine (operatorAt_apply t Ω (⟨F, hF⟩ + ⟨F', hF'⟩)).trans ?_
  rw [map_add, map_add]
  rfl

/-- It is linear over the coefficients. -/
theorem operatorAt_smul (a : StateRing) (hF : F ∈ symmetricFunctionals ι G) :
    operatorAt t Ω (a • F) = a • operatorAt t Ω F := by
  lift F to symmetricFunctionals ι G using hF
  rw [← Submodule.coe_smul, operatorAt_apply, operatorAt_apply, map_smulₛₗ Ω,
    map_smulₛₗ (atTime t), evalTime_constTime, Submodule.coe_smul]

/-- Two families of operators at one time. -/
theorem operatorAt_operatorAt {τ : symmetricFunctionals ι G →ₛₗ[
      constTime (A := LaurentPolynomial ℂ)] timeFunctionals ι G} (F : symmetricFunctionals ι G) :
    operatorAt t Ω (operatorAt t τ F.1) = (atTime t (Ω (atTime t (τ F)))).1 := by
  rw [operatorAt_apply, operatorAt_apply]

/-- The rule for operators in terms of their values. -/
theorem derivAt_eq_operatorAt {τ U : symmetricFunctionals ι G →ₛₗ[
      constTime (A := LaurentPolynomial ℂ)] timeFunctionals ι G} {F : symmetricFunctionals ι G}
    (h : derivAt t (Ω F) = (atTime t (Ω ((PowerSeries.X : StateRing) • atTime t (τ F))) -
          (PowerSeries.X : StateRing) • atTime t (τ (atTime t (Ω F)))).1 ∧
        derivAt t (U F) = -((PowerSeries.X : StateRing) • atTime t (τ (atTime t (U F)))).1) :
    derivAt t (Ω F) = (PowerSeries.X : StateRing) • operatorAt t Ω (operatorAt t τ F.1) -
        (PowerSeries.X : StateRing) • operatorAt t τ (operatorAt t Ω F.1) ∧
      derivAt t (U F) = -((PowerSeries.X : StateRing) • operatorAt t τ (operatorAt t U F.1)) := by
  rw [h.1, h.2, operatorAt_operatorAt, operatorAt_operatorAt, operatorAt_operatorAt,
    Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, map_smulₛₗ Ω, map_smulₛₗ (atTime t),
    evalTime_constTime, Submodule.coe_smul]
  exact ⟨rfl, rfl⟩

variable (Ω τ U : symmetricFunctionals ι (G.boundaryData G.eta) →ₛₗ[
  constTime (A := LaurentPolynomial ℂ)] timeFunctionals ι (G.boundaryData G.eta))

/-- At each time a family is a linear operator on the symmetric functionals. -/
theorem isFunctionalOperator_operatorAt (t) : IsFunctionalOperator G (operatorAt t Ω) where
  map_symmetric hF := operatorAt_mem hF
  map_add hF hF' := operatorAt_add hF hF'
  map_smul a _ hF := operatorAt_smul a hF

/-- The dependence of a functional of all fields on the boundary fields. -/
def sliceAt (F : symmetricFunctionals ι G) (l : List (G.variables ι).Point) :
    symmetricFunctionals ι (G.boundaryData G.eta) :=
  ⟨F.1 ∘ withResidualTail G.eta l, isSymmetricFunctional_comp_withResidualTail F.2 l⟩

/-- The values of a family of operators on boundary fields on a functional of all fields. -/
def extendFamilyFun (F : symmetricFunctionals ι G) (l : List (G.variables ι).Point) :
    PowerSeries (LaurentPolynomial ℂ)[X] :=
  (boundarySortingSign G.eta l : PowerSeries (LaurentPolynomial ℂ)[X]) *
    (Ω (sliceAt F l)).1 (l.filterMap (boundaryPart? G G.eta))

/-- They are those of the extended operators. -/
theorem evalTime_extendFamilyFun (t) (F : symmetricFunctionals ι G) :
    evalTime t ∘ extendFamilyFun Ω F = extendToResidual G G.eta (operatorAt t Ω) F.1 := by
  funext l
  refine (map_mul (evalTime t) _ _).trans (congrArg₂ (· * ·) (map_intCast _ _) ?_)
  exact (congrFun (operatorAt_apply t Ω (sliceAt F l)) _).symm

/-- A family of operators on boundary fields acts on the functionals of all fields. -/
def extendFamily (F : symmetricFunctionals ι G) : timeFunctionals ι G :=
  ⟨extendFamilyFun Ω F, mem_timeFunctionals_of_evalTime fun r => by
    rw [evalTime_extendFamilyFun]
    exact (isFunctionalOperator_operatorAt Ω _).isSymmetricFunctional F.2⟩

/-- Its values. -/
theorem atTime_extendFamily (t) (F : symmetricFunctionals ι G) :
    (atTime t (extendFamily Ω F)).1 = extendToResidual G G.eta (operatorAt t Ω) F.1 :=
  evalTime_extendFamilyFun Ω t F

/-- Its derivative. -/
theorem derivAt_extendFamily (t) (F : symmetricFunctionals ι G) (l : List (G.variables ι).Point) :
    derivAt t (extendFamily Ω F) l = (boundarySortingSign G.eta l : StateRing) *
      derivAt t (Ω (sliceAt F l)) (l.filterMap (boundaryPart? G G.eta)) := by
  have h : ∀ (k : ℤ) (p : PowerSeries (LaurentPolynomial ℂ)[X]),
      timeDeriv ((k : PowerSeries (LaurentPolynomial ℂ)[X]) * p) = k * timeDeriv p := fun k p => by
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
  refine (congrArg (evalTime t) (h _ _)).trans ((map_mul (evalTime t) _ _).trans ?_)
  exact congrArg (· * _) (map_intCast _ _)

variable {Ω τ U} {t : LaurentPolynomial ℂ}

/-- Two extended operators at one entry. -/
theorem extendToResidual_operatorAt_apply (F : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) :
    extendToResidual G G.eta (operatorAt t Ω) (extendToResidual G G.eta (operatorAt t τ) F) l =
      (boundarySortingSign G.eta l : StateRing) *
        operatorAt t Ω (operatorAt t τ (F ∘ withResidualTail G.eta l))
          (l.filterMap (boundaryPart? G G.eta)) := by
  rw [extendToResidual_extendToResidual]
  rfl

/-- The extended solution of the rule. -/
theorem derivAt_extendFamily_eq_neg (h : ∀ F, derivAt t (U F) =
      -((PowerSeries.X : StateRing) • operatorAt t τ (operatorAt t U F.1)))
    (F : symmetricFunctionals ι G) :
    derivAt t (extendFamily U F) = -((PowerSeries.X : StateRing) • extendToResidual G G.eta
      (operatorAt t τ) (extendToResidual G G.eta (operatorAt t U) F.1)) := by
  funext l
  rw [derivAt_extendFamily, h, Pi.neg_apply, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply,
    extendToResidual_operatorAt_apply, smul_eq_mul, smul_eq_mul, mul_neg, mul_left_comm]
  rfl

/-- The extended operators follow the rule. -/
theorem derivAt_extendFamily_eq_sub
    (h : ∀ F, derivAt t (Ω F) = (PowerSeries.X : StateRing) • operatorAt t Ω (operatorAt t τ F.1) -
      (PowerSeries.X : StateRing) • operatorAt t τ (operatorAt t Ω F.1))
    (F : symmetricFunctionals ι G) :
    derivAt t (extendFamily Ω F) = (PowerSeries.X : StateRing) • extendToResidual G G.eta
        (operatorAt t Ω) (extendToResidual G G.eta (operatorAt t τ) F.1) -
      (PowerSeries.X : StateRing) • extendToResidual G G.eta (operatorAt t τ)
        (extendToResidual G G.eta (operatorAt t Ω) F.1) := by
  funext l
  rw [derivAt_extendFamily, h, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, extendToResidual_operatorAt_apply,
    extendToResidual_operatorAt_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub,
    mul_left_comm, mul_left_comm (boundarySortingSign G.eta l : StateRing)]
  rfl

/-- The time. -/
def timeVariable : PowerSeries (LaurentPolynomial ℂ)[X] :=
  PowerSeries.C Polynomial.X

/-- Its values. -/
theorem evalTime_timeVariable (t) : evalTime t timeVariable = PowerSeries.C t := by
  simp [timeVariable, evalTime]

/-- Its derivative. -/
theorem evalTime_timeDeriv_timeVariable (t) : evalTime t (timeDeriv timeVariable) = 1 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_evalTime, coeff_timeDeriv, timeVariable, PowerSeries.coeff_C, PowerSeries.coeff_one]
  split_ifs <;> simp

variable [Fintype ι]

/-- **The path of states.**  Let `Ω`, `τ` and `U` be families of operators on functionals of the
boundary fields with `dΩ/dt = Ω τ - τ Ω` and `dU/dt = -τ U`, and let `Ψ` and `ξ` be functionals of
all fields.  Then `ψ = U Ψ + t (ħ² Δ + Ω) ξ` has the derivative `(ħ² Δ + Ω) χ - τ ψ` for
`χ = ξ + t τ ξ`.  Here `τ` is written as `X τ`, for the vertex variable `X`. -/
theorem exists_states (hτ : ∀ F m, HasDegree m F.1 → HasDegree m (τ F).1)
    (h : ∀ t F, derivAt t (Ω F) = (atTime t (Ω ((PowerSeries.X : StateRing) • atTime t (τ F))) -
          (PowerSeries.X : StateRing) • atTime t (τ (atTime t (Ω F)))).1 ∧
        derivAt t (U F) = -((PowerSeries.X : StateRing) • atTime t (τ (atTime t (U F)))).1)
    (Ψ ξ : symmetricFunctionals ι G) {m : ℤ} (hξ : HasDegree m ξ.1) :
    ∃ ψ χ : timeFunctionals ι G, HasDegree m χ.1 ∧
      (∀ t, (atTime t ψ).1 = extendToResidual G G.eta (operatorAt t U) Ψ.1 +
        (PowerSeries.C t : StateRing) • (constantCoefficient 1 2 • residualLaplacian G ξ.1 +
          extendToResidual G G.eta (operatorAt t Ω) ξ.1)) ∧
      ∀ t, derivAt t ψ = constantCoefficient 1 2 • residualLaplacian G (atTime t χ).1 +
        extendToResidual G G.eta (operatorAt t Ω) (atTime t χ).1 - (PowerSeries.X : StateRing) •
          extendToResidual G G.eta (operatorAt t τ) (atTime t ψ).1 := by
  let Δξ : symmetricFunctionals ι G := ⟨constantCoefficient 1 2 • residualLaplacian G ξ.1,
    (IsSymmetricFunctional.residualLaplacian ξ.2).smul _⟩
  let ψ := extendFamily U Ψ + timeVariable • (constFamily Δξ + extendFamily Ω ξ)
  let χ := constFamily ξ + timeX • extendFamily τ ξ
  have hψ : ∀ t, (atTime t ψ).1 = extendToResidual G G.eta (operatorAt t U) Ψ.1 +
      (PowerSeries.C t : StateRing) • (constantCoefficient 1 2 • residualLaplacian G ξ.1 +
        extendToResidual G G.eta (operatorAt t Ω) ξ.1) := fun t => by
    rw [map_add, map_smulₛₗ (atTime t), map_add, atTime_constFamily, evalTime_timeVariable]
    exact congrArg₂ (· + ·) (atTime_extendFamily U t Ψ) (congrArg (_ • ·)
      (congrArg (_ + ·) (atTime_extendFamily Ω t ξ)))
  let T := fun t => extendToResidual G G.eta (operatorAt t τ)
  let W := fun t => extendToResidual G G.eta (operatorAt t Ω)
  have hT := fun t => isFunctionalOperator_operatorAt τ t
  have hW := fun t => isFunctionalOperator_operatorAt Ω t
  have hT₀ : ∀ t {F}, IsSymmetricFunctional F → ∀ {m}, HasDegree m F →
      HasDegree m (operatorAt t τ F) := fun t F hF m hm l hl => by
    rw [operatorAt_apply t τ ⟨F, hF⟩]
    exact (congrArg (evalTime t) (hτ ⟨F, hF⟩ m hm l hl)).trans (map_zero _)
  have hχ : ∀ t, (atTime t χ).1 =
      ξ.1 + (PowerSeries.C t * PowerSeries.X : StateRing) • T t ξ.1 := fun t => by
    rw [map_add, map_smulₛₗ (atTime t), atTime_constFamily, evalTime_timeX]
    exact congrArg (ξ.1 + _ • ·) (atTime_extendFamily τ t ξ)
  refine ⟨ψ, χ, fun l hl => eq_of_evalTime_eq fun r => ?_, hψ, fun t => ?_⟩
  · refine (congrFun (hχ r) l).trans ?_
    have h₁ : T r ξ.1 l = 0 := IsFunctionalOperator.hasDegree (fun hF _ => hT₀ r hF) ξ.2 hξ l hl
    simp [hξ l hl, h₁]
  have hU := derivAt_extendFamily_eq_neg (fun F => (derivAt_eq_operatorAt (h t F)).2) Ψ
  have hΩ := derivAt_extendFamily_eq_sub (fun F => (derivAt_eq_operatorAt (h t F)).1) ξ
  have hD := IsSymmetricFunctional.residualLaplacian ξ.2
  have hTξ := (hT t).isSymmetricFunctional ξ.2
  have hWξ := (hW t).isSymmetricFunctional ξ.2
  have hUΨ := (isFunctionalOperator_operatorAt U t).isSymmetricFunctional Ψ.2
  have e := (hT t).extendToResidual_residualLaplacian (hT₀ t) ξ.2 hξ
  have h₁ : derivAt t ψ = derivAt t (extendFamily U Ψ) +
      ((constantCoefficient 1 2 • residualLaplacian G ξ.1 + W t ξ.1) +
        (PowerSeries.C t : StateRing) • derivAt t (extendFamily Ω ξ)) := by
    rw [map_add, derivAt_smul, evalTime_timeDeriv_timeVariable, one_smul, evalTime_timeVariable,
      map_add, map_add, derivAt_constFamily, zero_add, atTime_constFamily]
    exact congrArg (_ + ·) (congrArg (· + _) (congrArg (_ + ·) (atTime_extendFamily Ω t ξ)))
  rw [h₁, hU, hΩ, hχ, hψ, residualLaplacian_add, residualLaplacian_smul,
    (hW t).extendToResidual_add ξ.2 (hTξ.smul _), (hW t).extendToResidual_smul _ hTξ,
    (hT t).extendToResidual_add hUΨ (((hD.smul _).add hWξ).smul _),
    (hT t).extendToResidual_smul _ ((hD.smul _).add hWξ),
    (hT t).extendToResidual_add (hD.smul _) hWξ, (hT t).extendToResidual_smul _ hD, e]
  exact pathIdentity _ _ _ _ _ _ _ _ _

section Propagator

variable {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {Ω τ U : symmetricFunctionals ι (G.boundaryData η) →ₛₗ[constTime (A := LaurentPolynomial ℂ)]
    timeFunctionals ι (G.boundaryData η)}

/-- The path of states, for operators that belong to a second propagator. -/
theorem exists_states_eta (hτ : ∀ F m, HasDegree m F.1 → HasDegree m (τ F).1)
    (h : ∀ t F, derivAt t (Ω F) = (atTime t (Ω ((PowerSeries.X : StateRing) • atTime t (τ F))) -
          (PowerSeries.X : StateRing) • atTime t (τ (atTime t (Ω F)))).1 ∧
        derivAt t (U F) = -((PowerSeries.X : StateRing) • atTime t (τ (atTime t (U F)))).1)
    (Ψ ξ : symmetricFunctionals ι G) {m : ℤ} (hξ : HasDegree m ξ.1) :
    ∃ ψ χ : timeFunctionals ι G, HasDegree m χ.1 ∧
      (∀ t, (atTime t ψ).1 = extendToResidual G η (operatorAt t U) Ψ.1 +
        (PowerSeries.C t : StateRing) • (constantCoefficient 1 2 • residualLaplacian G ξ.1 +
          extendToResidual G η (operatorAt t Ω) ξ.1)) ∧
      ∀ t, derivAt t ψ = constantCoefficient 1 2 • residualLaplacian G (atTime t χ).1 +
        extendToResidual G η (operatorAt t Ω) (atTime t χ).1 -
          (PowerSeries.X : StateRing) • extendToResidual G η (operatorAt t τ) (atTime t ψ).1 := by
  simp only [extendToResidual_with_eta (η := η) (η' := G.eta)]
  exact exists_states (G := G) (Ω := Ω) (τ := τ) (U := U) hτ h Ψ ξ hξ

omit [Fintype ι] in
/-- Operators with the same values on symmetric functionals have the same extension. -/
theorem extendToResidual_congr {u u' : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (h : ∀ F : symmetricFunctionals ι (G.boundaryData η), u F.1 = u' F.1)
    (F : symmetricFunctionals ι G) :
    extendToResidual G η u F.1 = extendToResidual G η u' F.1 := by
  rw [extendToResidual_with_eta (η' := G.eta), extendToResidual_with_eta (η' := G.eta)]
  exact funext fun l => congrArg (_ * ·) (congrFun (h (sliceAt F l)) _)

end Propagator

end BVBFV

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P} {ι : Type} [Fintype ι]
  {V : Interaction n P.M ι} {c : ResidualBases gf} {Z : Set StateRing}
  {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}

/-- The path `Ω` of operators on functionals of the boundary fields and the path `ψ` of states
**follow the infinitesimal rule** for `X τ` and `χ`, with `X` the vertex variable, and `Ω` leads
from the boundary operator of the gauge fixing of `c` to that of `gf'`. -/
structure FollowsRule (c : ResidualBases gf) (gf' : GaugeFixing P) (V : Interaction n P.M ι)
    (τ Ω : symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator) →ₛₗ[
      constTime (A := LaurentPolynomial ℂ)]
        timeFunctionals ι (c.gaugeData.boundaryData gf'.propagator))
    (ψ χ : timeFunctionals ι c.gaugeData) : Prop where
  /-- `τ` has degree `0`. -/
  hasDegree_tau : ∀ F m, HasDegree m F.1 → HasDegree m (τ F).1
  /-- `χ` has degree `-1`. -/
  hasDegree_chi : HasDegree (-1) χ.1
  /-- The path of operators starts at the first boundary operator. -/
  atTime_zero : ∀ F, (atTime 0 (Ω F)).1 =
    boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation F.1
  /-- It ends at the second. -/
  atTime_one : ∀ F, (atTime 1 (Ω F)).1 =
    boundaryOperator V (c.gaugeData.boundaryData gf'.propagator) P.boundaryOrientation F.1
  /-- `dΩ/dt = Ω (X τ) - (X τ) Ω`. -/
  derivAt_operator : ∀ t F, derivAt t (Ω F) =
    (PowerSeries.X : StateRing) • operatorAt t Ω (operatorAt t τ F.1) -
      (PowerSeries.X : StateRing) • operatorAt t τ (operatorAt t Ω F.1)
  /-- `dψ/dt = (ħ² Δ + Ω) χ - (X τ) ψ`. -/
  derivAt_state : ∀ t, derivAt t ψ =
    constantCoefficient 1 2 • residualLaplacian c.gaugeData (atTime t χ).1 +
      extendToResidual c.gaugeData gf'.propagator (operatorAt t Ω) (atTime t χ).1 -
        (PowerSeries.X : StateRing) •
          extendToResidual c.gaugeData gf'.propagator (operatorAt t τ) (atTime t ψ).1

/-- **Equivalent states come from the infinitesimal rule.**  If `Ψ` and `Ψ'` are equivalent up to a
sign, then `Ψ` and `Ψ'` or `-Ψ'` are the ends of a path of states that follows the rule, provided
that the boundary operator keeps the functionals symmetric in the letters. -/
theorem AreEquivalentUpToSign.exists_followsRule (hn : n ≠ 0)
    (hΨ : Ψ ∈ symmetricFunctionals ι c.gaugeData)
    (hΩ : ∀ F ∈ symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation F ∈
        symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator))
    (h : AreEquivalentUpToSign c gf' V Z Ψ Ψ') :
    ∃ (ε : StateRing), (ε = 1 ∨ ε = -1) ∧ ∃ τ Ω ψ χ, FollowsRule c gf' V τ Ω ψ χ ∧
      (atTime 0 ψ).1 = Ψ ∧ (atTime 1 ψ).1 = ε • Ψ' := by
  obtain ⟨ε, u, ξ, hε, hu, -, hξ, hw, hd, e⟩ := h
  obtain ⟨τ, Ω, U, hτ, h₀, h'⟩ := exists_rule_of_isBoundaryConjugation hn P.isClopen_aPart hΩ hu
  obtain ⟨ψ, χ, hχ, hψ, hr⟩ := exists_states_eta hτ h' ⟨Ψ, hΨ⟩ ⟨ξ, hξ, hw⟩ hd
  refine ⟨ε, hε, τ, Ω, ψ, χ, ⟨hτ, hχ, fun F => (h₀ F).1, fun F => (h₀ F).2.1,
    fun t F => (derivAt_eq_operatorAt (h' t F)).1, hr⟩, ?_, ?_⟩
  · have h₁ := extendToResidual_congr (u := operatorAt 0 U) (u' := id) (fun F =>
      (operatorAt_apply 0 U F).trans (congrArg Subtype.val (h₀ F).2.2.1)) ⟨Ψ, hΨ⟩
    rw [hψ, h₁, map_zero, zero_smul, add_zero]
    exact extendToResidual_id hΨ.1
  · have h₁ := extendToResidual_congr (u := operatorAt 1 U) (u' := u) (fun F =>
      (operatorAt_apply 1 U F).trans (h₀ F).2.2.2) ⟨Ψ, hΨ⟩
    have h₂ := extendToResidual_congr (u := operatorAt 1 Ω)
      (u' := boundaryOperator V (c.gaugeData.boundaryData gf'.propagator) P.boundaryOrientation)
      (fun F => (operatorAt_apply 1 Ω F).trans (h₀ F).2.1) ⟨ξ, hξ, hw⟩
    rw [hψ, h₁, h₂, map_one, one_smul]
    refine Eq.trans (congrArg₂ (· + ·) rfl ?_) (sub_eq_iff_eq_add'.1 e).symm
    refine congrArg₂ (· + ·) rfl ((extendToResidual_with_eta (η' := c.gaugeData.eta) _ _).trans ?_)
    exact funext fun l => (boundaryOperator_eq_extend_eta c.gaugeData P.isClopen_aPart V
      P.boundaryOrientation gf'.propagator hn hξ l).symm

/-- **Equivalent states of a theory come from the infinitesimal rule**, if the interaction solves
the classical master equation, is unimodular and has no hidden faces. -/
theorem IsNormalisedFeynmanState.exists_followsRule [DecidableEq ι] (hn : n ≠ 0)
    (hV : V.SatisfiesCME) (hu : V.IsUnimodular) (hf : HiddenFacesVanish V c.gaugeData)
    (hΨ : IsNormalisedFeynmanState V c c Ψ) (h : AreEquivalentUpToSign c gf' V Z Ψ Ψ') :
    ∃ (ε : StateRing), (ε = 1 ∨ ε = -1) ∧ ∃ τ Ω ψ χ, FollowsRule c gf' V τ Ω ψ χ ∧
      (atTime 0 ψ).1 = Ψ ∧ (atTime 1 ψ).1 = ε • Ψ' :=
  h.exists_followsRule hn hΨ.isSymmetricFunctional fun F hF =>
    isSymmetricFunctional_boundaryOperator (ResidualSpace.ofBases c) hn hV hu hf (g := F) hF

end QuantisationTheory.BVBFV
