import Canon.Lemmas.RingTheory.GradedCompletionFlow

/-!
# Conjugation by an exponential in a graded completion

In the completion of a graded algebra over a field of characteristic zero, conjugation by the
exponential of `u` is the exponential of `ad u`, and the exponential of `u + c` splits off the
exponential of `u` when the iterated brackets of `c` with `u` commute.

## Main definitions

* `GradedCompletion.adLeft u`: the derivation `y ↦ u * y - y * u`.

## Main statements

* `GradedCompletion.exp_mul_eq_expOp_adLeft_mul_exp`: `exp u * y = exp (ad u) y * exp u`.
* `GradedCompletion.exp_add_eq_exp_mul_exp`: `exp (u + c) = exp (∑ (ad u) ^ m c / (m + 1)!) *
  exp u`.
-/

open Finset

namespace PowerSeries

/-- A Leibniz rule between three linear maps holds for their action on the coefficients. -/
theorem mapCoeff_mul_of_leibniz {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]
    {e f g : R →ₗ[k] R} (h : ∀ a b, e (a * b) = f a * b + a * g b) (F G : PowerSeries R) :
    mapCoeff k e (F * G) = mapCoeff k f F * G + F * mapCoeff k g G := by
  ext n
  rw [coeff_mapCoeff, coeff_mul, map_add, coeff_mul, coeff_mul, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [h, coeff_mapCoeff, coeff_mapCoeff]

end PowerSeries

namespace GradedCompletion

open PowerSeries (flow coeff)

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜]

/-- The derivation `y ↦ u * y - y * u`. -/
noncomputable def adLeft (u : GradedCompletion 𝒜) : Module.End k (GradedCompletion 𝒜) :=
  LinearMap.mulLeft k u - LinearMap.mulRight k u

theorem adLeft_apply (u y : GradedCompletion 𝒜) : adLeft u y = u * y - y * u := rfl

theorem adLeft_mul (u a b : GradedCompletion 𝒜) :
    adLeft u (a * b) = adLeft u a * b + a * adLeft u b := by
  simp only [adLeft_apply]
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

theorem raisesDegree_adLeft {u : GradedCompletion 𝒜} (hu : u ∈ degreeGE 𝒜 1) :
    RaisesDegree (adLeft u) := fun n x hx => by
  have h1 := mul_mem_degreeGE hu hx
  have h2 := mul_mem_degreeGE hx hu
  rw [add_comm] at h1
  exact Submodule.sub_mem _ h1 h2

variable [CharZero k]

/-- The exponential is the exponential of the left multiplication, applied to `1`. -/
theorem expOp_mulLeft_one (u : GradedCompletion 𝒜) :
    expOp (LinearMap.mulLeft k u) 1 = exp u := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_expOp, component_exp]
  refine sum_congr rfl fun n _ => ?_
  rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one, map_inv₀, map_natCast]

/-- The left multiplication by `exp u` is the exponential of the left multiplication by `u`. -/
theorem expOp_mulLeft {u : GradedCompletion 𝒜} (hu : u ∈ degreeGE 𝒜 1) (y : GradedCompletion 𝒜) :
    expOp (LinearMap.mulLeft k u) y = exp u * y := by
  have h := map_expOp (T := LinearMap.mulRight k y) (fun n x hx => by
      have h' := mul_mem_degreeGE hx (show y ∈ degreeGE 𝒜 0 by
        rw [degreeGE_zero]; exact Submodule.mem_top)
      exact h')
    (raisesDegree_mulLeft hu) (E' := LinearMap.mulLeft k u) (fun x => mul_assoc u x y) 1
  rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, one_mul, expOp_mulLeft_one] at h
  exact h.symm

/-- Conjugation by `exp u` is the exponential of `ad u`. -/
theorem exp_mul_eq_expOp_adLeft_mul_exp {u : GradedCompletion 𝒜} (hu : u ∈ degreeGE 𝒜 1)
    (y : GradedCompletion 𝒜) : exp u * y = expOp (adLeft u) y * exp u := by
  have h : ∀ a b, LinearMap.mulLeft k u (a * b) =
      adLeft u a * b + a * LinearMap.mulLeft k u b := fun a b => by
    simp only [adLeft_apply, LinearMap.mulLeft_apply]
    simp only [sub_mul, mul_assoc]
    abel
  have e : flow (LinearMap.mulLeft k u) y =
      flow (adLeft u) y * flow (LinearMap.mulLeft k u) 1 := by
    refine PowerSeries.eq_of_ncDerivative_eq_mapCoeff (LinearMap.mulLeft k u)
      (PowerSeries.ncDerivative_flow _ _) ?_ ?_
    · rw [PowerSeries.ncDerivative_mul, PowerSeries.ncDerivative_flow,
        PowerSeries.ncDerivative_flow, PowerSeries.mapCoeff_mul_of_leibniz h]
    · simp [PowerSeries.coeff_flow, PowerSeries.coeff_mul]
  rw [← expOp_mulLeft hu, expOp_eq_seriesSum_flow, e,
    seriesSum_mul (flow_mem_filteredSeries (raisesDegree_adLeft hu) y)
      (flow_mem_filteredSeries (raisesDegree_mulLeft hu) 1),
    ← expOp_eq_seriesSum_flow, ← expOp_eq_seriesSum_flow, expOp_mulLeft_one]

/-- The exponential of `u + c` when the iterated brackets of `c` with `u` commute. -/
theorem exp_add_eq_exp_mul_exp {u c : GradedCompletion 𝒜} (hu : u ∈ degreeGE 𝒜 1)
    (hc : c ∈ degreeGE 𝒜 1)
    (hcomm : ∀ i j, Commute ((adLeft u ^ i) c) ((adLeft u ^ j) c)) :
    exp (u + c) =
      exp (sumSeq 𝒜 fun m => ((m + 1).factorial : k)⁻¹ • (adLeft u ^ m) c) * exp u := by
  set D := adLeft u + LinearMap.mulLeft k c
  have h : ∀ a b, LinearMap.mulLeft k (u + c) (a * b) =
      D a * b + a * LinearMap.mulLeft k u b := fun a b => by
    simp only [D, LinearMap.add_apply, adLeft_apply, LinearMap.mulLeft_apply]
    simp only [add_mul, sub_mul, mul_assoc]
    abel
  have e : flow (LinearMap.mulLeft k (u + c)) (1 : GradedCompletion 𝒜) =
      flow D 1 * flow (LinearMap.mulLeft k u) 1 := by
    refine PowerSeries.eq_of_ncDerivative_eq_mapCoeff (LinearMap.mulLeft k (u + c))
      (PowerSeries.ncDerivative_flow _ _) ?_ ?_
    · rw [PowerSeries.ncDerivative_mul, PowerSeries.ncDerivative_flow,
        PowerSeries.ncDerivative_flow, PowerSeries.mapCoeff_mul_of_leibniz h]
    · simp [PowerSeries.coeff_flow, PowerSeries.coeff_mul]
  rw [← expOp_mulLeft_one, expOp_eq_seriesSum_flow, e,
    seriesSum_mul (flow_mem_filteredSeries ((raisesDegree_adLeft hu).add (raisesDegree_mulLeft hc)) 1)
      (flow_mem_filteredSeries (raisesDegree_mulLeft hu) 1),
    ← expOp_eq_seriesSum_flow, ← expOp_eq_seriesSum_flow, expOp_mulLeft_one,
    expOp_add_mulLeft (adLeft_mul u) (raisesDegree_adLeft hu) hc hcomm,
    expOp_one (adLeft_mul u), mul_one]

end GradedCompletion
