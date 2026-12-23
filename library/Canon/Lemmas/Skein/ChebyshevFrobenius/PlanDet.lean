/-
The plan determinant of a strip of the space.
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The plan determinant of a strip of the space

A strip of `ℝ³` is a map `Q` of the plane of the parameters `(t, s)`, lengthwise and across.
Seen from above, its *plan* is the map `(t, s) ↦ (Q (t, s) 0, Q (t, s) 1)`; the strip is seen
from above, with its transverse direction on the left of its lengthwise direction, where the
Jacobian determinant of the plan is positive.  This file defines that determinant,
`Skein.KCF.planDet`, and proves the rules which are used for strips given piece by piece:
it only depends on the germ of the strip, and it is multiplied by the speed under a change of
the lengthwise parameter.

## Main definitions and statements

* `Skein.KCF.fderiv_apply_coord`: the coordinates of the derivative of a strip.
* `Skein.KCF.planDet`: the Jacobian determinant of the plan of a strip.
* `Skein.KCF.deriv_core_eq`, `Skein.KCF.planDet_eq_deriv`: the velocity of a lengthwise line of
  the strip, and the plan determinant in its terms.
* `Skein.KCF.fderiv_comp_clock`, `Skein.KCF.planDet_comp_clock`,
  `Skein.KCF.deriv_core_comp_clock`, `Skein.KCF.fderiv_transverse_comp_clock`,
  `Skein.KCF.injective_fderiv_clock`: change of the lengthwise parameter.
* `Skein.KCF.fderiv_comp_clock_neg`, `Skein.KCF.planDet_comp_clock_neg`,
  `Skein.KCF.injective_fderiv_clock_neg`: change of the lengthwise parameter together with the
  reversal of the transverse one.
-/

open Filter
open scoped Topology

noncomputable section

namespace Skein.KCF

variable {Q Q' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℝ × ℝ} {α : ℝ → ℝ} {t s : ℝ}

/-- The coordinates of the derivative of a strip are the derivatives of its coordinates. -/
theorem fderiv_apply_coord (hQ : DifferentiableAt ℝ Q q) (v : ℝ × ℝ) (k : Fin 3) :
    fderiv ℝ Q q v k = fderiv ℝ (fun p => Q p k) q v := by
  have h1 := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q
    hQ.hasFDerivAt).fderiv
  have e : (fun p => Q p k) = (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ Q := rfl
  rw [e, h1]
  rfl

/-- The Jacobian determinant of the plan `(t, s) ↦ (Q (t, s) 0, Q (t, s) 1)` of a strip. -/
def planDet (Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ Q q (1, 0) 0 * fderiv ℝ Q q (0, 1) 1 - fderiv ℝ Q q (1, 0) 1 * fderiv ℝ Q q (0, 1) 0

/-- The plan determinant only depends on the germ of the strip. -/
theorem planDet_congr (h : Q =ᶠ[𝓝 q] Q') : planDet Q q = planDet Q' q := by
  rw [planDet, planDet, h.fderiv_eq]

/-- The velocity of a lengthwise line of a strip is the derivative of the strip in the
lengthwise direction. -/
theorem deriv_core_eq (hQ : DifferentiableAt ℝ Q (t, s)) (k : Fin 3) :
    deriv (fun τ => Q (τ, s) k) t = fderiv ℝ Q (t, s) (1, 0) k := by
  have h1 : HasFDerivAt (fun p => Q p k) (fderiv ℝ (fun p => Q p k) (t, s)) (t, s) :=
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp (t, s)
      hQ).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => (τ, s)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have h3 := h1.comp_hasDerivAt t h2
  rw [fderiv_apply_coord hQ]
  exact h3.deriv

/-- The plan determinant, from the velocity of the lengthwise line and the transverse
derivative. -/
theorem planDet_eq_deriv (hQ : DifferentiableAt ℝ Q (t, s)) :
    planDet Q (t, s) = deriv (fun τ => Q (τ, s) 0) t * fderiv ℝ Q (t, s) (0, 1) 1 -
      deriv (fun τ => Q (τ, s) 1) t * fderiv ℝ Q (t, s) (0, 1) 0 := by
  rw [planDet, deriv_core_eq hQ, deriv_core_eq hQ]

/-- The derivative of a strip after a change of its lengthwise parameter. -/
theorem fderiv_comp_clock (hQ : DifferentiableAt ℝ Q (α t, s)) (hα : DifferentiableAt ℝ α t)
    (v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => Q (α p.1, p.2)) (t, s) v =
      fderiv ℝ Q (α t, s) (deriv α t * v.1, v.2) := by
  have hc : HasFDerivAt (fun p : ℝ × ℝ => (α p.1, p.2))
      ((deriv α t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (t, s) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => α p.1) (deriv α t • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (t, s) := hα.hasDerivAt.comp_hasFDerivAt (t, s) hasFDerivAt_fst
    exact h1.prodMk hasFDerivAt_snd
  have h := (hQ.hasFDerivAt.comp (t, s) hc).fderiv
  have e : (fun p : ℝ × ℝ => Q (α p.1, p.2)) = Q ∘ fun p : ℝ × ℝ => (α p.1, p.2) := rfl
  rw [e, h]
  simp

/-- The plan determinant is multiplied by the speed under a change of the lengthwise
parameter. -/
theorem planDet_comp_clock (hQ : DifferentiableAt ℝ Q (α t, s)) (hα : DifferentiableAt ℝ α t) :
    planDet (fun p : ℝ × ℝ => Q (α p.1, p.2)) (t, s) = deriv α t * planDet Q (α t, s) := by
  have h0 : fderiv ℝ Q (α t, s) (deriv α t * 1, 0) = deriv α t • fderiv ℝ Q (α t, s) (1, 0) := by
    rw [← map_smul]
    congr 1
    ext <;> simp
  have h1 : fderiv ℝ Q (α t, s) (deriv α t * 0, 1) = fderiv ℝ Q (α t, s) (0, 1) := by
    congr 1
    ext <;> simp
  rw [planDet, planDet, fderiv_comp_clock hQ hα, fderiv_comp_clock hQ hα]
  simp only [h0, h1, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The velocity of a lengthwise line only depends on the germ of the strip. -/
theorem deriv_core_eq_of_eventuallyEq (hQ : DifferentiableAt ℝ Q (t, s)) (h : Q =ᶠ[𝓝 (t, s)] Q')
    (k : Fin 3) :
    deriv (fun τ => Q (τ, s) k) t = deriv (fun τ => Q' (τ, s) k) t := by
  rw [deriv_core_eq hQ, deriv_core_eq (h.differentiableAt_iff.1 hQ), h.fderiv_eq]

/-- The velocity of a lengthwise line is multiplied by the speed under a change of the lengthwise
parameter. -/
theorem deriv_core_comp_clock (hQ : DifferentiableAt ℝ Q (α t, s)) (hα : DifferentiableAt ℝ α t)
    (k : Fin 3) :
    deriv (fun τ => Q (α τ, s) k) t = deriv α t * deriv (fun τ => Q (τ, s) k) (α t) := by
  have hc : DifferentiableAt ℝ (fun p : ℝ × ℝ => Q (α p.1, p.2)) (t, s) :=
    DifferentiableAt.comp (g := Q) (f := fun p : ℝ × ℝ => (α p.1, p.2)) (t, s) hQ
      ((hα.comp (t, s) differentiableAt_fst).prodMk differentiableAt_snd)
  have h0 : fderiv ℝ Q (α t, s) (deriv α t * 1, 0) = deriv α t • fderiv ℝ Q (α t, s) (1, 0) := by
    rw [← map_smul]
    congr 1
    ext <;> simp
  rw [deriv_core_eq hQ, ← smul_eq_mul, ← PiLp.smul_apply, ← h0]
  have h1 := fderiv_comp_clock hQ hα (1, 0)
  rw [← h1]
  exact deriv_core_eq hc k

/-- The transverse derivative does not change under a change of the lengthwise parameter. -/
theorem fderiv_transverse_comp_clock (hQ : DifferentiableAt ℝ Q (α t, s))
    (hα : DifferentiableAt ℝ α t) :
    fderiv ℝ (fun p : ℝ × ℝ => Q (α p.1, p.2)) (t, s) (0, 1) = fderiv ℝ Q (α t, s) (0, 1) := by
  rw [fderiv_comp_clock hQ hα]
  congr 1
  ext <;> simp

/-- An immersion stays an immersion under a change of the lengthwise parameter of nonzero
speed. -/
theorem injective_fderiv_clock (hQ : DifferentiableAt ℝ Q (α t, s))
    (hα : DifferentiableAt ℝ α t) (h0 : deriv α t ≠ 0)
    (hinj : Function.Injective (fderiv ℝ Q (α t, s))) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => Q (α p.1, p.2)) (t, s)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_comp_clock hQ hα] at hv
  have h1 := (injective_iff_map_eq_zero _).1 hinj _ hv
  have h2 : deriv α t * v.1 = 0 := congrArg Prod.fst h1
  have h3 : v.2 = 0 := congrArg Prod.snd h1
  exact Prod.ext ((mul_eq_zero.1 h2).resolve_left h0) h3

/-! ### Change of the lengthwise parameter with a reversal of the transverse one -/

/-- The derivative of a strip after a change of its lengthwise parameter and the reversal of
its transverse parameter. -/
theorem fderiv_comp_clock_neg (hQ : DifferentiableAt ℝ Q (α t, -s))
    (hα : DifferentiableAt ℝ α t) (v : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => Q (α p.1, -p.2)) (t, s) v =
      fderiv ℝ Q (α t, -s) (deriv α t * v.1, -v.2) := by
  have hc : HasFDerivAt (fun p : ℝ × ℝ => (α p.1, -p.2))
      ((deriv α t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))
      (t, s) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => α p.1) (deriv α t • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (t, s) := hα.hasDerivAt.comp_hasFDerivAt (t, s) hasFDerivAt_fst
    exact h1.prodMk hasFDerivAt_snd.neg
  have h := (hQ.hasFDerivAt.comp (t, s) hc).fderiv
  have e : (fun p : ℝ × ℝ => Q (α p.1, -p.2)) = Q ∘ fun p : ℝ × ℝ => (α p.1, -p.2) := rfl
  rw [e, h]
  simp

/-- Under a change of the lengthwise parameter and the reversal of the transverse one the plan
determinant is multiplied by the opposite of the speed: a strip which is run through backwards
and turned over is seen from the same side. -/
theorem planDet_comp_clock_neg (hQ : DifferentiableAt ℝ Q (α t, -s))
    (hα : DifferentiableAt ℝ α t) :
    planDet (fun p : ℝ × ℝ => Q (α p.1, -p.2)) (t, s) = -deriv α t * planDet Q (α t, -s) := by
  have h0 : fderiv ℝ Q (α t, -s) (deriv α t * 1, -0) =
      deriv α t • fderiv ℝ Q (α t, -s) (1, 0) := by
    rw [← map_smul]
    congr 1
    ext <;> simp
  have h1 : fderiv ℝ Q (α t, -s) (deriv α t * 0, -1) = -fderiv ℝ Q (α t, -s) (0, 1) := by
    rw [← map_neg]
    congr 1
    ext <;> simp
  rw [planDet, planDet, fderiv_comp_clock_neg hQ hα, fderiv_comp_clock_neg hQ hα]
  simp only [h0, h1, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- An immersion stays an immersion under a change of the lengthwise parameter of nonzero
speed and the reversal of the transverse parameter. -/
theorem injective_fderiv_clock_neg (hQ : DifferentiableAt ℝ Q (α t, -s))
    (hα : DifferentiableAt ℝ α t) (h0 : deriv α t ≠ 0)
    (hinj : Function.Injective (fderiv ℝ Q (α t, -s))) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => Q (α p.1, -p.2)) (t, s)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_comp_clock_neg hQ hα] at hv
  have h1 := (injective_iff_map_eq_zero _).1 hinj _ hv
  have h2 : deriv α t * v.1 = 0 := congrArg Prod.fst h1
  have h3 : -v.2 = 0 := congrArg Prod.snd h1
  exact Prod.ext ((mul_eq_zero.1 h2).resolve_left h0) (neg_eq_zero.1 h3)

end Skein.KCF
