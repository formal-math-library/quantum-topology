/-
Curves of period `m` run through in `2 π`.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Reidemeister.RegularStability
import Canon.Lemmas.Reidemeister.Stability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Curves of period `m` run through in `2 π`

Polygons with `m` vertices have period `m`, plane diagrams `2 π`.  The change of parameter
`t ↦ t * (m / (2 π))` keeps general position.

## Main results

* `LowDimensionalTopology.sameParam_rate_iff`: it keeps the points of the circles.
* `LowDimensionalTopology.deriv_comp_rate`, `LowDimensionalTopology.iteratedDeriv_comp_rate`: the velocities.
* `LowDimensionalTopology.isGeneric_comp_rate`: it keeps general position.
-/

open Set
open scoped ContDiff

noncomputable section

namespace LowDimensionalTopology

variable {m k : ℕ}

/-- The vertical projection is the projection onto the first two coordinates. -/
theorem shadowL_eq_vertProj (x : EuclideanSpace ℝ (Fin 3)) :
    Reidemeister.shadowL x = Diagram.vertProj x := by
  ext i
  fin_cases i <;> simp [Diagram.vertProj]

/-- The rate is positive. -/
theorem rate_pos [NeZero m] : 0 < (m : ℝ) / (2 * Real.pi) :=
  div_pos (Nat.cast_pos.2 (NeZero.pos m)) (by positivity)

/-- The change of parameter keeps the points of the circles. -/
theorem sameParam_rate_iff [NeZero m] (i j : Fin k) (s t : ℝ) :
    Reidemeister.SameParam (m : ℝ) i j (s * (m / (2 * Real.pi))) (t * (m / (2 * Real.pi))) ↔
      Diagram.SameParam i j s t := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  refine and_congr_right fun _ => exists_congr fun l => ⟨fun h => ?_, fun h => ?_⟩
  · field_simp at h ⊢
    linarith
  · rw [← sub_mul, h]
    field_simp

/-- The velocity after a linear change of parameter. -/
theorem deriv_comp_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (a t : ℝ)
    (hf : DifferentiableAt ℝ f (t * a)) :
    deriv (fun t => f (t * a)) t = a • deriv f (t * a) := by
  have h : HasDerivAt (fun t => f (t * a)) _ t :=
    hf.hasDerivAt.scomp t (hasDerivAt_mul_const a)
  exact h.deriv

/-- The higher derivatives after a linear change of parameter. -/
theorem iteratedDeriv_comp_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (a t : ℝ) :
    iteratedDeriv n (fun t => f (t * a)) t = a ^ n • iteratedDeriv n f (t * a) := by
  rw [show (fun t => f (t * a)) = fun t => f (a * t) from funext fun t => by rw [mul_comm],
    mul_comm t a]
  exact congrFun (iteratedDeriv_comp_const_smul (hf.of_le (WithTop.coe_le_coe.2 le_top)) a) t

/-- The change of parameter keeps general position. -/
theorem isGeneric_comp_rate [NeZero m] {p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : Reidemeister.IsGeneric (m : ℝ) p) :
    Reidemeister.IsGeneric (2 * Real.pi) fun i t => p i (t * (m / (2 * Real.pi))) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hd : ∀ i t, deriv (fun t => p i (t * (m / (2 * Real.pi)))) t =
      (m / (2 * Real.pi)) • deriv (p i) (t * (m / (2 * Real.pi))) := fun i t =>
    deriv_comp_rate _ t (((h.contDiff i).differentiable one_ne_zero) _)
  refine ⟨by positivity, fun i => (h.contDiff i).comp (contDiff_id.mul contDiff_const),
    fun i t => ?_, fun i t => ?_, ?_, ?_⟩
  · show p i ((t + 2 * Real.pi) * (m / (2 * Real.pi))) = p i (t * (m / (2 * Real.pi)))
    rw [show (t + 2 * Real.pi) * ((m : ℝ) / (2 * Real.pi)) = t * (m / (2 * Real.pi)) + m by
      field_simp, h.periodic i]
  · rw [hd]
    exact smul_ne_zero rate_pos.ne' (h.deriv_ne_zero i _)
  · intro i j s t hst
    rw [hd, hd, Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right]
    exact mul_ne_zero rate_pos.ne' (mul_ne_zero rate_pos.ne'
      (h.transversal i j _ _ ⟨hst.1, fun e => hst.2 ((sameParam_rate_iff i j s t).1 e)⟩))
  · intro i j l s t u h₁ h₂
    exact (h.no_triple i j l _ _ _ h₁ h₂).imp (sameParam_rate_iff i j s t).1
      (Or.imp (sameParam_rate_iff j l t u).1 (sameParam_rate_iff i l s u).1)

end LowDimensionalTopology
