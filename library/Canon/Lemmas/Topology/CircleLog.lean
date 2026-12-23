/-
Continuous logarithms of nowhere vanishing complex functions, from the covering map `exp`.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Continuous logarithms

Lemmas on continuous logarithms of nowhere vanishing complex valued functions, all obtained from
Mathlib's covering map `Complex.exp : ℂ → ℂ \ {0}`:

* `CircleLog.exists_continuous_log`: on a simply connected, locally path connected space every
  continuous nowhere vanishing function has a continuous logarithm;
* `CircleLog.exists_continuousOn_log_closedBall`: the same on the closed unit disc of `ℂ`, for
  functions that are only given there;
* `CircleLog.exists_log_of_homotopy`: along a homotopy of nowhere vanishing functions a continuous
  logarithm at time `0` gives one at time `1`;
* `CircleLog.not_exists_log_sq`: on the unit circle the function `z ↦ z ^ 2` has no continuous
  logarithm.
-/

open Complex

namespace CircleLog

/-- On a simply connected, locally path connected space, every continuous complex function without
zeros is the exponential of a continuous function. -/
theorem exists_continuous_log {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : A → ℂ) (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    ∃ l : A → ℂ, Continuous l ∧ ∀ a, Complex.exp (l a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f, hf⟩ : C(A, ℂ)) (a₀ := a₀) (e₀ := Complex.log (f a₀)) (Complex.exp_log (h0 a₀))
    (fun a => by simpa using h0 a)
  exact ⟨F, F.continuous, fun a => congrFun hF a⟩

/-- The radial retraction of the complex plane onto the closed unit disc. -/
noncomputable def retract (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) • z

theorem continuous_retract : Continuous retract := by
  have h : Continuous fun z : ℂ => (max 1 ‖z‖)⁻¹ :=
    (continuous_const.max continuous_norm).inv₀ fun z =>
      (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  exact h.smul continuous_id

theorem retract_mem (z : ℂ) : retract z ∈ Metric.closedBall (0 : ℂ) 1 := by
  have h1 : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, retract, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1),
    inv_mul_le_iff₀ h1]
  simp

theorem retract_of_mem {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : retract z = z := by
  rw [mem_closedBall_zero_iff] at hz
  simp [retract, max_eq_left hz]

/-- A continuous complex function without zeros on the closed unit disc of `ℂ` has a continuous
logarithm there. -/
theorem exists_continuousOn_log_closedBall (f : ℂ → ℂ)
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (h0 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z ≠ 0) :
    ∃ l : ℂ → ℂ, Continuous l ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Complex.exp (l z) = f z := by
  obtain ⟨l, hl, hexp⟩ := exists_continuous_log (fun z => f (retract z))
    (hf.comp_continuous continuous_retract retract_mem) (fun z => h0 _ (retract_mem z))
  exact ⟨l, hl, fun z hz => by rw [hexp z, retract_of_mem hz]⟩

/-- Homotopy lifting for logarithms: if `Φ` is a continuous family of nowhere vanishing functions
on `A`, parametrised by the unit interval, and the function at time `0` has a continuous logarithm,
then so has the function at time `1`. -/
theorem exists_log_of_homotopy {A : Type*} [TopologicalSpace A] (Φ : unitInterval × A → ℂ)
    (hΦ : Continuous Φ) (h0 : ∀ p, Φ p ≠ 0) (l₀ : A → ℂ) (hl₀ : Continuous l₀)
    (h : ∀ a, Complex.exp (l₀ a) = Φ (0, a)) :
    ∃ l₁ : A → ℂ, Continuous l₁ ∧ ∀ a, Complex.exp (l₁ a) = Φ (1, a) := by
  let H : C(unitInterval × A, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨Φ p, h0 p⟩, Continuous.subtype_mk hΦ _⟩
  let L := Complex.isCoveringMap_exp.liftHomotopy H ⟨l₀, hl₀⟩ (fun a => Subtype.ext (h a).symm)
  have hL := Complex.isCoveringMap_exp.liftHomotopy_lifts H ⟨l₀, hl₀⟩
    (fun a => Subtype.ext (h a).symm)
  refine ⟨fun a => L (1, a), L.continuous.comp (by fun_prop), fun a => ?_⟩
  exact congrArg Subtype.val (congrFun hL (1, a))

/-- The function `z ↦ z ^ 2` on the unit circle has no continuous logarithm. -/
theorem not_exists_log_sq :
    ¬ ∃ l : Circle → ℂ, Continuous l ∧ ∀ z : Circle, Complex.exp (l z) = (z : ℂ) ^ 2 := by
  rintro ⟨l, hl, hexp⟩
  have h1 : Continuous fun t : ℝ => l (Circle.exp t) := hl.comp Circle.exp.continuous
  have h2 : Continuous fun t : ℝ => 2 * (t : ℂ) * I + l 1 := by fun_prop
  have hcomp : (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘
      (fun t : ℝ => l (Circle.exp t)) =
      (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘
      (fun t : ℝ => 2 * (t : ℂ) * I + l 1) := by
    funext t
    refine Subtype.ext ?_
    simp only [Function.comp_apply]
    rw [hexp, Complex.exp_add, hexp, Circle.coe_exp]
    simp only [Circle.coe_one, one_pow, mul_one]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have heq := Complex.isCoveringMap_exp.eq_of_comp_eq h1 h2 hcomp 0 (by simp)
  have h3 := congrFun heq (2 * Real.pi)
  rw [Circle.exp_two_pi] at h3
  have h4 : (2 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I = 0 := by
    have := h3
    linear_combination -this
  simp [Complex.I_ne_zero] at h4

end CircleLog
