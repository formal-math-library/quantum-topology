/-
The parts of decoupled operators over a circle of flat connections.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.FormKernel
import Canon.Lemmas.MonopoleFloer.Reducible.HalfTurn

/-!
# Decoupled operators over a circle of flat connections

Over a circle of flat connections with a cosine as perturbation, the part of a decoupled operator on
functions and one-forms is an affine function of the cosine.  So the equation over the cylinder has
no solutions at the zeros of the perturbation.  Along the paths between these a multiple of the
harmonic form excludes them.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_hasParts`
-/

open scoped Manifold ContDiff Quaternion Real BoundedContinuousFunction Topology
open scoped RealInnerProductSpace
open Filter Manifold Manifold.FrameHodge MeasureTheory MonopoleFloer WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {h : D.Slice → Fin 3 → ℝ}

/-- One-forms as sections. -/
private theorem exists_section (hh : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ h) :
    ∃ σ : SmoothSection D.metric.sliceForms, ∀ y, σ y = toLp 2 (0, toLp 2 (h y)) := by
  have h1 : IsSmoothExtended ((0, ((2 : ℝ) • h, 0)) : Extended D.Slice) :=
    ⟨contMDiff_const, (contDiff_const_smul (2 : ℝ)).contMDiff.comp hh, contMDiff_const⟩
  refine ⟨formSection h1, fun y => ?_⟩
  rw [formSection_apply]
  refine ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun k => ?_))
  exact mul_div_cancel_left₀ _ two_ne_zero

/-- The multiple of the projection to the harmonic forms changes its sign. -/
private theorem exists_le_cos (hL : 0 < formLengthSq D.frame h) : ∃ R : ℝ,
    (∀ t, R ≤ t → 2 * π ^ 2 ≤ Real.cos (2 * π * halfTurn D.frame h t) * (-4 * π ^ 2)) ∧
      ∀ t, t ≤ -R → Real.cos (2 * π * halfTurn D.frame h t) * (-4 * π ^ 2) ≤ -(2 * π ^ 2) := by
  have h0 : 0 < π ^ 2 := by positivity
  have h1 : Tendsto (fun t => Real.cos (2 * π * halfTurn D.frame h t)) atBot (𝓝 1) := by
    have h3 := (Real.continuous_cos.tendsto _).comp
      ((tendsto_halfTurn_atBot hL).const_mul (2 * π))
    rwa [mul_zero, Real.cos_zero] at h3
  have h2 : Tendsto (fun t => Real.cos (2 * π * halfTurn D.frame h t)) atTop (𝓝 (-1)) := by
    have h3 := (Real.continuous_cos.tendsto _).comp
      ((tendsto_halfTurn_atTop hL).const_mul (2 * π))
    rwa [show 2 * π * (1 / 2) = π by ring, Real.cos_pi] at h3
  obtain ⟨R₀, h3⟩ := eventually_atBot.1 (h1.eventually_const_le (u := 1 / 2) (by norm_num))
  obtain ⟨R₁, h4⟩ := eventually_atTop.1 (h2.eventually_le_const (u := -(1 / 2)) (by norm_num))
  refine ⟨max R₁ (-R₀), fun t ht => ?_, fun t ht => ?_⟩
  · nlinarith [h4 t ((le_max_left _ _).trans ht)]
  · nlinarith [h3 t (by linarith [le_max_right R₁ (-R₀)])]

/-- **The parts of decoupled operators** over a circle of flat connections. -/
theorem exists_hasParts (hh : IsCosineAt D.isLocalFrameOn D.perturbation h) :
    ∃ α₀ α₁ : D.FormPart,
      (∀ (ε : ℝ) (c : BlownUp D.Slice) (β : D.ZeroTerm), IsConfiguration D.frame c → c.radius = 0 →
        D.IsDecoupledTerm ε c β → ∃ κ : D.SpinorPart,
          D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors κ ∧
          HasParts β (α₀ + Real.cos (2 * π * torusCoordinates D.frame ![h] c.form 0) • α₁) κ) ∧
      (∀ r : ℝ, r * r = 1 → ∀ v, D.metric.formLine (.const ℝ (α₀ + r • α₁)) v = 0 → v = 0) ∧
      ∀ (a : ℝ →ᵇ D.FormPart) (χ : ℝ → ℝ),
        (∀ t, a t = α₀ + Real.cos (2 * π * halfTurn D.frame h t) • α₁) →
        ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, 0 ≤ χ t) → χ ≠ 0 →
        ∀ v, D.metric.formLine a v = 0 →
          ⟪(lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume
            (D.pathLp fun t => (0, (χ t • h, 0)))).1, D.metric.lineForms.jetValue v⟫ = 0 →
              v = 0 := by
  have h0 : π ^ 2 ≠ 0 := by positivity
  have hs (s r : ℝ) (P : D.FormPart) : s • r • P = (s * r) • P := smul_smul s r P
  obtain ⟨σ, hσ⟩ := exists_section ((mem_harmonicForms _).1 hh.mem_harmonicForms).1
  obtain ⟨R, h1, h2⟩ := exists_le_cos hh.formLengthSq_pos
  refine ⟨D.functionTerm, (-4 * π ^ 2) • lineTerm σ,
    fun ε c β hc hr hβ => ⟨spinorPart β, hβ.isLinearTerm hc hr, ?_⟩, fun r hr v hv => ?_,
    fun a χ ha hχ hχc hχ0 hχ1 v hv hi => ?_⟩
  · rw [hs, mul_comm]
    exact hβ.hasParts hh hc hr hσ
  · rw [hs] at hv
    have h3 : r * (-4 * π ^ 2) ≠ 0 :=
      mul_ne_zero (by rintro rfl; simp at hr) (mul_ne_zero (by norm_num) h0)
    exact eq_zero_of_formLine_const hh.span_eq hσ h3 hv
  · refine eq_zero_of_formLine hh.span_eq hσ hh.ne_zero
      (l := fun t => Real.cos (2 * π * halfTurn D.frame h t) * (-4 * π ^ 2)) (M := 4 * π ^ 2)
      ?_ (by positivity) (fun t => ?_) h1 h2 (fun t => (ha t).trans (by rw [hs])) hχ hχc hχ0 hχ1 hv
      hi
    · have h3 : Continuous (halfTurn D.frame h) :=
        continuous_iff_continuousAt.2 fun t => (hasDerivAt_halfTurn t).continuousAt
      fun_prop
    · have h3 : |-4 * π ^ 2| = 4 * π ^ 2 := by rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
      rw [abs_mul, h3]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

end FurtherProofs.MonopoleKnot.SliceDatum
