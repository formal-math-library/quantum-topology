/-
Smooth cutoff functions adapted to the balls of a Riemannian metric.
-/
import Canon.Lemmas.Riemannian.Cutoff.Smoothing
import Canon.Lemmas.Riemannian.TubeWarp
import Canon.Riemannian.Ball

/-!
# Cutoff functions of geodesic balls

* `Riemannian.exists_contMDiff_cutoff_ball`: every relatively compact ball `B(x, s)` carries a
  smooth function with values in `[0, 1]`, equal to `1` on `B(x, s/2)`, supported in `B(x, s)` and
  with `|dφ| ≤ cutoffConst / s`, the constant being the same for all manifolds, metrics, centres
  and radii.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

omit [FiniteDimensional ℝ E] in
/-- The function `y ↦ min(d(x, y), s)` does not increase the distance `d` of the metric. -/
theorem ofReal_abs_toReal_min_riemannianEDist_sub_le (x : M) (s : ℝ) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ p q : M, ENNReal.ofReal
      |(min (Manifold.riemannianEDist 𝓘(ℝ, E) x p) (ENNReal.ofReal s)).toReal -
        (min (Manifold.riemannianEDist 𝓘(ℝ, E) x q) (ENNReal.ofReal s)).toReal| ≤
      Manifold.riemannianEDist 𝓘(ℝ, E) p q := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro p q
  set d := Manifold.riemannianEDist 𝓘(ℝ, E) p q with hd
  by_cases hdt : d = ⊤
  · simp [hdt]
  set u := fun z => min (Manifold.riemannianEDist 𝓘(ℝ, E) x z) (ENNReal.ofReal s)
  have hu : ∀ z, u z ≠ ⊤ := fun z => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have htri : ∀ z w, u z ≤ u w + Manifold.riemannianEDist 𝓘(ℝ, E) w z := fun z w => by
    simp only [u, ← min_add_add_right]
    exact le_min ((min_le_left _ _).trans Manifold.riemannianEDist_triangle)
      ((min_le_right _ _).trans le_self_add)
  have h : ∀ z w, Manifold.riemannianEDist 𝓘(ℝ, E) w z = d → (u z).toReal ≤ (u w).toReal + d.toReal :=
    fun z w hzw => by
      rw [← ENNReal.toReal_add (hu w) hdt]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu w, hdt⟩) (hzw ▸ htri z w)
  refine (ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨?_, ?_⟩)).trans_eq
    (ENNReal.ofReal_toReal hdt)
  · have := h p q Manifold.riemannianEDist_comm
    simp only [u] at this
    linarith
  · have := h q p hd.symm
    simp only [u] at this
    linarith

/-- The constant of the cutoff functions of balls, the same for all manifolds. -/
noncomputable def cutoffConst : ℝ := 10 * (exists_abs_deriv_smoothTransition_le.choose + 1)

/-- The constant of the cutoff functions is positive. -/
theorem cutoffConst_pos : 0 < cutoffConst := by
  have := exists_abs_deriv_smoothTransition_le.choose_spec.1
  unfold cutoffConst
  positivity

/-- **Cutoff functions.** For every smooth metric `g`, every point `x` and every `s > 0` such that
`B(x, s)` is relatively compact a smooth function `φ` with values in `[0, 1]` is `1` on
`B(x, s/2)`, has its support in `B(x, s)` and has `|dφ(v)| ≤ (C / s) |v|` for all vectors,
`C = cutoffConst`. -/
theorem exists_contMDiff_cutoff_ball [SigmaCompactSpace M] [T2Space M] (x : M) {s : ℝ}
    (hs : 0 < s) (hB : IsCompact (closure (ball g x s))) :
    ∃ φ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ p, φ p ∈ Icc 0 1) ∧
      (∀ p ∈ ball g x (s / 2), φ p = 1) ∧ tsupport φ ⊆ ball g x s ∧
      ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ v : E,
        |fderiv ℝ (φ ∘ e.symm) y v| ≤ cutoffConst / s * √(chartMetric g.inner e y v v) := by
  obtain ⟨hK0, hK⟩ := exists_abs_deriv_smoothTransition_le.choose_spec
  unfold cutoffConst
  set K := exists_abs_deriv_smoothTransition_le.choose
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set f := fun p => (min (Manifold.riemannianEDist 𝓘(ℝ, E) x p) (ENNReal.ofReal s)).toReal
  obtain ⟨h₀, hh₀, happ₀, hder⟩ := exists_contMDiff_approx_of_lipschitz g (f := fun p => f p - s)
    (fun p q => by
      simpa using ofReal_abs_toReal_min_riemannianEDist_sub_le g x s p q)
    (HasCompactSupport.intro hB fun p hp => by
      have hp' : ¬ Manifold.riemannianEDist 𝓘(ℝ, E) x p < ENNReal.ofReal s :=
        fun h => hp (subset_closure h)
      simp only [f, min_eq_right (not_lt.1 hp'), ENNReal.toReal_ofReal hs.le, sub_self])
    (show 0 < s / 20 by positivity)
  set h : M → ℝ := fun p => h₀ p + s
  have hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h :=
    (contDiff_id.add contDiff_const).contMDiff.comp hh₀
  have happ : ∀ p, |h p - f p| ≤ s / 20 := fun p => by
    rw [show h p - f p = h₀ p - (f p - s) by simp only [h]; ring]
    exact happ₀ p
  replace hder : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ v : E,
      |fderiv ℝ (h ∘ e.symm) y v| ≤ 2 * √(chartMetric g.inner e y v v) := fun e he y hy v => by
    rw [show h ∘ e.symm = fun z => (h₀ ∘ e.symm) z + s from rfl, fderiv_add_const]
    exact hder e he y hy v
  set σ : ℝ → ℝ := fun u => Real.smoothTransition (4 - 5 / s * u)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  refine ⟨σ ∘ h, hσ.contMDiff.comp hh, fun p => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, fun p hp => ?_, ?_, fun e he y hy v => ?_⟩
  · have h1 : f p ≤ s / 2 := by
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
        (ENNReal.toReal_ofReal (half_pos hs).le)
      exact (min_le_left _ _).trans hp.le
    have h2 : h p ≤ 3 / 5 * s := by linarith [(abs_le.1 (happ p)).2]
    refine Real.smoothTransition.one_of_one_le ?_
    have : 5 / s * h p ≤ 5 / s * (3 / 5 * s) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h3 : 5 / s * (3 / 5 * s) = 3 := by field_simp
    linarith
  · refine (closure_minimal (t := {p | h p ≤ 4 / 5 * s}) ?_
      (isClosed_le hh.continuous continuous_const)).trans ?_
    · intro p hp
      by_contra hlt
      apply hp
      refine Real.smoothTransition.zero_of_nonpos ?_
      have : 5 / s * (4 / 5 * s) ≤ 5 / s * h p :=
        mul_le_mul_of_nonneg_left (not_le.1 hlt).le (by positivity)
      have h3 : 5 / s * (4 / 5 * s) = 4 := by field_simp
      linarith
    · intro p (hp : h p ≤ 4 / 5 * s)
      show Manifold.riemannianEDist 𝓘(ℝ, E) x p < ENNReal.ofReal s
      by_contra hge
      have h1 : f p = s := by
        simp only [f, min_eq_right (not_lt.1 hge), ENNReal.toReal_ofReal hs.le]
      linarith [(abs_le.1 (happ p)).1]
  · have hd : DifferentiableAt ℝ (h ∘ e.symm) y :=
      (contDiffAt_comp_chart_symm he hy (hh _)).differentiableAt (by simp)
    set u := (h ∘ e.symm) y
    have hσd : HasDerivAt σ (deriv Real.smoothTransition (4 - 5 / s * u) * -(5 / s)) u := by
      have h1 : HasDerivAt (fun w : ℝ => 4 - 5 / s * w) (-(5 / s)) u := by
        simpa using ((hasDerivAt_id u).const_mul (5 / s)).const_sub 4
      exact (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _
        |>.hasDerivAt.comp u h1
    have hc : fderiv ℝ (σ ∘ h ∘ e.symm) y v =
        deriv Real.smoothTransition (4 - 5 / s * u) * -(5 / s) *
          fderiv ℝ (h ∘ e.symm) y v := by
      rw [(hσd.comp_hasFDerivAt y hd.hasFDerivAt).fderiv]
      simp
    rw [Function.comp_assoc, hc, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (show 0 ≤ 5 / s by positivity)]
    calc |deriv Real.smoothTransition (4 - 5 / s * u)| * (5 / s) * |fderiv ℝ (h ∘ e.symm) y v|
        ≤ K * (5 / s) * (2 * √(chartMetric g.inner e y v v)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hK _).1 (by positivity)) (hder e he y hy v)
            (abs_nonneg _) (by positivity)
      _ ≤ 10 * (K + 1) / s * √(chartMetric g.inner e y v v) := by
          rw [show K * (5 / s) * (2 * √(chartMetric g.inner e y v v)) =
            10 * K / s * √(chartMetric g.inner e y v v) by ring]
          gcongr
          linarith

end Riemannian
