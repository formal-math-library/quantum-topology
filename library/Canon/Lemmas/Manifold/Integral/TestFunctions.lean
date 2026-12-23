/-
Top forms are detected by non-negative test functions.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.StatementNotions.CurveArea.PositiveIntegral

/-!
# Test functions

The value of a continuous top form `T` at a point `x` is zero if `∫ g T = 0` for enough continuous
non-negative functions `g` with support near `x`: otherwise `T` has near `x` the sign of an
orientation.  The manifold may have a boundary.

## Main results

* `Manifold.apply_eq_zero_of_forall_exists_integral_smul_eq_zero`: the value at a point.
* `Manifold.eq_zero_of_forall_exists_integral_smul_eq_zero`: the form.
-/

open Function Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- **The value of a top form at a point is detected by non-negative test functions near it.** -/
theorem apply_eq_zero_of_forall_exists_integral_smul_eq_zero (o : Orientation I M) {k : ℕ}
    {T : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : k = finrank ℝ E) (hc : ContinuousInCharts I T) {x : M}
    (hg : ∀ U ∈ 𝓝 x, ∃ g : M → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y) ∧ g x ≠ 0 ∧
      (∀ y ∉ U, g y = 0) ∧ Manifold.integral I o (fun y => g y • T y) = 0) : T x = 0 := by
  set b := finBasis ℝ E
  set D := formDensity I o T h b
  set φ : M → ℝ := fun y => chartJac I x y • D y
  have hD : φ x = 0 → T x = 0 := fun hx => by
    have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    have hD0 : D x = 0 := (mul_eq_zero.1 hx).resolve_left
      (abs_ne_zero.2 (det_tangentCoordChange_ne_zero I (mem_extChartAt_source x)))
    refine ContinuousAlternatingMap.ext fun v => ?_
    set v' : Fin (finrank ℝ E) → E := fun i => v (Fin.cast h.symm i)
    have h1 := frameSign_smul_apply_comp I o T h b x (b.constr ℝ v')
    rw [show formDensity I o T h b x = 0 from hD0, smul_zero] at h1
    rw [smul_eq_mul] at h1
    refine (congrArg (T x) (funext fun i => ?_)).symm.trans ((mul_eq_zero.1 h1).resolve_left ?_)
    · exact (Basis.constr_basis b ℝ v' (Fin.cast h i)).trans (congrArg v (Fin.ext rfl))
    unfold frameSign
    split_ifs <;> norm_num
  by_contra hx
  have hx0 : φ x ≠ 0 := fun h0 => hx (hD h0)
  have hcont : ContinuousAt φ x :=
    (isContinuousDensity_formDensity I o hc h b x).continuousAt
      (extChartAt_source_mem_nhds x)
  have hev : ∀ᶠ y in 𝓝 x, 0 < φ x * φ y :=
    ((continuousAt_const.mul hcont).eventually_const_lt
      (show (0 : ℝ) < φ x * φ x from mul_self_pos.2 hx0))
  obtain ⟨g, hgc, hg0, hgx, hgU, hgint⟩ := hg _ hev
  set ε := φ x
  have hdens : ∀ y, formDensity I o (fun y => (ε * g y) • T y) h b y = g y * (ε * D y) :=
    fun y => by
      show frameSign _ _ • ((ε * g y) • T y _) = g y * (ε * (frameSign _ _ • T y _))
      simp only [smul_eq_mul]
      ring
  have hnn : ∀ y, 0 ≤ formDensity I o (fun y => (ε * g y) • T y) h b y := fun y => by
    rw [hdens y]
    by_cases hy : 0 < ε * φ y
    · refine mul_nonneg (hg0 y) ?_
      have h2 : 0 ≤ chartJac I x y := abs_nonneg _
      simp only [φ, smul_eq_mul] at hy
      nlinarith
    · rw [hgU y hy, zero_mul]
  have hTc : ContinuousInCharts I (fun y => (ε * g y) • T y) := fun c v =>
    ((continuous_const.mul hgc).continuousOn.smul (hc c v)).congr fun _ _ => rfl
  have hint : Manifold.integral I o (fun y => (ε * g y) • T y) = 0 := by
    have h1 := LocalCohomology.integral_smul_form o ε (fun y => g y • T y) h
    rw [hgint, mul_zero] at h1
    simpa only [mul_smul, Pi.smul_def] using h1
  refine (StatementNotions.CurveArea.integral_pos o h hTc hnn (p := x) ?_).ne' hint
  rw [hdens x]
  exact mul_ne_zero hgx (mul_ne_zero hx0 fun h0 => hx0 (mul_eq_zero_of_right _ h0))

/-- **Top forms are detected by non-negative test functions.** -/
theorem eq_zero_of_forall_exists_integral_smul_eq_zero (o : Orientation I M) {k : ℕ}
    {T : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : k = finrank ℝ E) (hc : ContinuousInCharts I T)
    (hg : ∀ x, ∀ U ∈ 𝓝 x, ∃ g : M → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y) ∧ g x ≠ 0 ∧
      (∀ y ∉ U, g y = 0) ∧ Manifold.integral I o (fun y => g y • T y) = 0) : T = 0 :=
  funext fun x => apply_eq_zero_of_forall_exists_integral_smul_eq_zero o h hc (hg x)

end Manifold
