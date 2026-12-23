/-
The geodesics of an incomplete metric on the line.
-/
import Canon.Lemmas.Links3.Riemannian.GeodesicUnique
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Lemmas.Riemannian.ConstantCurvature

/-!
# Geodesics of an incomplete line

For the metric `e^{-2x} dx²` on the line, the geodesic from `0` with initial velocity `v` is
`t ↦ -log (1 - v t)`. It reaches infinity at the time `1 / v`, if `v` is positive.

* `Published3.Riemannian.IncompleteLine.isGeodesicAt`.
* `Published3.Riemannian.IncompleteLine.eqOn`: it is the only geodesic from `0` with this velocity.
* `Published3.Riemannian.IncompleteLine.exists_not_isGeodesicAt`: it ends at the time `1 / v`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Published3.Riemannian.IncompleteLine

open _root_.Riemannian (expMetric christoffel christoffel_eq_of_compatible isInvertible_of_pos
  contDiff_exp_smul_mul fderiv_bilin_apply)

/-- The metric `e^{-2x} dx²` in the coordinate of the line. -/
noncomputable def form (x : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  Real.exp (-2 * x) • ContinuousLinearMap.mul ℝ ℝ

theorem form_apply (x u v : ℝ) : form x u v = Real.exp (-2 * x) * (u * v) := rfl

/-- The Christoffel symbols. -/
theorem christoffel_form (y u v : ℝ) : christoffel form y u v = -(u * v) := by
  refine christoffel_eq_of_compatible (fun z u v => ?_) (isInvertible_of_pos _ fun u hu => ?_)
    (Γ := fun u v => -(u * v)) (fun u v => by ring) (fun w u v => ?_) u v
  · rw [form_apply, form_apply, mul_comm u]
  · rw [form_apply]
    exact mul_pos (Real.exp_pos _) (mul_self_pos.2 hu)
  · have hd : DifferentiableAt ℝ form y :=
      (contDiff_exp_smul_mul.differentiable (by simp)).differentiableAt
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x) * (u * v))
        (Real.exp (-2 * y) * -2 * (u * v)) y := by
      simpa using (((hasDerivAt_id y).const_mul (-2)).exp).mul_const (u * v)
    rw [← fderiv_bilin_apply hd]
    have h2 : fderiv ℝ (fun z => form z u v) y w = w * (Real.exp (-2 * y) * -2 * (u * v)) := by
      refine (congrArg (fun L : ℝ →L[ℝ] ℝ => L w) h1.hasFDerivAt.fderiv).trans ?_
      simp
    rw [h2, form_apply, form_apply]
    ring

/-- The curve `t ↦ -log (1 - v t)` is a geodesic as long as it is defined. -/
theorem isGeodesicAt {v t : ℝ} (h : v * t < 1) :
    IsGeodesicAt expMetric (fun t => -Real.log (1 - v * t)) t := by
  have hd : ∀ r ∈ {r : ℝ | v * r < 1},
      HasDerivAt (fun t => -Real.log (1 - v * t)) (v / (1 - v * r)) r := fun r hr => by
    have hr' : 1 - v * r ≠ 0 := (sub_pos.2 hr).ne'
    have h1 := ((((hasDerivAt_id r).const_mul v).const_sub 1).log hr').neg
    refine h1.congr_deriv ?_
    simp [neg_div]
  have ho : IsOpen {r : ℝ | v * r < 1} := isOpen_lt (by fun_prop) continuous_const
  have hc := IdentityChart.chartMetric_chartAt (E := ℝ) expMetric.inner 0
  rw [chartAt_self_eq] at hc
  refine ⟨.refl ℝ, by rw [chartedSpaceSelf_atlas], {r | v * r < 1}, h, fun _ _ => trivial,
    hc.symm ▸ ⟨ho, fun r hr => ⟨(hd r hr).differentiableAt, ?_⟩⟩⟩
  change HasDerivAt (deriv fun t => -Real.log (1 - v * t))
    (-christoffel form (-Real.log (1 - v * r)) (deriv (fun t => -Real.log (1 - v * t)) r)
      (deriv (fun t => -Real.log (1 - v * t)) r)) r
  rw [christoffel_form, neg_neg, (hd r hr).deriv]
  have hr' : 1 - v * r ≠ 0 := (sub_pos.2 hr).ne'
  have h2 : HasDerivAt (fun t => v / (1 - v * t)) (v / (1 - v * r) * (v / (1 - v * r))) r := by
    have h3 := (((hasDerivAt_id r).const_mul v).const_sub 1).fun_inv hr' |>.const_mul v
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => div_eq_mul_inv _ _)
    simp only [id]
    field_simp
  exact h2.congr_of_eventuallyEq (eventually_of_mem (ho.mem_nhds hr) fun t ht => (hd t ht).deriv)

/-- The initial velocity of the curve `t ↦ -log (1 - v t)` is `v`. -/
theorem mfderiv_zero (v : ℝ) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -Real.log (1 - v * t)) 0 (1 : ℝ) : ℝ) = v := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul v).const_sub 1).log (by simp)).neg
  simp only [mfderiv_eq_fderiv]
  refine h.deriv.trans ?_
  simp

/-- Every geodesic from `0` with initial velocity `v` is `t ↦ -log (1 - v t)`. -/
theorem eqOn {γ : ℝ → ℝ} {v : ℝ} {J : Set ℝ} (hJ : IsPreconnected J) (h0J : (0 : ℝ) ∈ J)
    (hv : ∀ t ∈ J, v * t < 1) (h0 : γ 0 = 0)
    (h1 : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) γ 0 (1 : ℝ) : ℝ) = v) (h : ∀ t ∈ J, IsGeodesicAt expMetric γ t) :
    EqOn γ (fun t => -Real.log (1 - v * t)) J :=
  IsGeodesicAt.eqOn hJ h (fun t ht => isGeodesicAt (hv t ht)) h0J (by simp [h0])
    (h1.trans (mfderiv_zero v).symm)

/-- No geodesic from `0` with a positive initial velocity `v` exists up to the time `1 / v`. -/
theorem exists_not_isGeodesicAt {γ : ℝ → ℝ} {v : ℝ} (hv : 0 < v) (h0 : γ 0 = 0)
    (h1 : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) γ 0 (1 : ℝ) : ℝ) = v) :
    ∃ t ∈ Icc 0 v⁻¹, ¬ IsGeodesicAt expMetric γ t := by
  by_contra! h
  have hi : 0 < v⁻¹ := inv_pos.2 hv
  have heq := eqOn isPreconnected_Ico (left_mem_Ico.2 hi)
    (fun t ht => (mul_lt_mul_of_pos_left ht.2 hv).trans_eq (mul_inv_cancel₀ hv.ne')) h0 h1
    fun t ht => h t ⟨ht.1, ht.2.le⟩
  have hs : Tendsto (fun t : ℝ => 1 - v * t) (𝓝[<] v⁻¹) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => ?_⟩
    · have h2 : Continuous fun t : ℝ => 1 - v * t := by fun_prop
      simpa [hv.ne'] using (h2.tendsto v⁻¹).mono_left nhdsWithin_le_nhds
    · exact sub_pos.2 ((mul_lt_mul_of_pos_left ht hv).trans_eq (mul_inv_cancel₀ hv.ne'))
  exact not_tendsto_nhds_of_tendsto_atTop
    ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hs)).congr' <|
      eventually_of_mem (Ico_mem_nhdsLT hi) fun t ht => (heq ht).symm) _
    ((h v⁻¹ ⟨hi.le, le_rfl⟩).mdifferentiableAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end Published3.Riemannian.IncompleteLine
