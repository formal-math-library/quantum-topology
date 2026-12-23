/-
The integrals of the faces as functions of the parameter.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceLimit

/-!
# The integrals of the faces as functions of the parameter

For forms bounded on trees with limits at every scale the integral of each face is measurable and
bounded on the values of the parameter, so it can be integrated over intervals.

## Main results

* `Manifold3.KKT.intervalIntegrable_integral_faceDensity`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi.PointClusters
open scoped Topology ENNReal Interval

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
  {β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {γ : BlockMap cl → Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} {W : (Fin m → R3) → ℝ}

/-- **The integral of a face can be integrated over the parameter.** -/
theorem intervalIntegrable_integral_faceDensity (hU : IsOpen U) (hW : Continuous W)
    (hWc : HasCompactSupport W) (hWU : tsupport W ⊆ U)
    (hdiam : ∀ w ∈ tsupport W, ∀ a b : Option (Fin m), cl a = cl b →
      ‖a.elim 0 w - b.elim 0 w‖ ≤ 1)
    (hcont : ∀ h ∈ T, ∀ t, ∀ x ∈ U, x ∈ separatedSet cl → ContinuousAt (β h) (t, x))
    (hbdd : IsTreeBounded cl T β I (tsupport W))
    (hlim : ∀ f : BlockMap cl, f.Nontrivial → f.HasScaledLimit T β (γ f) I U)
    {f : BlockMap cl} (hf : f.Nontrivial) {a b : ℝ} (hab : uIcc a b ⊆ I) :
    IntervalIntegrable (fun t => ∫ q, f.faceDensity hp hT W (γ f) t q) volume a b := by
  obtain ⟨C, hC, -, -, hCle, -⟩ := exists_bound_cutoffIntegrand hp hT hW hWc hdiam hbdd
  have hcont' : ∀ h ∈ T, ∀ s ∈ I, ∀ x ∈ U, x ∈ separatedSet cl →
      ContinuousAt (fun y => β h (s, y)) x := fun h hh s _ x hx hs =>
    (hcont h hh s x hx hs).comp (continuous_const.prodMk continuous_id).continuousAt
  set δs : ℕ → ℝ := fun n => 1 / (n + 1)
  have hδs : ∀ n, 0 < δs n := fun n => by positivity
  have hδ : Tendsto δs atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hδs⟩
  set g : ℕ → ℕ → ℝ → ℝ := fun n k t =>
    ∫ x, f.weight (δs n) (δs k) x * cutoffIntegrand hp hT cl β W t (δs k) x with hg
  have hgc : ∀ n k, Continuous (g n k) := fun n k => by
    have hsupp : tsupport (fun x => f.weight (δs n) (δs k) x * W x) ⊆ U :=
      (tsupport_mul_subset_right).trans hWU
    refine (continuous_integral_cutoffIntegrand hp hT ((f.continuous_weight _ _).mul hW)
      (HasCompactSupport.mul_left hWc) hsupp hcont (hδs k)).congr fun t => ?_
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp [cutoffIntegrand, mul_assoc])
  have hgle : ∀ n k, ∀ t ∈ I, |g n k t| ≤ C.toReal := fun n k t ht => by
    rw [← Real.norm_eq_abs, hg]
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hC ?_)
    refine (lintegral_mono fun x => ?_).trans (hCle (δs k) (hδs k) t ht)
    rw [ofReal_norm, enorm_mul]
    refine mul_le_of_le_one_left zero_le ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (f.weight_nonneg _ _ _)]
    exact ENNReal.ofReal_le_one.2 (f.weight_le_one _ _ _)
  set G : ℕ → ℝ → ℝ := fun n t =>
    ∫ q, f.limitWeight (δs n) q * f.faceDensity hp hT W (γ f) t q with hG
  have hG1 : ∀ n, ∀ t ∈ I, Tendsto (fun k => g n k t) atTop (𝓝 (G n t)) := fun n t ht =>
    (f.tendsto_integral_weight hp hT hU hW hWc hWU hcont' (hlim f hf) (hδs n) ht).comp hδ
  have hG2 : ∀ t ∈ I, Tendsto (fun n => G n t) atTop (𝓝 (∫ q, f.faceDensity hp hT W (γ f) t q)) := by
    intro t ht
    have hfi := integrable_faceDensity hp hT hU hW hWc hWU hdiam hcont hbdd hlim hf ht
    refine tendsto_integral_of_dominated_convergence (fun q => ‖f.faceDensity hp hT W (γ f) t q‖)
      (fun n => (f.continuous_limitWeight _).aestronglyMeasurable.mul hfi.1) hfi.norm
      (fun n => Eventually.of_forall fun q => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (f.limitWeight_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (f.limitWeight_le_one _ _)
    · filter_upwards [ae_cross_ne f] with q hq
      simpa using ((f.tendsto_limitWeight hq).comp hδ).mul_const (f.faceDensity hp hT W (γ f) t q)
  rw [intervalIntegrable_iff]
  have hmem : ∀ᵐ t ∂volume.restrict (Ι a b), t ∈ I := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact hab (uIoc_subset_uIcc ht)
  have hGm : ∀ n, AEStronglyMeasurable (G n) (volume.restrict (Ι a b)) := fun n =>
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hgc n k).aestronglyMeasurable)
      (hmem.mono (hG1 n))
  refine Integrable.mono' (integrableOn_const (C := C.toReal) measure_Ioc_lt_top.ne)
    (aestronglyMeasurable_of_tendsto_ae atTop hGm (hmem.mono hG2)) ?_
  filter_upwards [hmem] with t ht
  rw [Real.norm_eq_abs]
  refine le_of_tendsto (hG2 t ht).abs (Eventually.of_forall fun n => ?_)
  exact le_of_tendsto (hG1 n t ht).abs (Eventually.of_forall fun k => hgle n k t ht)

end Manifold3.KKT

end
