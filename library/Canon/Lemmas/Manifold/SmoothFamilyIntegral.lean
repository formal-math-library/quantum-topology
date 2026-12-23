/-
Smooth families of functions on a compact manifold: uniform Lipschitz bounds and integrals.
-/
import Canon.Lemmas.Manifold.SmoothFamilyCurve
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Integrals of smooth families

A smooth family of functions on a compact manifold changes at most linearly with the parameter,
uniformly in the point.  Its integral against a fixed function has a derivative in the parameter,
which is Lipschitz with a constant that depends on the integral of the fixed function only.

## Main results

* `Manifold.exists_lipschitzOnWith_of_contMDiff`: the family is Lipschitz in the parameter.
* `Manifold.exists_norm_sub_le_of_contMDiff`: it changes at most linearly.
* `Manifold.contDiff_integral_dotProduct`: integrals are smooth.
* `Manifold.hasDerivAt_integral_dotProduct`: their derivative.
* `Manifold.exists_abs_integral_deriv_le`: the derivative is bounded and Lipschitz.
-/

open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

section Lipschitz

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {F : V → M → W}
  (hF : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞ fun p : V × M => F p.1 p.2) (t : V)
include hF

omit [IsManifold I ∞ M] in
/-- **A smooth family** is Lipschitz in the parameter near each value, with one constant. -/
theorem exists_lipschitzOnWith_of_contMDiff :
    ∃ C, ∃ U ∈ 𝓝 t, ∀ x, LipschitzOnWith C (F · x) U := by
  suffices h : ∃ C, ∃ U ∈ 𝓝 t, ∀ x ∈ (univ : Set M), LipschitzOnWith C (F · x) U by simpa using h
  refine isCompact_univ.induction_on
    (p := fun S : Set M => ∃ C, ∃ U ∈ 𝓝 t, ∀ x ∈ S, LipschitzOnWith C (F · x) U)
    ⟨0, univ, univ_mem, by simp⟩
    (fun S T hST ⟨C, U, hU, h⟩ => ⟨C, U, hU, fun x hx => h x (hST hx)⟩)
    (fun S T ⟨C, U, hU, h⟩ ⟨C', U', hU', h'⟩ => ⟨max C C', U ∩ U', inter_mem hU hU', ?_⟩)
    fun x _ => ?_
  · rintro x (hx | hx)
    · exact ((h x hx).weaken (le_max_left _ _)).mono inter_subset_left
    · exact ((h' x hx).weaken (le_max_right _ _)).mono inter_subset_right
  · let φ := extChartAt (𝓘(ℝ, V).prod I) (t, x)
    obtain ⟨K, U, hU, hK⟩ := ((contMDiffAt_iff.1 (hF (t, x))).2.of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith (𝓘(ℝ, V).prod I).convex_range
    have h0 : Tendsto φ (𝓝 (t, x)) (𝓝[range (𝓘(ℝ, V).prod I)] φ (t, x)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt (t, x)).tendsto,
        .of_forall fun p => ⟨chartAt _ (t, x) p, rfl⟩⟩
    have h1 : ∀ᶠ p in 𝓝 (t, x), φ p ∈ U ∧ p ∈ φ.source :=
      (h0.eventually_mem hU).and (extChartAt_source_mem_nhds (t, x))
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h1
    refine ⟨B, mem_nhdsWithin_of_mem_nhds hB, K, A, hA, fun y hy => .of_dist_le_mul ?_⟩
    intro s hs s' hs'
    have h2 := hAB (mk_mem_prod hs hy)
    have h3 := hAB (mk_mem_prod hs' hy)
    have h4 : dist (F (φ.symm (φ (s, y))).1 (φ.symm (φ (s, y))).2)
        (F (φ.symm (φ (s', y))).1 (φ.symm (φ (s', y))).2) ≤ K * dist (φ (s, y)) (φ (s', y)) :=
      hK.dist_le_mul _ h2.1 _ h3.1
    rw [φ.left_inv h2.2, φ.left_inv h3.2] at h4
    refine h4.trans_eq (congrArg _ ?_)
    show max (dist s s') (dist (extChartAt I x y) (extChartAt I x y)) = _
    simp

omit [IsManifold I ∞ M] in
/-- A smooth family changes at most linearly with the parameter. -/
theorem exists_norm_sub_le_of_contMDiff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 t, ∀ x, ‖F s x - F t x‖ ≤ C * ‖s - t‖ := by
  obtain ⟨C, U, hU, h⟩ := exists_lipschitzOnWith_of_contMDiff hF t
  exact ⟨C, C.2, mem_of_superset hU fun s hs x => (h x).norm_sub_le hs (mem_of_mem_nhds hU)⟩

end Lipschitz

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {ι : Type*} [Fintype ι]

omit [ChartedSpace H M] in
/-- The products of a continuous function with an integrable one. -/
theorem integrable_dotProduct {f g : M → ι → ℝ} (hg : Continuous g) (hf : Integrable f μ) :
    Integrable (fun x => g x ⬝ᵥ f x) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact integrable_finsetSum _ fun i _ => (hf.eval i).bdd_mul (by fun_prop)
    (ae_of_all _ fun x => (norm_le_pi_norm (g x) i).trans (hC x (mem_univ x)))

/-- The integral of the products with a fixed function. -/
private theorem exists_integral_dotProduct {f : M → ι → ℝ} (hf : Integrable f μ) :
    ∃ L : C(M, ι → ℝ) →L[ℝ] ℝ, (∀ g, L g = ∫ x, g x ⬝ᵥ f x ∂μ) ∧
      ∀ g, |L g| ≤ (∫ x, ∑ i, |f x i| ∂μ) * ‖g‖ := by
  have hgf (g : C(M, ι → ℝ)) := integrable_dotProduct g.continuous hf
  have hL (g : C(M, ι → ℝ)) : |∫ x, g x ⬝ᵥ f x ∂μ| ≤ (∫ x, ∑ i, |f x i| ∂μ) * ‖g‖ := by
    rw [← Real.norm_eq_abs, mul_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun i _ =>
      (hf.eval i).abs).const_mul _) (ae_of_all _ fun x => ?_)
    rw [Finset.mul_sum]
    exact norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
      ((norm_le_pi_norm (g x) i).trans (g.norm_coe_le_norm x)) (norm_nonneg _))
  exact ⟨LinearMap.mkContinuous
    { toFun g := ∫ x, g x ⬝ᵥ f x ∂μ
      map_add' g g' := by
        simp only [ContinuousMap.add_apply, add_dotProduct]
        exact integral_add (hgf g) (hgf g')
      map_smul' r g := by
        simp only [ContinuousMap.smul_apply, smul_dotProduct, smul_eq_mul, integral_const_mul,
          RingHom.id_apply] } (∫ x, ∑ i, |f x i| ∂μ) hL, fun _ => rfl, hL⟩

omit [MeasurableSpace M] [BorelSpace M] in
private theorem deriv_apply {c : ℝ → M → ι → ℝ} {G : ℝ → C(M, ι → ℝ)} (hG : ContDiff ℝ ∞ G)
    (hGc : ∀ s x, G s x = c s x) (s : ℝ) (x : M) : deriv G s x = deriv (fun s => c s x) s := by
  have h := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt s
    (hG.differentiable (by simp) s).hasDerivAt
  exact (h.congr_of_eventuallyEq (.of_forall fun s => (hGc s x).symm)).deriv.symm

variable {c : ℝ → M → ι → ℝ}
  (hc : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ι → ℝ) ∞ fun p : ℝ × M => c p.1 p.2)

include hc

/-- The integral of a smooth family against a fixed function is smooth. -/
theorem contDiff_integral_dotProduct {f : M → ι → ℝ} (hf : Integrable f μ) :
    ContDiff ℝ ∞ fun s => ∫ x, c s x ⬝ᵥ f x ∂μ := by
  obtain ⟨G, hG, hGc⟩ := exists_contDiff_of_contMDiff hc
  obtain ⟨L, hL, -⟩ := exists_integral_dotProduct hf
  simpa only [Function.comp_def, hL, hGc] using L.contDiff.comp hG

/-- **The derivative of the integral** of a smooth family against a fixed function. -/
theorem hasDerivAt_integral_dotProduct {f : M → ι → ℝ} (hf : Integrable f μ) (s : ℝ) :
    HasDerivAt (fun s => ∫ x, c s x ⬝ᵥ f x ∂μ) (∫ x, deriv (fun s => c s x) s ⬝ᵥ f x ∂μ) s := by
  obtain ⟨G, hG, hGc⟩ := exists_contDiff_of_contMDiff hc
  obtain ⟨L, hL, -⟩ := exists_integral_dotProduct hf
  refine ((L.hasFDerivAt.comp_hasDerivAt s (hG.differentiable (by simp) s).hasDerivAt).congr_deriv
    ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp only [hL, deriv_apply hG hGc]
  · simp only [Function.comp_apply, hL, hGc]

omit hc in
/-- The derivative of the integral of a smooth family. -/
theorem hasDerivAt_integral_of_contMDiff [IsFiniteMeasure μ] {g : ℝ → M → ℝ}
    (hg : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M => g p.1 p.2) (s : ℝ) :
    HasDerivAt (fun s => ∫ x, g s x ∂μ) (∫ x, deriv (fun s => g s x) s ∂μ) s := by
  have hd (x : M) : DifferentiableAt ℝ (fun s => g s x) s :=
    (contMDiff_iff_contDiff.1 (hg.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
      (by simp) s
  simpa [dotProduct, deriv_pi, hd] using hasDerivAt_integral_dotProduct (μ := μ)
    (c := fun s x (_ : Unit) => g s x) (contMDiff_pi_space.2 fun _ => hg) (integrable_const 1) s

/-- The derivative of the integral is bounded and Lipschitz, with a constant that depends on the
integral of the fixed function only. -/
theorem exists_abs_integral_deriv_le (t : ℝ) : ∃ ρ > 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : M → ι → ℝ, Integrable f μ → ∀ s ∈ Metric.ball t ρ,
      |∫ x, deriv (fun s => c s x) s ⬝ᵥ f x ∂μ| ≤ C * ∫ x, ∑ i, |f x i| ∂μ ∧
      ∀ s' ∈ Metric.ball t ρ,
        |∫ x, deriv (fun s => c s x) s ⬝ᵥ f x ∂μ - ∫ x, deriv (fun s => c s x) s' ⬝ᵥ f x ∂μ| ≤
          C * |s - s'| * ∫ x, ∑ i, |f x i| ∂μ := by
  obtain ⟨G, hG, hGc⟩ := exists_contDiff_of_contMDiff hc
  have hG' : ContDiff ℝ 1 (deriv G) := (hG.iterate_deriv 1).of_le (by simp)
  obtain ⟨K, U, hU, hK⟩ := hG'.contDiffAt (x := t).exists_lipschitzOnWith
  have hb : ∀ᶠ s in 𝓝 t, ‖deriv G s‖ < ‖deriv G t‖ + 1 :=
    hG'.continuous.norm.continuousAt.eventually_lt_const (lt_add_one _)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hb)
  refine ⟨ρ, hρ, K + (‖deriv G t‖ + 1), by positivity, fun f hf s hs => ?_⟩
  obtain ⟨L, hL, hL'⟩ := exists_integral_dotProduct hf
  have h0 : 0 ≤ ∫ x, ∑ i, |f x i| ∂μ := integral_nonneg fun x => by positivity
  simp only [← deriv_apply hG hGc, ← hL]
  refine ⟨(hL' _).trans ?_, fun s' hs' => ?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hρU hs).2.le.trans (le_add_of_nonneg_left K.2)) h0
  · rw [← map_sub, mul_comm (_ * _)]
    refine (hL' _).trans (mul_le_mul_of_nonneg_left ((hK.norm_sub_le (hρU hs).1 (hρU hs').1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _))) h0)

end Manifold
