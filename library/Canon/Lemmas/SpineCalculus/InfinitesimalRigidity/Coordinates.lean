/-
Hyperbolic integrals in coordinates and the averaging kernel.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integrals in coordinates and a point-pair invariant

Integrals over hyperbolic space are integrals over the coordinate half-space with density
`1 / t³`.  The averaging kernel is a smooth function of the distance of two points, positive on
the diagonal and zero far from it; its integral in either variable does not depend on the other.

## Main definitions

* `SpineCalculus.InfinitesimalRigidity.pairKernel`: the kernel in coordinates.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- A hyperbolic Bochner integral is the coordinate integral with density `1 / t³`. -/
theorem integral_comp_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℂ × ℝ → E) :
    ∫ p : UpperHalfSpace, φ (coords p) =
      ∫ y in {y : ℂ × ℝ | 0 < y.2}, (1 / y.2 ^ 3) • φ y := by
  have hS : MeasurableSet {y : ℂ × ℝ | 0 < y.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have h : Measure.map coords (volume : Measure UpperHalfSpace) =
      ((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3)).restrict
        {y | 0 < y.2} := by
    ext s hs
    rw [Measure.map_apply measurableEmbedding_coords.measurable hs, volume_eq_withDensity,
      Measure.restrict_apply hs, image_preimage_eq_inter_range, range_coords]
  rw [← measurableEmbedding_coords.integral_map, h,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ hS]
  refine setIntegral_congr_fun hS fun y hy => ?_
  have hy' : 0 < y.2 := hy
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The integral over the points with coordinates in a set is the integral over the set with
density `1 / t³`. -/
theorem setIntegral_preimage_coords {S : Set (ℂ × ℝ)} (hS : MeasurableSet S)
    (hSU : S ⊆ {y | 0 < y.2}) (φ : ℂ × ℝ → ℝ) :
    ∫ p in coords ⁻¹' S, φ (coords p) = ∫ y in S, (1 / y.2 ^ 3) * φ y := by
  rw [← integral_indicator (measurableEmbedding_coords.measurable hS), ← integral_indicator hS,
    show (coords ⁻¹' S).indicator (fun p => φ (coords p)) = fun p => S.indicator φ (coords p) from
      funext fun p => by by_cases hp : coords p ∈ S <;> simp [hp],
    integral_comp_coords (S.indicator φ),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [indicator_of_notMem fun hm => hy (hSU hm)]]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ S <;> simp [hy]

/-- The derivative vanishes off a closed set outside which the map vanishes. -/
theorem fderiv_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ × ℝ → E} {K : Set (ℂ × ℝ)} (hK : IsClosed K) (h0 : ∀ y ∉ K, f y = 0) {y : ℂ × ℝ}
    (hy : y ∉ K) : fderiv ℝ f y = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h => hy
    (closure_minimal (fun z hz => of_not_not fun hzK => Function.mem_support.1 hz (h0 z hzK)) hK h)

/-- Lebesgue measure on the coordinate space is a Haar measure. -/
theorem isAddHaarMeasure_volume : Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℝ)) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℂ).prod (volume : Measure ℝ)))

/-- The cut-off function of the kernel. -/
def kernelBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The quantity `2 (cosh d - 1)` of two points in coordinates. -/
def pairQuad (o y : ℂ × ℝ) : ℝ :=
  (Complex.normSq (y.1 - o.1) + (y.2 - o.2) ^ 2) / (y.2 * o.2)

/-- The averaging kernel, zero off the half-space. -/
def pairKernel (o y : ℂ × ℝ) : ℝ :=
  if 0 < o.2 ∧ 0 < y.2 then kernelBump (pairQuad o y) else 0

/-- The box that contains the points near `o`. -/
def kernelBox (o : ℂ × ℝ) : Set (ℂ × ℝ) :=
  Metric.closedBall o.1 (3 * o.2) ×ˢ Icc (o.2 / 4) (4 * o.2)

/-- The box of a point is compact. -/
theorem isCompact_kernelBox (o : ℂ × ℝ) : IsCompact (kernelBox o) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

/-- The box of a point of the half-space lies in the half-space. -/
theorem kernelBox_subset {o : ℂ × ℝ} (ho : 0 < o.2) : kernelBox o ⊆ {y | 0 < y.2} :=
  fun y hy => lt_of_lt_of_le (by linarith : 0 < o.2 / 4) hy.2.1

/-- Near points lie in the box. -/
theorem mem_kernelBox {o y : ℂ × ℝ} (ho : 0 < o.2) (hy : 0 < y.2) (h : pairQuad o y ≤ 2) :
    y ∈ kernelBox o := by
  rw [pairQuad, div_le_iff₀ (mul_pos hy ho)] at h
  have h1 := Complex.normSq_nonneg (y.1 - o.1)
  have hup : y.2 ≤ 4 * o.2 := by nlinarith
  have hlo : o.2 / 4 ≤ y.2 := by nlinarith
  refine ⟨?_, hlo, hup⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← abs_norm, ← abs_of_pos (by linarith : 0 < 3 * o.2),
    ← sq_le_sq, ← Complex.normSq_eq_norm_sq]
  nlinarith

/-- The kernel vanishes off the box. -/
theorem pairKernel_eq_zero_of_notMem {o y : ℂ × ℝ} (h : y ∉ kernelBox o) :
    pairKernel o y = 0 := by
  unfold pairKernel
  split_ifs with hp
  · refine kernelBump.zero_of_le_dist ?_
    by_contra hlt
    rw [not_le] at hlt
    exact h (mem_kernelBox hp.1 hp.2 (le_trans (le_abs_self _)
      (by simpa [kernelBump] using hlt.le)))
  · rfl

/-- The kernel is symmetric. -/
theorem pairKernel_comm (o y : ℂ × ℝ) : pairKernel o y = pairKernel y o := by
  simp only [pairKernel, pairQuad, and_comm (a := 0 < o.2)]
  rw [show Complex.normSq (y.1 - o.1) = Complex.normSq (o.1 - y.1) by
    rw [← Complex.normSq_neg, neg_sub], sub_sq_comm, mul_comm y.2]

/-- The kernel is non-negative. -/
theorem pairKernel_nonneg (o y : ℂ × ℝ) : 0 ≤ pairKernel o y := by
  unfold pairKernel
  split_ifs
  exacts [kernelBump.nonneg, le_rfl]

/-- The kernel is one on the diagonal. -/
theorem pairKernel_self {o : ℂ × ℝ} (ho : 0 < o.2) : pairKernel o o = 1 := by
  rw [pairKernel, if_pos ⟨ho, ho⟩]
  exact kernelBump.one_of_mem_closedBall (by simp [pairQuad, kernelBump])

/-- The kernel is invariant under isometries. -/
theorem pairKernel_isometry (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p q : UpperHalfSpace) :
    pairKernel (coords (g p)) (coords (g q)) = pairKernel (coords p) (coords q) := by
  have key : ∀ a b : UpperHalfSpace,
      pairKernel (coords a) (coords b) = kernelBump (2 * (Real.cosh (dist b a) - 1)) := by
    intro a b
    rw [pairKernel, if_pos ⟨a.t_pos, b.t_pos⟩, cosh_dist, pairQuad]
    congr 1
    have := a.t_pos
    have := b.t_pos
    simp only [coords_fst, coords_snd]
    field_simp
    ring
  rw [key, key, g.dist_eq]

/-- The kernel is smooth in both variables on the half-space. -/
theorem contDiffOn_pairKernel :
    ContDiffOn ℝ ∞ (fun u : (ℂ × ℝ) × (ℂ × ℝ) => pairKernel u.1 u.2)
      {u | 0 < u.1.2 ∧ 0 < u.2.2} := by
  have hq : ContDiffOn ℝ ∞ (fun u : (ℂ × ℝ) × (ℂ × ℝ) => pairQuad u.1 u.2)
      {u | 0 < u.1.2 ∧ 0 < u.2.2} := by
    have hn : ContDiff ℝ ∞ fun u : (ℂ × ℝ) × (ℂ × ℝ) => Complex.normSq (u.2.1 - u.1.1) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_norm_sq ℝ).comp (by fun_prop)
    refine ContDiffOn.div (hn.add (by fun_prop)).contDiffOn (by fun_prop) fun u hu => ?_
    exact (mul_pos hu.2 hu.1).ne'
  exact (kernelBump.contDiff.comp_contDiffOn hq).congr fun u hu => if_pos hu

/-- In one variable the kernel is smooth with compact support in the half-space. -/
theorem contDiff_pairKernel {o : ℂ × ℝ} (ho : 0 < o.2) : ContDiff ℝ ∞ (pairKernel o) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ kernelBox o
  · have hy0 : 0 < y.2 := kernelBox_subset ho hy
    have h1 := contDiffOn_pairKernel.contDiffAt (x := (o, y)) (((isOpen_lt continuous_const
      (continuous_snd.comp continuous_fst)).inter (isOpen_lt continuous_const
      (continuous_snd.comp continuous_snd))).mem_nhds (⟨ho, hy0⟩ : 0 < (o, y).1.2 ∧ 0 < (o, y).2.2))
    exact h1.comp y (contDiffAt_const.prodMk contDiffAt_id)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isCompact_kernelBox o).isClosed.isOpen_compl.mem_nhds hy] with y' hy'
    exact pairKernel_eq_zero_of_notMem hy'

/-- The total mass of the kernel does not depend on the centre. -/
theorem integral_pairKernel_coords_eq (p q : UpperHalfSpace) :
    ∫ x : UpperHalfSpace, pairKernel (coords p) (coords x) =
      ∫ x : UpperHalfSpace, pairKernel (coords q) (coords x) := by
  obtain ⟨s, hs, b, h⟩ := exists_similarity_apply_eq p q
  rw [← (measurePreserving_similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b).integral_comp
    (similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b).toHomeomorph.measurableEmbedding
    (fun x => pairKernel (coords q) (coords x))]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    show _ = pairKernel (coords q) (coords (similarity _ s hs b x))
    rw [← h, pairKernel_isometry])

/-- The scaled gradient of the kernel is bounded. -/
theorem exists_bound_fderiv_pairKernel :
    ∃ C : ℝ, ∀ o y : ℂ × ℝ, 0 < o.2 → 0 < y.2 → ∀ i : Fin 3,
      |fderiv ℝ (pairKernel o) y (y.2 • (![(1, 0), (Complex.I, 0), (0, 1)] i : ℂ × ℝ))| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (kernelBump.contDiff (n := (1 : ℕ∞))).continuous_deriv (by simp)
    |>.bounded_above_of_compact_support kernelBump.hasCompactSupport.deriv
  refine ⟨C₀ * 80, fun o y ho hy i => ?_⟩
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  by_cases hmem : y ∈ kernelBox o
  swap
  · have : fderiv ℝ (pairKernel o) y = 0 := fderiv_eq_zero_of_notMem
      (isCompact_kernelBox o).isClosed (fun _ => pairKernel_eq_zero_of_notMem) hmem
    rw [this]
    simpa using mul_nonneg hC0 (by norm_num : (0 : ℝ) ≤ 80)
  obtain ⟨hz, hlo, hup⟩ := hmem
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  set e : ℂ × ℝ := ![(1, 0), (Complex.I, 0), (0, 1)] i with he
  set c : ℝ → ℂ × ℝ := fun s => y + s • (y.2 • e) with hc
  have hc0 : c 0 = y := by simp [hc]
  have hc' : HasDerivAt c (y.2 • e) 0 := by
    simpa [hc] using ((hasDerivAt_id (0 : ℝ)).smul_const (y.2 • e)).const_add y
  have h1 : HasDerivAt (fun s => (c s).1) (y.2 • e).1 0 :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
  have h2 : HasDerivAt (fun s => (c s).2) (y.2 • e).2 0 :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
  have hre : HasDerivAt (fun s => ((c s).1 - o.1).re) (y.2 • e).1.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.sub_const o.1)
  have him : HasDerivAt (fun s => ((c s).1 - o.1).im) (y.2 • e).1.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.sub_const o.1)
  have hq : HasDerivAt (fun s => pairQuad o (c s))
      ((2 * (y.1 - o.1).re * (y.2 • e).1.re + 2 * (y.1 - o.1).im * (y.2 • e).1.im +
        2 * (y.2 - o.2) * (y.2 • e).2) / (y.2 * o.2) -
        pairQuad o y * ((y.2 • e).2 / y.2)) 0 := by
    simp only [pairQuad, Complex.normSq_apply]
    refine ((((hre.fun_mul hre).fun_add (him.fun_mul him)).fun_add
      ((h2.sub_const o.2).fun_pow 2)).fun_div (h2.mul_const o.2)
        (by rw [hc0]; exact (mul_pos hy ho).ne')).congr_deriv ?_
    rw [hc0]
    field_simp
    ring
  have hev : (fun s => pairKernel o (c s)) =ᶠ[𝓝 0] fun s => kernelBump (pairQuad o (c s)) := by
    have hct : Continuous c := by fun_prop
    filter_upwards [((continuous_snd.comp hct).tendsto' 0 y.2 (by simp [hc0])).eventually
      (lt_mem_nhds hy)] with s hs
    exact if_pos ⟨ho, hs⟩
  have hk := ((((kernelBump.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
    ).differentiableAt).hasDerivAt.comp (0 : ℝ) hq).congr_of_eventuallyEq hev
  have hk' := ((contDiff_pairKernel ho).differentiable (by simp)
    |>.differentiableAt (x := y)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc' hc0.symm
  rw [hk'.unique hk, abs_mul]
  refine mul_le_mul (by simpa using hC₀ _) ?_ (abs_nonneg _) hC0
  have hre' := Complex.abs_re_le_norm (y.1 - o.1)
  have him' := Complex.abs_im_le_norm (y.1 - o.1)
  rw [abs_le] at hre' him'
  have hq0 : 0 ≤ pairQuad o y :=
    div_nonneg (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)) (mul_pos hy ho).le
  have hq1 : pairQuad o y * (y.2 * o.2) ≤ 18 * o.2 ^ 2 := by
    rw [pairQuad, div_mul_cancel₀ _ (mul_pos hy ho).ne', Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (y.1 - o.1)]
  have hq2 : pairQuad o y ≤ 72 :=
    le_of_mul_le_mul_right (hq1.trans (by nlinarith)) (mul_pos hy ho)
  have hcancel : ∀ A : ℝ, |A| ≤ 6 * o.2 → |A * y.2 / (y.2 * o.2)| ≤ 6 := fun A hA => by
    rw [show A * y.2 / (y.2 * o.2) = A / o.2 by field_simp, abs_div, abs_of_pos ho,
      div_le_iff₀ ho]
    exact hA
  have hc1 := hcancel (2 * (y.1 - o.1).re) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hc2 := hcancel (2 * (y.1 - o.1).im) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hc3 := hcancel (2 * (y.2 - o.2)) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [abs_le] at hc1 hc2 hc3 ⊢
  fin_cases i <;> simp [he] at hc1 hc2 hc3 ⊢ <;> constructor <;>
    nlinarith [div_self hy.ne']

end SpineCalculus.InfinitesimalRigidity

end
