/-
Green's formula on a closed Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.Coordinate.VolumeForm
import Canon.Lemmas.Riemannian.Global.Integral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Green's formula

* `Riemannian.Coord.setIntegral_pd_eq_zero`: a partial derivative of a function with compact
  support in an open set integrates to zero.
* `Riemannian.Global.integral_mul_lap`: `∫ f Δh = -∫ ⟨∇f, ∇h⟩` on a closed manifold.
* `Riemannian.Global.integral_lap_eq_zero`: `∫ Δh = 0`.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Coord

variable {n : ℕ} {U : Set (Space n)} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- A partial derivative of a function that is smooth on an open set `U` and vanishes outside a
compact subset of `U` integrates to zero over `U`. -/
theorem setIntegral_pd_eq_zero (hU : IsOpen U) {F : Space n → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {K : Set (Space n)} (hK : IsCompact K) (hKU : K ⊆ U) (hF0 : ∀ y ∈ U, y ∉ K → F y = 0)
    (i : Fin n) : ∫ y in U, pd i F y = 0 := by
  set F₀ : Space n → ℝ := U.indicator F
  have hzero : ∀ y ∉ K, F₀ y = 0 := fun y hy => by
    by_cases hyU : y ∈ U
    · rw [show F₀ y = F y from indicator_of_mem hyU F]
      exact hF0 y hyU hy
    · exact indicator_of_notMem hyU F
  have hloc : ∀ y ∈ U, F₀ =ᶠ[𝓝 y] F := fun y hy =>
    (hU.eventually_mem hy).mono fun z hz => indicator_of_mem hz F
  have hsm : ContDiff ℝ ∞ F₀ := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ U
    · exact (hF.contDiffAt (hU.mem_nhds hy)).congr_of_eventuallyEq (hloc y hy)
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((hK.isClosed.isOpen_compl.eventually_mem fun h => hy (hKU h)).mono fun z hz => hzero z hz)
  have hpd : (fun y => fderiv ℝ F₀ y (vec i)) = U.indicator (pd i F) := by
    funext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy, pd, (hloc y hy).fderiv_eq]
    · rw [indicator_of_notMem hy, Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ))
        ((hK.isClosed.isOpen_compl.eventually_mem fun h => hy (hKU h)).mono fun z hz => hzero z hz)]
      simp
  have hc : HasCompactSupport F₀ := HasCompactSupport.intro hK hzero
  have hi : Integrable F₀ := hsm.continuous.integrable_of_hasCompactSupport hc
  have hi' : Integrable fun y => fderiv ℝ F₀ y (vec i) := by
    refine ((hsm.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport ?_
    exact hc.fderiv_apply ℝ (vec i)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := F₀)
    (g := fun _ => (1 : ℝ)) (v := vec i) (by simpa using hi') (by simp) (by simpa using hi)
    (fun x _ => hsm.differentiable (by simp) x) (fun x _ => differentiableAt_const (1 : ℝ))
  simp only [fderiv_const_apply, zero_apply, mul_zero, integral_zero, mul_one, zero_eq_neg] at h
  rw [← integral_indicator hU.measurableSet, ← hpd]
  exact h

/-- Green's formula in coordinates for a function `f` with compact support. -/
theorem setIntegral_volDensity_mul_green (hg : IsMetricOn g U) {f h : Space n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U) {K : Set (Space n)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hf0 : ∀ y ∈ U, y ∉ K → f y = 0) :
    ∫ y in U, volDensity g y * (f y * lap g h y + gradInner g f h y) = 0 := by
  set W : Fin n → Space n → ℝ := fun i z => volDensity g z * ∑ j, ginv g i j z * pd j h z
  have hW : ∀ i, ContDiffOn ℝ ∞ (W i) U := fun i =>
    (contDiffOn_volDensity hg).mul (ContDiffOn.sum fun j _ =>
      (contDiffOn_ginv hg i j).mul (contDiffOn_pd hg.isOpen hh j))
  have hfW : ∀ i, ContDiffOn ℝ ∞ (fun z => f z * W i z) U := fun i => hf.mul (hW i)
  have hpoint : ∀ y ∈ U, volDensity g y * (f y * lap g h y + gradInner g f h y) =
      ∑ i, pd i (fun z => f z * W i z) y := by
    intro y hy
    rw [mul_add, mul_left_comm, lap_eq_div hg hh hy, gradInner, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_mul (differentiableAt_of_contDiffOn hg.isOpen hf hy)
      (differentiableAt_of_contDiffOn hg.isOpen (hW i) hy)]
    simp only [W, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [setIntegral_congr_fun hg.isOpen.measurableSet hpoint,
    integral_finsetSum _ fun i _ => ?_]
  · exact Finset.sum_eq_zero fun i _ =>
      setIntegral_pd_eq_zero hg.isOpen (hfW i) hK hKU (fun y hy hyK => by simp [hf0 y hy hyK]) i
  · refine IntegrableOn.of_forall_sdiff_eq_zero
      ((((contDiffOn_pd hg.isOpen (hfW i) i).continuousOn).mono hKU).integrableOn_compact hK)
      hg.isOpen.measurableSet fun y hy => ?_
    have h0 : (fun z => f z * W i z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      ((hg.isOpen.inter hK.isClosed.isOpen_compl).eventually_mem hy).mono fun z hz => by
        simp [hf0 z hz.1 hz.2]
    rw [pd_congr h0, pd_const]

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The inner product of differentials at a point where the first function vanishes nearby is
zero. -/
theorem gradInner_eq_zero_of_notMem_tsupport {f : M → ℝ} (h : M → ℝ) {x : M}
    (hx : x ∉ tsupport f) : gradInner g f h x = 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hl : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hev : ∀ᶠ z in 𝓝 (c.symm (chartPt x)), f z = 0 := by
    rw [hl]
    exact notMem_tsupport_iff_eventuallyEq.1 hx
  have h0 : f ∘ c.symm =ᶠ[𝓝 (chartPt x)] fun _ => (0 : ℝ) :=
    (c.symm.continuousAt (c.map_source (mem_chart_source _ x))).eventually hev
  rw [gradInner, Coord.gradInner]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [Coord.pd_congr h0, Coord.pd_const, zero_mul, mul_zero]

/-- The inner product of differentials is additive in the first function. -/
theorem gradInner_finsetSum_left {ι : Type*} (s : Finset ι) {F : ι → M → ℝ}
    (hF : ∀ c ∈ s, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F c)) (h : M → ℝ) (x : M) :
    gradInner g (fun z => ∑ c ∈ s, F c z) h x = ∑ c ∈ s, gradInner g (F c) h x := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hd : ∀ c ∈ s, DifferentiableAt ℝ (F c ∘ e.symm) (chartPt x) := fun c hc =>
    (contDiffAt_comp_symm le_rfl (chart_mem_atlas _ x) (mem_chart_source _ x)
      ((hF c hc) x)).differentiableAt (by simp)
  simp only [gradInner, Coord.gradInner]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Coord.pd_sum (F := fun c => F c ∘ e.symm) s hd]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **Green's formula** on a closed manifold: `∫ f Δh = -∫ ⟨∇f, ∇h⟩`. -/
theorem integral_mul_lap {f h : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) :
    ∫ x, f x * lap g h x ∂(Riemannian.volumeMeasure g) =
      -∫ x, gradInner g f h x ∂(Riemannian.volumeMeasure g) := by
  obtain ⟨t, χ, hχ, hone⟩ := exists_chartCutoffs (n := n) (M := M)
  set F : M → M → ℝ := fun c z => χ c z * f z
  have hF : ∀ c ∈ t, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F c) := fun c hc => (hχ c hc).1.smul hf
  set P : M → M → ℝ := fun c z => F c z * lap g h z + gradInner g (F c) h z
  have hPc : ∀ c ∈ t, Continuous (P c) := fun c hc =>
    ((hF c hc).continuous.mul (contMDiff_lap g hh).continuous).add
      (contMDiff_gradInner g (hF c hc) hh).continuous
  have hsum : ∀ z, f z * lap g h z + gradInner g f h z = ∑ c ∈ t, P c z := fun z => by
    have h1 : (fun w => ∑ c ∈ t, F c w) = f := funext fun w => by
      simp only [F, ← Finset.sum_mul, hone, one_mul]
    conv_lhs => rw [← h1]
    rw [gradInner_finsetSum_left g t hF, Finset.sum_mul, ← Finset.sum_add_distrib]
  have hlocal : ∀ c ∈ t, ∫ z, P c z ∂(Riemannian.volumeMeasure g) = 0 := by
    intro c hc
    set e := chartAt (EuclideanSpace ℝ (Fin n)) c
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) c
    have hFs : tsupport (F c) ⊆ tsupport (χ c) := tsupport_mul_subset_left
    have hsupp : tsupport (F c) ⊆ e.source := hFs.trans (hχ c hc).2.2
    rw [integral_eq_setIntegral_chart g he (hPc c hc) fun z hz => ?_]
    · rw [setIntegral_congr_fun e.open_target.measurableSet
        (g := fun y => Coord.volDensity (chartMetric g.inner e) y *
          ((F c ∘ e.symm) y * Coord.lap (chartMetric g.inner e) (h ∘ e.symm) y +
            Coord.gradInner (chartMetric g.inner e) (F c ∘ e.symm) (h ∘ e.symm) y))
        fun y hy => ?_]
      · refine Coord.setIntegral_volDensity_mul_green (isMetricOn_chartMetric g he)
          (contDiffOn_comp_symm he (hF c hc)) (contDiffOn_comp_symm he hh)
          ((isClosed_tsupport (F c)).isCompact.image_of_continuousOn (e.continuousOn.mono hsupp))
          (by rintro _ ⟨z, hz, rfl⟩; exact e.map_source (hsupp hz)) fun y hy hyK => ?_
        by_contra hne
        exact hyK ⟨e.symm y, subset_tsupport _ hne, e.right_inv hy⟩
      · have hx := e.map_target hy
        simp only [P, Function.comp_apply]
        rw [lap_eq g he hx ((hh _).of_le (WithTop.coe_le_coe.2 le_top)),
          gradInner_eq g he hx (((hF c hc) _).of_le (WithTop.coe_le_coe.2 le_top))
            ((hh _).of_le (WithTop.coe_le_coe.2 le_top)), e.right_inv hy]
    · by_contra hzs
      have hz' : z ∉ tsupport (F c) := fun h' => hzs (hsupp h')
      exact hz (by simp [P, image_eq_zero_of_notMem_tsupport hz',
        gradInner_eq_zero_of_notMem_tsupport g h hz'])
  have h0 : ∫ z, (f z * lap g h z + gradInner g f h z) ∂(Riemannian.volumeMeasure g) = 0 := by
    simp only [hsum]
    rw [integral_finsetSum _ fun c hc => integrable_of_continuous g (hPc c hc)]
    exact Finset.sum_eq_zero hlocal
  rw [integral_add (f := fun z => f z * lap g h z) (g := fun z => gradInner g f h z)
    (integrable_of_continuous g (hf.continuous.mul (contMDiff_lap g hh).continuous))
    (integrable_of_continuous g (contMDiff_gradInner g hf hh).continuous)] at h0
  linarith

/-- The Laplacian of a smooth function on a closed manifold integrates to zero. -/
theorem integral_lap_eq_zero {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∫ x, lap g f x ∂(Riemannian.volumeMeasure g) = 0 := by
  have h := integral_mul_lap g (f := fun _ => (1 : ℝ)) contMDiff_const hf
  simpa [gradInner, Coord.gradInner, Function.comp_def, Coord.pd_const] using h

end Global

end Riemannian
