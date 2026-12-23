/-
Smooth functions are dense in `L²_1` on a manifold with a frame, in compact support.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Reading
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Density of smooth functions in `L²_1`

On a manifold with a smooth frame a square integrable function which, with its square integrable
weak derivatives along the frame, vanishes outside a compact set is the limit in square mean of
compactly supported smooth functions whose derivatives along the frame tend to the weak
derivatives in square mean: cut the function off in charts, mollify the readings and carry them
back.  On a closed manifold every function qualifies.

## Main results

* `Manifold.SobolevEmbedding.exists_seq_contMDiff_tendsto_of_compact`: the approximation.
* `Manifold.SobolevEmbedding.exists_seq_contMDiff_tendsto`: the case of a closed manifold.
-/

open MeasureTheory Set Module Function Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [IsManifold I ∞ M] [Fintype ι] in
/-- A sequence squeezed by a multiple of one that tends to zero tends to zero. -/
theorem tendsto_zero_of_le_mul {a b : ℕ → ℝ≥0∞} {C : ℝ≥0} (h : ∀ n, a n ≤ C * b n)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have h0 : Tendsto (fun n => (C : ℝ≥0∞) * b n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hb (Or.inr ENNReal.coe_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => zero_le) h

/-- The approximation of a function cut off in a chart. -/
theorem exists_seq_cutoff_tendsto [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (chartAt H x₀).source) {f : M → ℝ} {g : ι → M → ℝ}
    (hf : MemLp f 2 (frameVolume e)) (hg : ∀ i, MemLp (g i) 2 (frameVolume e))
    (hfg : ∀ i, IsWeakFrameDeriv he i f (g i)) :
    ∃ w : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      Tendsto (fun n => eLpNorm (fun x => w n x - χ x * f x) 2 (frameVolume e)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => frameDeriv e i (w n) x - cutoffDeriv e χ f g i x) 2
        (frameVolume e)) atTop (𝓝 0) := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := (finBasis ℝ E).addHaar
  set b := finBasis ℝ E
  set T := (extChartAt I x₀).target
  have hTo : IsOpen T := isOpen_extChartAt_target_of_boundaryless x₀
  have hχs' : tsupport χ ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  set K := extChartAt I x₀ '' tsupport χ
  have hK : IsCompact K :=
    hχc.isCompact.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hχs')
  have hKT : K ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I x₀).map_source (hχs' hx)
  choose c C hc hcv hC using fun j => exists_reading he x₀ hχ hχc hχs (b j)
  set W := chartExtend I x₀ fun x => χ x * f x
  set G : Fin (finrank ℝ E) → E → ℝ :=
    fun j y => ∑ k, c j k y * chartExtend I x₀ (cutoffDeriv e χ f g k) y with hGdef
  have hW0 : ∀ y ∉ K, W y = 0 := fun y hy =>
    chartExtend_eq_zero x₀ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hy
  have hG0 : ∀ j, ∀ y ∉ K, G j y = 0 := fun j y hy => Finset.sum_eq_zero fun k _ => by
    rw [chartExtend_eq_zero x₀ (fun x hx => cutoffDeriv_eq_zero χ f g k hx) hy, mul_zero]
  have hWm : MemLp W 2 μ := by
    obtain ⟨_, _, -, -, h'⟩ := exists_reading he x₀ hχ hχc hχs (0 : E)
    exact (h' f g hf hg hfg).1
  obtain ⟨u, hu, hu2, hdu⟩ := exists_seq_contDiff_tendsto (μ := μ) (fun j => b j) hWm hW0
    (fun j => (hC j f g hf hg hfg).2.1) fun j => (hC j f g hf hg hfg).2.2.2
  -- the cut off approximations
  obtain ⟨θ, hθ, hθc, hθT, -, U, hU, hKU, hθU⟩ := DiracSystem.exists_cutoff hK hTo hKT
  set h : ℕ → E → ℝ := fun n y => θ y * u n y with hh
  have hhs : ∀ n, ContDiff ℝ ∞ (h n) := fun n => hθ.mul (hu n).1
  have hθW : ∀ y, θ y * W y = W y := fun y => by
    by_cases hy : y ∈ K
    · rw [hθU y (hKU hy), one_mul]
    · simp [hW0 y hy]
  have hθG : ∀ j y, θ y * G j y = G j y := fun j y => by
    by_cases hy : y ∈ K
    · rw [hθU y (hKU hy), one_mul]
    · simp [hG0 j y hy]
  have hdθ : ∀ j y, fderiv ℝ θ y (b j) * W y = 0 := fun j y => by
    by_cases hy : y ∈ K
    · have h1 : θ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [hU.mem_nhds (hKU hy)] with z hz using hθU z hz
      simp [h1.fderiv_eq]
    · simp [hW0 y hy]
  obtain ⟨Cθ, hCθ⟩ := exists_eLpNorm_mul_le μ hθ.continuous hθc 2
  choose Cd hCd using fun j => exists_eLpNorm_mul_le μ
    ((hθ.continuous_fderiv (by simp)).clm_apply continuous_const (g := fun _ => b j))
    (hθc.fderiv_apply (𝕜 := ℝ) (b j)) 2
  have hh2 : Tendsto (fun n => eLpNorm (h n - W) 2 μ) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_mul (C := Cθ) (fun n => ?_) hu2
    refine le_of_eq_of_le (congrArg (fun q => eLpNorm q 2 μ) (funext fun y => ?_))
      (hCθ _ (((hu n).1.continuous.aestronglyMeasurable.sub hWm.1))).2
    simp only [hh, Pi.sub_apply, mul_sub, hθW]
  have hdh : ∀ j, Tendsto (fun n => eLpNorm ((fun y => fderiv ℝ (h n) y (b j)) - G j) 2 μ) atTop
      (𝓝 0) := by
    intro j
    have hlim : Tendsto (fun n => (Cθ : ℝ≥0∞) *
        eLpNorm ((fun y => fderiv ℝ (u n) y (b j)) - G j) 2 μ +
          Cd j * eLpNorm (u n - W) 2 μ) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul (hdu j) (Or.inr ENNReal.coe_ne_top)).add
        (ENNReal.Tendsto.const_mul hu2 (Or.inr ENNReal.coe_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
      fun n => ?_
    have hm1 : AEStronglyMeasurable ((fun y => fderiv ℝ (u n) y (b j)) - G j) μ :=
      ((((hu n).1.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable).sub (hC j f g hf hg hfg).2.1.1
    have hm2 : AEStronglyMeasurable (u n - W) μ :=
      (hu n).1.continuous.aestronglyMeasurable.sub hWm.1
    refine le_trans ?_ (add_le_add (hCθ _ hm1).2 (hCd j _ hm2).2)
    refine le_of_eq_of_le ?_ (eLpNorm_add_le (hCθ _ hm1).1 (hCd j _ hm2).1 one_le_two)
    congr 1
    funext y
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hh, fderiv_fun_mul ((hθ.differentiable (by simp)) y) (((hu n).1.differentiable (by simp)) y)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination hdθ j y + hθG j y
  -- carried back to the manifold
  choose w hw hwc hws hwh using fun n => exists_test_function (I := I) x₀ (hhs n) hθc.mul_right
    ((tsupport_mul_subset_left).trans hθT)
  set S := (extChartAt I x₀).symm '' tsupport θ
  have hS : IsCompact S :=
    hθc.isCompact.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hθT)
  have hSsub' : S ⊆ (extChartAt I x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt I x₀).map_target (hθT hy)
  have hχS : tsupport χ ⊆ S := fun x hx => ⟨extChartAt I x₀ x, subset_tsupport θ (by
    rw [Function.mem_support, hθU _ (hKU (mem_image_of_mem _ hx))]; exact one_ne_zero),
    (extChartAt I x₀).left_inv (hχs' hx)⟩
  have hwS : ∀ n, tsupport (w n) ⊆ S := fun n => by
    refine closure_minimal (fun x hx => ?_) hS.isClosed
    have hxs := hws n (subset_tsupport _ hx)
    refine ⟨extChartAt I x₀ x, subset_tsupport θ fun h0 => hx ?_, (extChartAt I x₀).left_inv hxs⟩
    have h1 := hwh n _ ((extChartAt I x₀).map_source hxs)
    rw [(extChartAt I x₀).left_inv hxs] at h1
    rw [h1]
    simp only [hh]
    rw [h0, zero_mul]
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hS
    (by rwa [← extChartAt_source I]) (p := 2) ENNReal.ofNat_ne_top
  refine ⟨w, hw, hwc, tendsto_zero_of_le_mul (C := C₁) (fun n => ?_) hh2, fun i => ?_⟩
  · obtain ⟨-, -, h2⟩ := hC₁ (fun x => w n x - χ x * f x)
      ((hw n).continuous.aestronglyMeasurable.sub (hχ.continuous.aestronglyMeasurable.mul hf.1))
      fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hwS n h'),
          image_eq_zero_of_notMem_tsupport fun h' => hx (hχS h'), zero_mul, sub_zero]
    refine h2.trans (le_of_eq ?_)
    congr 2
    funext y
    by_cases hy : y ∈ T
    · simp only [chartExtend_apply x₀ _ hy, Pi.sub_apply, hwh n y hy]
      rw [show W y = _ from chartExtend_apply x₀ _ hy]
    · rw [show chartExtend I x₀ _ y = (0 : ℝ) from
          indicator_of_notMem hy _, Pi.sub_apply,
        hW0 y fun hK' => hy (hKT hK')]
      simp [hh, image_eq_zero_of_notMem_tsupport fun h' => hy (hθT h')]
  · obtain ⟨θ₂, hθ₂, hθ₂c, hθ₂T, -, U₂, -, hKU₂, hθ₂U⟩ :=
      DiracSystem.exists_cutoff hθc.isCompact hTo hθT
    set a : Fin (finrank ℝ E) → E → ℝ :=
      fun j y => θ₂ y • b.coord j (chartVectorField (e i) x₀ y) with ha
    have has : ∀ j, ContDiff ℝ ∞ (a j) := fun j =>
      DiracSystem.contDiff_smul_of_contDiffOn hTo hθ₂ hθ₂T
        ((b.coord j).toContinuousLinearMap.contDiff.comp_contDiffOn
          (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he i) x₀))
    choose Ca hCa using fun j => exists_eLpNorm_mul_le μ (has j).continuous hθ₂c.smul_right 2
    have hlim : Tendsto (fun n => (C₁ : ℝ≥0∞) * ∑ j, Ca j *
        eLpNorm ((fun y => fderiv ℝ (h n) y (b j)) - G j) 2 μ) atTop (𝓝 0) := by
      have : Tendsto (fun n => ∑ j, (Ca j : ℝ≥0∞) *
          eLpNorm ((fun y => fderiv ℝ (h n) y (b j)) - G j) 2 μ) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun j _ =>
          ENNReal.Tendsto.const_mul (hdh j) (Or.inr (ENNReal.coe_ne_top (r := Ca j)))
      simpa using ENNReal.Tendsto.const_mul this (Or.inr (ENNReal.coe_ne_top (r := C₁)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
      fun n => ?_
    have hdm : ∀ j, AEStronglyMeasurable ((fun y => fderiv ℝ (h n) y (b j)) - G j) μ := fun j =>
      ((((hhs n).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable).sub (hC j f g hf hg hfg).2.1.1
    have hm : AEStronglyMeasurable (fun x => frameDeriv e i (w n) x - cutoffDeriv e χ f g i x)
        (frameVolume e) :=
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hw n)
        (by simp)).aestronglyMeasurable.sub
        ((hχ.continuous.aestronglyMeasurable.mul (hg i).1).add
          ((continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hχ
            (by simp)).aestronglyMeasurable.mul hf.1))
    have hz : ∀ x ∉ S, frameDeriv e i (w n) x - cutoffDeriv e χ f g i x = 0 := fun x hx => by
      rw [frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hx (hwS n h'),
        cutoffDeriv_eq_zero χ f g i fun h' => hx (hχS h'), sub_zero]
    obtain ⟨-, -, h2⟩ := hC₁ _ hm hz
    refine h2.trans (mul_le_mul' le_rfl ?_)
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => (hCa j _ (hdm j)).2)
    refine le_of_eq_of_le ?_ (eLpNorm_sum_le (fun j _ => (hCa j _ (hdm j)).1) one_le_two)
    congr 1
    funext y
    simp only [Finset.sum_apply, Pi.sub_apply]
    by_cases hy : y ∈ tsupport θ
    · have hyT := hθT hy
      have ha1 : ∀ j, a j y = b.coord j (chartVectorField (e i) x₀ y) := fun j => by
        simp [ha, hθ₂U y (hKU₂ hy)]
      have hd : frameDeriv e i (w n) ((extChartAt I x₀).symm y) =
          ∑ j, a j y * fderiv ℝ (h n) y (b j) := by
        have hev : w n ∘ (extChartAt I x₀).symm =ᶠ[𝓝 y] h n := by
          filter_upwards [hTo.mem_nhds hyT] with z hz' using hwh n z hz'
        have h1 := fderiv_comp_extChartAt_symm_chartVectorField (V := ℝ) (e i) x₀ hyT
          ((hw n).mdifferentiableAt (x := (extChartAt I x₀).symm y) (by simp))
        rw [hev.fderiv_eq] at h1
        refine Eq.trans (show frameDeriv e i (w n) _ = _ from h1.symm) ?_
        conv_lhs => rw [← b.sum_repr (chartVectorField (e i) x₀ y)]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, ha1, Basis.coord_apply]
      have hG : chartExtend I x₀ (cutoffDeriv e χ f g i) y = ∑ j, a j y * G j y := by
        by_cases hyK : y ∈ K
        · obtain ⟨B, hB, -⟩ := exists_basis_chartVectorField he x₀ hyT
          have hδ : ∀ k, ∑ j, a j y * c j k y = if i = k then 1 else 0 := by
            intro k
            have h1 : chartVectorField (e i) x₀ y =
                ∑ j, a j y • ∑ l, c j l y • chartVectorField (e l) x₀ y := by
              simp only [hcv _ y hyK, ha1, Basis.coord_apply, b.sum_repr]
            have h2 := congrArg (B.coord k) h1
            simp only [← hB, map_sum, map_smul, Basis.coord_apply, B.repr_self,
              Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
            exact h2.symm
          simp only [hGdef, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [← mul_assoc, ← Finset.sum_mul, hδ, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, if_true]
        · rw [chartExtend_eq_zero x₀ (fun x hx => cutoffDeriv_eq_zero χ f g i hx) hyK]
          simp [hG0 _ y hyK]
      rw [chartExtend_apply x₀ _ hyT] at hG ⊢
      simp only [mul_sub, Finset.sum_sub_distrib, hd, hG]
    · have hyK : y ∉ K := fun hK' => hy (subset_tsupport θ (by
        rw [Function.mem_support, hθU _ (hKU hK')]; exact one_ne_zero))
      have h0 : h n =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz'
        simp [hh, hz']
      rw [chartExtend_eq_zero x₀ (S := S) hz fun h' => by
        obtain ⟨_, ⟨z, hz', rfl⟩, rfl⟩ := h'
        exact hy (by rwa [(extChartAt I x₀).right_inv (hθT hz')])]
      simp [h0.fderiv_eq, hG0 _ y hyK]

variable [T2Space M] [SigmaCompactSpace M] {K : Set M}

/-- The approximation for real functions. -/
theorem exists_seq_contMDiff_tendsto_real (he : IsLocalFrameOn I E ∞ e univ) (hK : IsCompact K)
    {f : M → ℝ} {g : ι → M → ℝ} (hf : MemLp f 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (hfg : ∀ i, IsWeakFrameDeriv he i f (g i))
    (hf0 : ∀ x ∉ K, f x = 0) (hg0 : ∀ i, ∀ x ∉ K, g i x = 0) :
    ∃ w : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      Tendsto (fun n => eLpNorm (w n - f) 2 (frameVolume e)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (frameDeriv e i (w n) - g i) 2 (frameVolume e)) atTop
        (𝓝 0) := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ1, hθ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hθc : HasCompactSupport θ := HasCompactSupport.intro hL hθ0
  have hθK : ∀ x ∈ K, (θ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
    hθ1.filter_mono (nhds_le_nhdsSet hx)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (I := I) (M := M) isClosed_univ
  have hfin : {c | (support (ρ c) ∩ L).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hL
  set χ : ↥(univ : Set M) → M → ℝ := fun c x => ρ c x * θ x
  have hχ : ∀ c, ContMDiff I 𝓘(ℝ) ∞ (χ c) := fun c => (ρ c).contMDiff.mul θ.contMDiff
  have hone : (fun x => ∑ c ∈ hfin.toFinset, χ c x) = θ := funext fun x => by
    by_cases hx : x ∈ L
    · rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact ⟨x, hc, hx⟩, ρ.sum_eq_one (mem_univ x), one_mul]
    · simp [χ, hθ0 x hx]
  have hθf : ∀ x, θ x * f x = f x := fun x => by
    by_cases hx : x ∈ K
    · rw [(hθK x hx).self_of_nhds, one_mul]
    · rw [hf0 x hx, mul_zero]
  choose w hw hwc hw2 hdw using fun c : (univ : Set M) =>
    exists_seq_cutoff_tendsto he (c : M) (hχ c) hθc.mul_left
      ((tsupport_mul_subset_left).trans (hρ c)) hf hg hfg
  have hei : ∀ i, Continuous fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
  refine ⟨fun n x => ∑ c ∈ hfin.toFinset, w c n x, fun n => ContMDiff.sum fun c _ => hw c n,
    fun n => HasCompactSupport.intro (hfin.toFinset.isCompact_biUnion fun c _ => (hwc c n).isCompact)
      fun x hx => Finset.sum_eq_zero fun c hc => image_eq_zero_of_notMem_tsupport fun h =>
        hx (mem_biUnion hc h), ?_, fun i => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ∑ c ∈ hfin.toFinset,
        eLpNorm (fun x => w c n x - χ c x * f x) 2 (frameVolume e))
      (by simpa using tendsto_finsetSum hfin.toFinset fun c _ => hw2 c) (fun n => zero_le)
      fun n => ?_
    refine le_of_eq_of_le ?_ (eLpNorm_sum_le (fun c _ =>
      (hw c n).continuous.aestronglyMeasurable.sub
        ((hχ c).continuous.aestronglyMeasurable.mul hf.1)) one_le_two)
    congr 1
    funext x
    rw [Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, congrFun hone x, hθf]
    rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ∑ c ∈ hfin.toFinset,
        eLpNorm (fun x => frameDeriv e i (w c n) x - cutoffDeriv e (χ c) f g i x) 2
          (frameVolume e))
      (by simpa using tendsto_finsetSum hfin.toFinset fun c _ => hdw c i) (fun n => zero_le)
      fun n => ?_
    refine le_of_eq_of_le ?_ (eLpNorm_sum_le (fun c _ =>
      (continuous_frameDeriv (hei i) (hw c n) (by simp)).aestronglyMeasurable.sub
        (((hχ c).continuous.aestronglyMeasurable.mul (hg i).1).add
          ((continuous_frameDeriv (hei i) (hχ c) (by simp)).aestronglyMeasurable.mul
            hf.1))) one_le_two)
    congr 1
    funext x
    simp only [Finset.sum_apply, Finset.sum_sub_distrib, Pi.sub_apply, cutoffDeriv,
      Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [frameDeriv_finsetSum e i hfin.toFinset fun c _ => (hw c n).mdifferentiableAt (by simp),
      ← frameDeriv_finsetSum e i hfin.toFinset fun c _ => (hχ c).mdifferentiableAt (by simp),
      congrFun hone x, hone]
    by_cases hx : x ∈ K
    · have h0 : frameDeriv e i θ x = 0 := by
        unfold frameDeriv
        rw [(hθK x hx).mfderiv_eq, mfderiv_const]
        rfl
      rw [h0, (hθK x hx).self_of_nhds, one_mul, zero_mul, add_zero]
    · rw [hf0 x hx, hg0 i x hx, mul_zero, mul_zero, add_zero]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Density of smooth functions in `L²_1`.**  On a manifold with a frame a square integrable
function with values in a finite-dimensional space which, with its square integrable weak
derivatives, vanishes outside a compact set is approximated, with these derivatives, by compactly
supported smooth functions in square mean. -/
theorem exists_seq_contMDiff_tendsto_of_compact (he : IsLocalFrameOn I E ∞ e univ)
    (hK : IsCompact K) {f : M → V} {g : ι → M → V} (hf : MemLp f 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (hfg : ∀ i, IsWeakFrameDeriv he i f (g i))
    (hf0 : ∀ x ∉ K, f x = 0) (hg0 : ∀ i, ∀ x ∉ K, g i x = 0) :
    ∃ w : ℕ → M → V, (∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      Tendsto (fun n => eLpNorm (w n - f) 2 (frameVolume e)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (frameDeriv e i (w n) - g i) 2 (frameVolume e)) atTop
        (𝓝 0) := by
  classical
  set b := finBasis ℝ V
  set L : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun k => (b.coord k).toContinuousLinearMap
  choose w hw hwc hw2 hdw using fun k => exists_seq_contMDiff_tendsto_real he hK
    ((L k).comp_memLp' hf) (fun i => (L k).comp_memLp' (hg i)) (fun i => (hfg i).clm_comp (L k))
    (fun x hx => by simp [hf0 x hx]) fun i x hx => by simp [hg0 i x hx]
  have hei : ∀ i, Continuous fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
  have hrepr : ∀ v : V, v = ∑ k, L k v • b k := fun v => by simp [L, b.sum_repr]
  have hbound : ∀ {p : Fin (finrank ℝ V) → M → ℝ}, (∀ k, AEStronglyMeasurable (p k) (frameVolume e)) →
      eLpNorm (fun x => ∑ k, p k x • b k) 2 (frameVolume e) ≤
        ∑ k, (‖b k‖₊ : ℝ≥0∞) * eLpNorm (p k) 2 (frameVolume e) := by
    intro p hp
    refine le_trans (le_of_eq_of_le ?_ (eLpNorm_sum_le (f := fun k x => p k x • b k)
      (fun k _ => (hp k).smul_const _) one_le_two)) (Finset.sum_le_sum fun k _ => ?_)
    · congr 1
      funext x
      simp
    · exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        (ae_of_all _ fun x => by rw [nnnorm_smul, mul_comm]) _
  refine ⟨fun n x => ∑ k, w k n x • b k, fun n => ContMDiff.sum fun k _ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (b k)).contMDiff.comp (hw k n),
    fun n => HasCompactSupport.intro (isCompact_iUnion fun k => (hwc k n).isCompact) fun x hx =>
      Finset.sum_eq_zero fun k _ => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion_of_mem k h), zero_smul],
    ?_, fun i => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ∑ k, (‖b k‖₊ : ℝ≥0∞) *
        eLpNorm (w k n - fun x => L k (f x)) 2 (frameVolume e))
      (by simpa [Function.comp_def] using tendsto_finsetSum Finset.univ fun k _ =>
        ENNReal.Tendsto.const_mul (hw2 k) (Or.inr (ENNReal.coe_ne_top (r := ‖b k‖₊))))
      (fun n => zero_le) fun n => ?_
    refine le_of_eq_of_le ?_ (hbound fun k => (hw k n).continuous.aestronglyMeasurable.sub
      ((L k).continuous.comp_aestronglyMeasurable hf.1))
    congr 1
    funext x
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [← hrepr]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ∑ k, (‖b k‖₊ : ℝ≥0∞) *
        eLpNorm (frameDeriv e i (w k n) - fun x => L k (g i x)) 2 (frameVolume e))
      (by simpa [Function.comp_def] using tendsto_finsetSum Finset.univ fun k _ =>
        ENNReal.Tendsto.const_mul (hdw k i) (Or.inr (ENNReal.coe_ne_top (r := ‖b k‖₊))))
      (fun n => zero_le) fun n => ?_
    refine le_of_eq_of_le ?_ (hbound fun k =>
      (continuous_frameDeriv (hei i) (hw k n) (by simp)).aestronglyMeasurable.sub
        ((L k).continuous.comp_aestronglyMeasurable (hg i).1))
    congr 1
    funext x
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [← hrepr, frameDeriv_finsetSum (f := fun k x => w k n x • b k) e i Finset.univ fun k _ =>
      (((ContinuousLinearMap.toSpanSingleton ℝ (b k)).contMDiff).comp
        (hw k n)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := mfderiv_comp x
      ((ContinuousLinearMap.toSpanSingleton ℝ (b k)).hasMFDerivAt.mdifferentiableAt)
      ((hw k n).mdifferentiableAt (x := x) (by simp))
    show mfderiv I 𝓘(ℝ, V) (⇑(ContinuousLinearMap.toSpanSingleton ℝ (b k)) ∘ w k n) x (e i x) = _
    rw [h, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl

omit [SigmaCompactSpace M] in
/-- **Density of smooth functions in `L²_1` of a closed manifold.** -/
theorem exists_seq_contMDiff_tendsto [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {f : M → V} {g : ι → M → V} (hf : MemLp f 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (hfg : ∀ i, IsWeakFrameDeriv he i f (g i)) :
    ∃ w : ℕ → M → V, (∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n)) ∧
      Tendsto (fun n => eLpNorm (w n - f) 2 (frameVolume e)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (frameDeriv e i (w n) - g i) 2 (frameVolume e)) atTop
        (𝓝 0) := by
  obtain ⟨w, hw, -, hw'⟩ := exists_seq_contMDiff_tendsto_of_compact he isCompact_univ hf hg hfg
    (fun x hx => absurd (mem_univ x) hx) fun _ x hx => absurd (mem_univ x) hx
  exact ⟨w, hw, hw'⟩

end Manifold.SobolevEmbedding
