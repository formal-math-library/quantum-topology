/-
Numbers of zeros of a solution on the pages of a plug.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LevelDisc
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LevelFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BackHeight

/-!
# Numbers of zeros on the pages

A page in the product with the line, up to a fixed time, is a disc. If the spinor is long on its
boundary, the integral of the two-form of the zeros is an integer. So this integral is zero for all
pages that are joined to an empty one, and the two-form is bounded there by its negative part.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.lintegral_abs_page_le`: the bound.
* `SeibergWitten.HeegaardPlug.PlugField.lintegral_abs_slice_le`: the parts of the pages that run
  through the surface.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

/-- A two-form on a complex line. -/
theorem EmbeddedContact.twoForm_snd (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (A : ℂ →L[ℝ] ℂ) :
    T ![(0, A 1), (0, A I)] = A.det * T ![(0, 1), (0, I)] := by
  have h (a : ℂ) : ((0, a) : ℂ × ℂ) = a.re • (0, 1) + a.im • (0, I) := by
    ext <;> simp
  rw [← twoForm_apply, ← twoForm_apply, h (A 1), h (A I), det_eq_re_im]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, twoForm_self,
    twoForm_swap T (0, I) (0, 1), smul_eq_mul]
  ring

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {f : OpenPartialHomeomorph (ℂ × ℝ) M} {A : Set M} {s t : ℝ}
  (hf : F.IsPageChart A s t f) {κ : OpenPartialHomeomorph S ℂ}
  (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (j : ℕ) (hT : 6 < T)
  {v : M → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}

include hf in
/-- The exponential of the complex time on the pages. -/
theorem exp_mul_winding_pageFamily {c₀ : ℝ} {p : ℂ × ℂ} (hp : c₀ - p.1.re ∈ Ioo s t) :
    exp (2 * π * (F.pageFamily f c₀ p).1 / T) * F.winding (F.pageFamily f c₀ p).2 =
      exp (2 * π * (I * (c₀ + 3 - p.1)) / T) := by
  have h1 := hf.winding_apply (p.2, c₀ - p.1.re) (hf.source_eq ▸ ⟨mem_univ _, hp⟩)
  change exp (2 * π * (p.1.im - F.backHeight p.2 : ℝ) / T) * F.winding (f (p.2, c₀ - p.1.re)) = _
  rw [h1, ← exp_add]
  congr 1
  have h2 : p.1 = p.1.re + p.1.im * I := (re_add_im p.1).symm
  conv_rhs => rw [h2]
  push_cast
  linear_combination (2 * π * p.1.im / T) * I_mul_I

include hf hT in
/-- The family of the pages is smooth. -/
theorem contMDiffOn_pageFamily_of_isPageChart {c₀ : ℝ} :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (F.pageFamily f c₀)
      {p : ℂ × ℂ | c₀ - p.1.re ∈ Ioo s t} := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im - F.backHeight p.2 :=
    (imCLM.contDiff.comp contDiff_fst).sub ((F.contDiff_backHeight hT).comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.2, c₀ - p.1.re) :=
    contDiff_snd.prodMk (contDiff_const.sub (reCLM.contDiff.comp contDiff_fst))
  have h3 (p : ℂ × ℂ) (hp : c₀ - p.1.re ∈ Ioo s t) : (p.2, c₀ - p.1.re) ∈ f.source :=
    hf.source_eq ▸ ⟨mem_univ _, hp⟩
  have h4 := h1.contMDiff.contMDiffOn.prodMk (hf.isSmoothChart.contMDiffOn.comp
    (h2.contMDiff.contMDiffOn (s := {p : ℂ × ℂ | c₀ - p.1.re ∈ Ioo s t})) fun p hp => h3 p hp)
  exact h4

include hf hκ in
/-- The pages that run through the surface, as part of the others. -/
theorem exists_pageMap_eq (hT : 0 < T) :
    let O : Set (ℂ × ℂ) := {x | (x.2 ∈ κ.target ∧ (κ.symm x.2, 2 - x.1.re) ∈ F.page.source) ∧
      j * T - 1 - x.1.re ∈ Ioo s t}
    IsOpen O ∧ ∃ ψ : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ ψ O ∧
      ∀ x ∈ O, F.pageMap (x.1, κ.symm x.2) = F.pageFamily f (j * T - 1) (x.1, ψ x) := by
  intro O
  have hκs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ.symm κ.target := by
    intro y hy
    have h2 := (contMDiffOn_symm_of_mem_maximalAtlas hκ).contMDiffAt (κ.open_target.mem_nhds hy)
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ.symm y :=
      ⟨h2.1, (h2.2.restrict_scalars ℝ).of_le le_top⟩
    exact h3.contMDiffWithinAt
  have hm : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : ℂ × ℂ => (κ.symm x.2, 2 - x.1.re)) {x | x.2 ∈ κ.target} := by
    refine (hκs.comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx).prodMk ?_
    exact (contDiff_const.sub (reCLM.contDiff.comp contDiff_fst)).contMDiff.contMDiffOn
  have hO : IsOpen O := (hm.continuousOn.isOpen_inter_preimage
    (κ.open_target.preimage continuous_snd) F.page.open_source).inter
      (isOpen_Ioo.preimage (by fun_prop))
  have h1 (x) (hx : x ∈ O) : ∃ w, F.backHeight w = F.height (κ.symm x.2) ∧
      f (w, j * T - 1 - x.1.re) = F.page (κ.symm x.2, 2 - x.1.re) := by
    refine hf.exists_eq _ _ _ hx.2 ((F.winding_page _ hx.1.2).trans
      (exp_eq_exp_iff_exists_int.2 ⟨-j, ?_⟩))
    have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    push_cast
    field_simp
    ring
  have hfs (x) (hx : x ∈ O) (w : ℂ) : (w, j * T - 1 - x.1.re) ∈ f.source :=
    hf.source_eq ▸ ⟨mem_univ _, hx.2⟩
  refine ⟨hO, fun x => (f.symm (F.page (κ.symm x.2, 2 - x.1.re))).1, ?_, fun x hx => ?_⟩
  · refine contMDiffOn_iff_contDiffOn.1 (contDiff_fst.contMDiff.comp_contMDiffOn
      (hf.isSmoothChart.contMDiffOn_symm.comp (F.isSmoothChart_page.contMDiffOn.comp
        (hm.mono fun x hx => hx.1.1) fun x hx => hx.1.2) fun x hx => ?_))
    obtain ⟨w, -, hw⟩ := h1 x hx
    change F.page (κ.symm x.2, 2 - x.1.re) ∈ f.target
    exact hw ▸ f.map_source (hfs x hx w)
  · obtain ⟨w, hw, hfw⟩ := h1 x hx
    beta_reduce
    rw [← hfw, f.left_inv (hfs x hx w)]
    exact Prod.ext (congrArg (x.1.im - ·) hw.symm) hfw.symm

include hf hT hv hv1 hκ in
/-- The area of the zeros on a part of a page that runs through the surface. -/
theorem lintegral_abs_slice_le {ζ : ℂ} (hζ : j * T - 1 - ζ.re ∈ Ioo s t) {E : Set ℂ}
    (hE : MeasurableSet E) (hEF : ∀ y ∈ E, y ∈ κ.target ∧ (κ.symm y, 2 - ζ.re) ∈ F.page.source)
    {S₀ : ℝ} (hES : ∀ y ∈ E, (F.pageMap (ζ, κ.symm y)).1 ≤ S₀) :
    ∫⁻ y in E, ENNReal.ofReal
        |boxForm (fun x => F.pageMap (x.1, κ.symm x.2)) τ (ζ, y) ![(0, 1), (0, I)]| ≤
      ∫⁻ w in {w | ζ.im - S₀ ≤ F.backHeight w}, ENNReal.ofReal
        |boxForm (F.pageFamily f (j * T - 1)) τ (ζ, w) ![(0, 1), (0, I)]| := by
  obtain ⟨hO, ψ, hψ, h1⟩ := exists_pageMap_eq hf hκ j (by linarith)
  set O : Set (ℂ × ℂ) := {x | (x.2 ∈ κ.target ∧ (κ.symm x.2, 2 - x.1.re) ∈ F.page.source) ∧
    j * T - 1 - x.1.re ∈ Ioo s t}
  have hB := contMDiffOn_pageFamily_of_isPageChart (c₀ := j * T - 1) hf hT
  have hV : IsOpen {p : ℂ × ℂ | j * T - 1 - p.1.re ∈ Ioo s t} :=
    isOpen_Ioo.preimage (continuous_const.sub (continuous_re.comp continuous_fst))
  have hEO (y) (hy : y ∈ E) : (ζ, y) ∈ O := ⟨hEF y hy, hζ⟩
  have hψd (y) (hy : y ∈ E) : HasFDerivAt ψ (fderiv ℝ ψ (ζ, y)) (ζ, y) :=
    ((hψ.contDiffAt (hO.mem_nhds (hEO y hy))).differentiableAt (by simp)).hasFDerivAt
  let D (y : ℂ) : ℂ →L[ℝ] ℂ := (fderiv ℝ ψ (ζ, y)).comp (.inr ℝ ℂ ℂ)
  have hD (y) (hy : y ∈ E) : HasFDerivAt (fun y => ψ (ζ, y)) (D y) y :=
    (hψd y hy).comp y (hasFDerivAt_prodMk_right ζ y)
  have hinj : InjOn (fun y => ψ (ζ, y)) E := fun y hy y' hy' h => by
    have h2 := (h1 _ (hEO y hy)).trans ((congrArg (fun w => F.pageFamily f (j * T - 1) (ζ, w))
      h).trans (h1 _ (hEO y' hy')).symm)
    have h3 := F.page.injOn (hEF y hy).2 (hEF y' hy').2 (congrArg Prod.snd h2)
    exact κ.symm.injOn (hEF y hy).1 (hEF y' hy').1 (congrArg Prod.fst h3)
  have h2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE
    (fun y hy => (hD y hy).hasFDerivWithinAt) hinj fun w => ENNReal.ofReal
      |boxForm (F.pageFamily f (j * T - 1)) τ (ζ, w) ![(0, 1), (0, I)]|
  refine Eq.trans_le ?_ (h2.symm.trans_le (lintegral_mono_set (image_subset_iff.2 fun y hy => ?_)))
  · refine setLIntegral_congr_fun hE fun y hy => ?_
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (F.pageFamily f (j * T - 1))
        (ζ, ψ (ζ, y)) :=
      hB.contMDiffAt (hV.mem_nhds hζ)
    have h4 : (fun x => F.pageMap (x.1, κ.symm x.2)) =ᶠ[𝓝 (ζ, y)]
        fun x => F.pageFamily f (j * T - 1) (x.1, ψ x) :=
      eventually_of_mem (hO.mem_nhds (hEO y hy)) h1
    have h5 := (h3.comp (ζ, y) (contDiffAt_fst.prodMk (hψ.contDiffAt
      (hO.mem_nhds (hEO y hy)))).contMDiffAt).congr_of_eventuallyEq h4
    have h6 := discDensity_comp (τ := τ) (Ψ := fun y => (ζ, y)) (h5.of_le (by simp))
      (hasFDerivAt_prodMk_right ζ y).differentiableAt
    have h7 := (hasFDerivAt_const ζ y).prodMk (hD y hy)
    have h8 := discDensity_comp (τ := τ) (Ψ := fun y => (ζ, ψ (ζ, y))) (h3.of_le (by simp))
      h7.differentiableAt
    have h9 := h6.symm.trans ((discDensity_congr (h4.comp_tendsto
      (Continuous.tendsto (by fun_prop) y))).trans h8)
    rw [(hasFDerivAt_prodMk_right ζ y).fderiv, h7.fderiv] at h9
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← twoForm_snd]
    exact congrArg (fun a => ENNReal.ofReal |a|) h9
  · have h3 : ζ.im - F.backHeight (ψ (ζ, y)) ≤ S₀ :=
      (congrArg Prod.fst (h1 _ (hEO y hy))).symm.trans_le (hES y hy)
    change ζ.im - S₀ ≤ F.backHeight (ψ (ζ, y))
    linarith

variable [T2Space M] [CompactSpace M] {u : (x : M) → TangentSpace (𝓡 3) x}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction F.isFrame u))
  (hn : ∀ y, direction F.isFrame u y ⬝ᵥ direction F.isFrame u y = 1)
  {z : ℝ → MonopoleFloer.Field M} (hz : MonopoleFloer.IsSmoothFamily z)
  (hτ : IsWindingForm F.isFrame u v z τ)

include hf hT hv hv1 hdir hn hz hτ in
/-- **Pages that are joined to an empty one**: on them the two-form of the zeros is bounded in the
mean by its negative part. -/
theorem lintegral_abs_page_le {c₀ S₀ C₀ : ℝ}
    (hC : ∀ w, F.backHeight w ≤ -C₀ → fderiv ℝ F.backHeight w ≠ 0) {Q : Set ℂ}
    (hQ : IsPreconnected Q) (hQs : ∀ ζ ∈ Q, ζ.im + C₀ ≤ S₀ ∧ c₀ - ζ.re ∈ Ioo s t)
    (h1 : ∀ ζ ∈ Q, ∀ w, ζ.im - F.backHeight w = S₀ →
      F.pageFamily f c₀ (ζ, w) ∉ smallSet F.isFrame u v z)
    (h2 : ∃ ζ ∈ Q, ∀ w, ζ.im - F.backHeight w < S₀ →
      F.pageFamily f c₀ (ζ, w) ∉ smallSet F.isFrame u v z) {ε : ℝ} (hε : |ε| = 1) {ζ : ℂ}
    (hζ : ζ ∈ Q) :
    let φ (w : ℂ) : ℝ := boxForm (F.pageFamily f c₀) τ (ζ, w) ![(0, 1), (0, I)]
    ∫⁻ w in {w | ζ.im - S₀ ≤ F.backHeight w}, ENNReal.ofReal |φ w| ≤
      2 * ∫⁻ w in {w | ζ.im - S₀ ≤ F.backHeight w}, ENNReal.ofReal (-(ε * φ w)) := by
  have hB := contMDiffOn_pageFamily_of_isPageChart (c₀ := c₀) hf hT
  have hh := F.contDiff_backHeight hT
  have hV : IsOpen {p : ℂ × ℂ | c₀ - p.1.re ∈ Ioo s t} :=
    isOpen_Ioo.preimage (continuous_const.sub (continuous_re.comp continuous_fst))
  obtain ⟨c, -, hc, -⟩ := hτ.exists_isDiscCount hdir hn hv hv1 hz
  have hφ := (hc.contDiffOn _ _ hV hB).continuousOn
  have hφQ : Continuous fun p : Q × ℂ =>
      boxForm (F.pageFamily f c₀) τ (p.1.1, p.2) ![(0, 1), (0, I)] := by
    have h3 : Continuous fun p : Q × ℂ => (p.1.1, p.2) := by fun_prop
    exact (hφ.comp_continuous h3 fun p => (hQs _ p.1.2).2).eval_const _
  have h0 (p : ℂ × ℂ) (hp : F.pageFamily f c₀ p ∉ smallSet F.isFrame u v z) :
      boxForm (F.pageFamily f c₀) τ p ![(0, 1), (0, I)] = 0 := by
    rw [boxForm, hc.eq_zero _ hp]
    rfl
  have := isPreconnected_iff_preconnectedSpace.1 hQ
  refine lintegral_abs_le_of_forall_exists_int (X := Q) (c := fun ζ => ζ.1.im - S₀)
    (φ := fun ζ w => boxForm (F.pageFamily f c₀) τ (ζ.1, w) ![(0, 1), (0, I)])
    hh.continuous (tendsto_backHeight_cocompact hf hT)
    ((continuous_im.comp continuous_subtype_val).sub continuous_const) hφQ
    (fun ζ w hw => h0 _ (h1 _ ζ.2 w (by linarith))) (fun ζ => ?_) ?_ hε ⟨ζ, hζ⟩
  · refine exists_int_eq_setIntegral hh (tendsto_backHeight_cocompact hf hT)
      (fun w hw => hC w (by linarith [(hQs _ ζ.2).1])) (hφQ.comp (.prodMk_right ζ))
      fun A hA hAb => ⟨c fun z => F.pageFamily f c₀ (ζ.1, A z), ?_⟩
    have h3 (w : ℂ) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (F.pageFamily f c₀) (ζ.1, w) :=
      hB.contMDiffAt (hV.mem_nhds (hQs _ ζ.2).2)
    have h4 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun w => F.pageFamily f c₀ (ζ.1, w) :=
      fun w => (h3 w).comp w (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    refine Eq.symm ((hc.eq_integral _ (h4.comp hA.contMDiff) fun z hz =>
      h1 _ ζ.2 _ (by linarith [hAb z hz])).trans
        (setIntegral_congr_fun measurableSet_ball fun z _ => ?_))
    have h5 := (hasFDerivAt_const ζ.1 z).prodMk (hA.differentiable (by simp) z).hasFDerivAt
    refine (discDensity_comp (τ := τ) (Ψ := fun z => (ζ.1, A z)) ((h3 (A z)).of_le (by simp))
      h5.differentiableAt).trans ?_
    rw [h5.fderiv]
    exact twoForm_snd _ (fderiv ℝ A z)
  · obtain ⟨ζ, hζ, h3⟩ := h2
    exact ⟨⟨ζ, hζ⟩, fun w hw => h0 _ (h3 w (by linarith))⟩

end SeibergWitten.HeegaardPlug.PlugField
