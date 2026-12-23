/-
Pages of a plug with few zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageArea
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageCount
import Mathlib.NumberTheory.Real.Irrational

/-!
# Pages with few zeros

Outside the strip the pages of a field of a plug are closed and do not meet the handles. For a large
parameter the zeros of a solution meet them almost everywhere with the positive sign. So if there
are no zeros on one page, then there are few on all pages that are joined to it.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_integral_le`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory
open Metric Set Topology SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Pages with few zeros**: on the pages outside the strip that are joined to an empty one the
number of zeros is small in the mean. -/
theorem exists_forall_integral_le {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (hT : 6 < T) (hTi : Irrational T) {A : Set M} (hA : IsClosed A) (hAF : F.handles ⊆ A)
    {t₁ t₂ : ℝ} (ht₁ : 2 < t₁) (ht₁' : t₁ < 11 / 4) (ht₂ : 13 / 4 < t₂) (ht₂' : t₂ < T + 1)
    (hAt : ∀ t ∈ Icc t₁ t₂, Disjoint A (F.slice t)) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {C₀ : ℝ}
    (hC₀ : ∀ x, ‖F.winding x‖ ≤ Real.exp (-(2 * π * C₀ / T)) →
      x ∈ F.short.image (F.short.radius / 2))
    (S₀ R₀ D δ : ℝ) (hδ : 0 < δ) {κ : OpenPartialHomeomorph S ℂ}
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {B₀ : Set (ℂ × ℂ)}
    (hB₀F : ∀ x ∈ B₀, x.2 ∈ κ.target ∧ (κ.symm x.2, 2 - x.1.re) ∈ F.page.source) (j : ℕ) :
    ∃ R, ∀ r, R ≤ r → ∀ z τ,
      (∀ s, LargeField.IsPathOn F.isFrame (fun x => F.vector (d x) x) F.field 0 r D s Aᶜ z) →
      LargeField.IsWindingForm F.isFrame (fun x => F.vector (d x) x) F.field z τ →
      LargeField.mass F.isFrame (fun x => F.vector (d x) x) F.field r z 1
        (F.slab (11 / 4) (13 / 4)) ≤ D →
      let Z := LargeField.smallSet F.isFrame (fun x => F.vector (d x) x) F.field z
      ∀ Q : Set ℂ, IsPreconnected Q → (∀ σ ∈ Q, -R₀ ≤ σ.re ∧ σ.re + C₀ ≤ S₀ ∧ σ.im ∈ Icc t₁ t₂) →
        (∀ σ ∈ Q, ∀ x, exp (2 * π * S₀ / T) * F.winding x = exp (2 * π * σ / T) → (S₀, x) ∉ Z) →
        (∃ σ ∈ Q, ∀ s ≤ S₀, ∀ x, exp (2 * π * s / T) * F.winding x = exp (2 * π * σ / T) →
          (s, x) ∉ Z) →
        ∀ B ⊆ B₀, MeasurableSet B →
          (∀ x ∈ B, I * (2 - x.1) + j * T * I ∈ Q ∧ (F.pageMap (x.1, κ.symm x.2)).1 ≤ S₀) →
            ∫ x in B, boxForm (fun x => F.pageMap (x.1, κ.symm x.2)) τ x ![(0, 1), (0, I)] ≤ δ := by
  obtain ⟨s, hs, t, ht, f, hf⟩ := F.exists_isPageChart hT hA hAF ht₁ (by linarith) (by linarith)
    ht₂' hAt
  have hT0 : 0 < T := by linarith
  -- the part of the pages that matters
  obtain ⟨R₁, hR₁⟩ := (isCompact_superlevel (F.contDiff_backHeight hT).continuous
    (PlugField.tendsto_backHeight_cocompact hf hT) (-R₀ - S₀)).isBounded.subset_closedBall 0
  set R := max R₁ (max R₀ (S₀ - C₀))
  set u : (x : M) → TangentSpace (𝓡 3) x := fun x => F.vector (d x) x
  have hdu : SeibergWitten.direction F.isFrame u = d :=
    funext fun x => direction_sum_smul _ (by simpa only [dotProduct, ← sq] using hd1 x)
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction F.isFrame u) := hdu ▸ hd
  have hn (y : M) :
      SeibergWitten.direction F.isFrame u y ⬝ᵥ SeibergWitten.direction F.isFrame u y = 1 := by
    rw [hdu, hd1]
  have h0 : (0 : ℂ × ℝ) ∈ f.source := hf.source_eq ▸ ⟨mem_univ _, hf.zero_mem⟩
  obtain ⟨v, hv, hv1, hvf⟩ := exists_unit_field_eq F.contMDiff hf.isSmoothChart h0
    (by
      rw [hf.source_eq]
      exact (convex_univ.prod (convex_Ioo s t)).starConvex ⟨mem_univ _, hf.zero_mem⟩)
    (fun y hy => F.dotProduct_self y fun h => hf.notMem _ (f.map_target hy) (by
      rw [f.right_inv hy]
      exact hAF h))
    (K := closedBall 0 R ×ˢ Icc (t₁ - 3) (t₂ - 3)) ((isCompact_closedBall _ _).prod isCompact_Icc)
    (hf.source_eq ▸ prod_mono (subset_univ _) (Icc_subset_Ioo hs ht))
  set K : Set (ℂ × ℝ) := closedBall 0 R ×ˢ Icc (t₁ - 3) (t₂ - 3)
  have hKf (p) (hp : p ∈ K) : p ∈ f.source :=
    hf.source_eq ▸ ⟨mem_univ _, Icc_subset_Ioo hs ht hp.2⟩
  set U : Set M := {y | v =ᶠ[𝓝 y] F.field} ∩ Aᶜ
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds.inter hA.isOpen_compl
  have hvF (y) (hy : y ∈ U) : v y = F.field y := hy.1.eq_of_nhds
  have hfU : MapsTo f K U := fun p hp => ⟨hvf p hp, hf.notMem p (hKf p hp)⟩
  obtain ⟨ε, hε, C, hC, hneg⟩ := PlugField.exists_lintegral_neg_page_le hf hT hAF hv hv1 hU hvF hdir
    hn (j * T - 1) D hs (by linarith) ht (by linarith) hfU
  refine ⟨max C ((2 * C / δ) ^ 2), ?_⟩
  intro r hr z τ hz hτ hm Z Q hQ hQs hb hb0 B hB hBm hBQ
  have hrC : C ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 ≤ r := hC.le.trans hrC
  have hrδ : 2 * (C / √r) ≤ δ := by
    have h1 : 2 * C / δ ≤ √r := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hr)
    have h2 : 0 < √r := Real.sqrt_pos.2 (hC.trans_le hrC)
    rw [div_le_iff₀ hδ] at h1
    rw [← mul_div_assoc, div_le_iff₀ h2]
    linarith
  have hzs : MonopoleFloer.IsSmoothFamily z :=
    ((hz 1).isPathAt 0 (by simp) (f 0) (hf.notMem _ h0)).smooth
  obtain ⟨τ', hτ'⟩ := LargeField.exists_isWindingForm hdir hn hv hzs
  have hS : LargeField.IsSameOn F.isFrame F.isFrame u u v F.field U :=
    ⟨hU, fun _ _ _ => rfl, fun _ _ => rfl, hvF⟩
  have hZ (p : ℝ × M) (hp : p.2 ∈ U) : p ∈ LargeField.smallSet F.isFrame u v z ↔ p ∈ Z := by
    simp only [Z, LargeField.smallSet, mem_ofPred, hS.alphaPath_eq hp]
  have hττ (p : ℝ × M) (hp : p.2 ∈ U) : τ' p = τ p :=
    hS.eq_of_isWindingForm hdir hn hv hv1 hτ' hτ hp
  have hneg' := hneg r hrC z τ' hzs (fun s => hS.symm.isPathOn subset_rfl ((hz (max s 1)).mono hr0
    le_rfl inter_subset_right (le_max_left _ _) (by positivity))) hτ' (by
      rw [hS.mass_eq inter_subset_right]
      exact (LargeField.mass_mono hdir F.contMDiff hzs hr0 inter_subset_left le_rfl
        zero_le_one).trans hm)
  -- the complex time on the pages
  let ζ (σ : ℂ) : ℂ := 2 + j * T + I * σ
  have hζ (x : ℂ) : ζ (I * (2 - x) + j * T * I) = x := by
    simp only [ζ]
    linear_combination (2 - x + j * T) * I_mul_I
  have hζre (σ : ℂ) : j * T - 1 - (ζ σ).re = σ.im - 3 := by
    simp [ζ]
    ring
  have hζim (σ : ℂ) : (ζ σ).im = σ.re := by simp [ζ]
  have hQζ : IsPreconnected (ζ '' Q) := hQ.image _ (by fun_prop)
  have hKσ (σ) (hσ : σ ∈ Q) (w : ℂ) (hw : σ.re - S₀ ≤ F.backHeight w) : (w, σ.im - 3) ∈ K := by
    obtain ⟨h1, -, h2⟩ := hQs σ hσ
    refine ⟨closedBall_subset_closedBall (le_max_left _ _) (hR₁ ?_), by linarith [h2.1],
      by linarith [h2.2]⟩
    change -R₀ - S₀ ≤ F.backHeight w
    linarith
  have hst (σ) (hσ : σ ∈ Q) : j * T - 1 - (ζ σ).re ∈ Ioo s t := by
    rw [hζre]
    exact ⟨by linarith [(hQs σ hσ).2.2.1], by linarith [(hQs σ hσ).2.2.2]⟩
  have hpf (σ w) : F.pageFamily f (j * T - 1) (ζ σ, w) =
      (σ.re - F.backHeight w, f (w, σ.im - 3)) := by
    rw [← hζre, ← hζim]
    rfl
  have hexp (σ) (hσ : σ ∈ Q) (w : ℂ) : exp (2 * π * (σ.re - F.backHeight w : ℝ) / T) *
      F.winding (f (w, σ.im - 3)) = exp (2 * π * σ / T) := by
    have h1 := PlugField.exp_mul_winding_pageFamily hf (p := (ζ σ, w)) (hst σ hσ)
    rw [hpf] at h1
    refine h1.trans ?_
    congr 3
    simp only [ζ]
    push_cast
    linear_combination (-σ) * I_mul_I
  have hC (w : ℂ) (hw : F.backHeight w ≤ -C₀) : fderiv ℝ F.backHeight w ≠ 0 := by
    have h0 : F.short.image (F.short.radius / 2) ⊆ F.short.image F.short.radius :=
      image_mono fun p (hp : ‖p.2‖ < _) => hp.trans (half_lt_self F.short.radius_pos)
    refine PlugField.fderiv_backHeight_ne_zero hf hT hTi (h0 (hC₀ (F.back (w, 3)) ?_))
    rw [← hf.apply_zero, hf.winding_apply _ (hf.source_eq ▸ ⟨mem_univ _, hf.zero_mem⟩),
      norm_exp_time, Real.exp_le_exp]
    have h1 : 2 * π / T * F.backHeight w ≤ 2 * π / T * -C₀ :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    exact h1.trans_eq (by ring)
  let Φ := boxForm (F.pageFamily f (j * T - 1))
  have hpage (σ) (hσ : σ ∈ Q) : ∫⁻ w in {w | σ.re - S₀ ≤ F.backHeight w},
      ENNReal.ofReal |Φ τ' (ζ σ, w) ![(0, 1), (0, I)]| ≤
        2 * ∫⁻ w in {w | σ.re - S₀ ≤ F.backHeight w},
          ENNReal.ofReal (-(ε * Φ τ' (ζ σ, w) ![(0, 1), (0, I)])) := by
    have h1 := PlugField.lintegral_abs_page_le hf hT hv hv1 hdir hn hzs hτ' (c₀ := j * T - 1)
      (S₀ := S₀) hC hQζ ?_ ?_ ?_ hε (mem_image_of_mem ζ hσ)
    · rwa [hζim] at h1
    · rintro _ ⟨σ, hσ, rfl⟩
      rw [hζim]
      exact ⟨(hQs σ hσ).2.1, hst σ hσ⟩
    · rintro _ ⟨σ, hσ, rfl⟩ w hw
      rw [hζim] at hw
      rw [hpf, hw, hZ _ (hfU (hKσ σ hσ w (by linarith)))]
      refine hb σ hσ _ ?_
      rw [← hexp σ hσ w, hw]
    · obtain ⟨σ, hσ, h2⟩ := hb0
      refine ⟨ζ σ, mem_image_of_mem ζ hσ, fun w hw => ?_⟩
      rw [hζim] at hw
      rw [hpf, hZ _ (hfU (hKσ σ hσ w (by linarith)))]
      exact h2 _ hw.le _ (hexp σ hσ w)
  set P := PlugField.pageBlock (j * T - 1) (t₁ - 3) (t₂ - 3) R
  have hP : IsCompact P := PlugField.isCompact_pageBlock _ _ _ _
  let G (x : ℂ × ℂ) : ENNReal := ENNReal.ofReal
    ‖boxForm (fun x => F.pageMap (x.1, κ.symm x.2)) τ x ![(0, 1), (0, I)]‖
  let N (x : ℂ × ℂ) : ENNReal := ENNReal.ofReal (-(ε * Φ τ' x ![(0, 1), (0, I)]))
  have hslice (x : ℂ) : ∫⁻ y, B.indicator G (x, y) ≤ 2 * ∫⁻ w, P.indicator N (x, w) := by
    by_cases hx : ∃ y, (x, y) ∈ B
    · obtain ⟨y₀, hy₀⟩ := hx
      have hσ : I * (2 - x) + j * T * I ∈ Q := (hBQ _ hy₀).1
      set σ := I * (2 - x) + j * T * I
      have hxσ : ζ σ = x := hζ x
      have hE : MeasurableSet {y | (x, y) ∈ B} := hBm.preimage (by fun_prop)
      have hm : MeasurableSet {w | σ.re - S₀ ≤ F.backHeight w} :=
        (isClosed_le continuous_const (F.contDiff_backHeight hT).continuous).measurableSet
      calc ∫⁻ y, B.indicator G (x, y) = ∫⁻ y in {y | (x, y) ∈ B}, G (x, y) :=
            lintegral_indicator hE fun y => G (x, y)
        _ ≤ ∫⁻ w in {w | x.im - S₀ ≤ F.backHeight w},
              ENNReal.ofReal |Φ τ (x, w) ![(0, 1), (0, I)]| :=
            PlugField.lintegral_abs_slice_le hf hκ j hT hv hv1 (hxσ ▸ hst σ hσ) hE
              (fun y hy => hB₀F _ (hB hy)) fun y hy => (hBQ _ hy).2
        _ = ∫⁻ w in {w | σ.re - S₀ ≤ F.backHeight w},
              ENNReal.ofReal |Φ τ' (ζ σ, w) ![(0, 1), (0, I)]| := by
            rw [← hxσ, hζim]
            refine setLIntegral_congr_fun hm fun w hw => ?_
            simp only [Φ, boxForm]
            rw [hττ]
            rw [hpf]
            exact hfU (hKσ σ hσ w hw)
        _ ≤ 2 * ∫⁻ w in {w | σ.re - S₀ ≤ F.backHeight w}, N (ζ σ, w) := hpage σ hσ
        _ ≤ _ := by
            rw [← lintegral_indicator hm, ← hxσ]
            gcongr with w
            refine indicator_apply_le' (fun hw => ?_) fun _ => zero_le
            have h1 := hKσ σ hσ w hw
            rw [indicator_of_mem]
            refine ⟨(hζre σ).symm ▸ h1.2, (hζim σ).symm ▸ ⟨?_, ?_⟩, h1.1⟩
            · linarith [(hQs σ hσ).1, le_max_left R₀ (S₀ - C₀), le_max_right R₁ (max R₀ (S₀ - C₀))]
            · linarith [(hQs σ hσ).2.1, le_max_right R₀ (S₀ - C₀),
                le_max_right R₁ (max R₀ (S₀ - C₀))]
    · push Not at hx
      simp [indicator_of_notMem (hx _)]
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal hδ.le ?_))
  calc ∫⁻ x in B, G x = ∫⁻ x, B.indicator G x := (lintegral_indicator hBm G).symm
    _ ≤ ∫⁻ x, ∫⁻ y, B.indicator G (x, y) := lintegral_prod_le _
    _ ≤ ∫⁻ x, 2 * ∫⁻ w, P.indicator N (x, w) := lintegral_mono hslice
    _ = 2 * ∫⁻ p in P, N p := by
      rw [lintegral_const_mul' _ _ (by simp), ← lintegral_indicator hP.measurableSet]
      refine congrArg _ (lintegral_prod _ ((aemeasurable_indicator_iff hP.measurableSet).2
        (ContinuousOn.aemeasurable ?_ hP.measurableSet))).symm
      have hV : IsOpen {p : ℂ × ℂ | j * T - 1 - p.1.re ∈ Ioo s t} :=
        isOpen_Ioo.preimage (continuous_const.sub (continuous_re.comp continuous_fst))
      have h1 := (hτ'.contDiffOn_boxForm hdir hn hv hv1 hzs hV
        (PlugField.contMDiffOn_pageFamily_of_isPageChart (c₀ := j * T - 1) hf hT)).1.continuousOn
      exact ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        ((h1.mono fun p hp => Icc_subset_Ioo hs ht hp.1).eval_const _)).neg
    _ ≤ 2 * ENNReal.ofReal (C / √r) := by
      gcongr
    _ ≤ ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal hrδ

end SeibergWitten.HeegaardPlug
