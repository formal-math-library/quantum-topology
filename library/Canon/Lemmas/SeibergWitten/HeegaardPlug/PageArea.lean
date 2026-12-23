/-
The negative area of the zeros of a solution on the pages of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMass
import Canon.Lemmas.SeibergWitten.LargeField.NegativePart

/-!
# The negative area on the pages

The zeros of a solution with a large parameter are nearly a complex curve. The pages in the product
with the line are complex curves, so they meet the zeros almost everywhere with the positive sign.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.pageBlock`: a part of the family of pages.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_lintegral_neg_page_le`: the two-form of the zeros is
  almost nonnegative on the pages.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

/-- A continuous function without zeros on a compact connected set has a sign. -/
theorem IsCompact.exists_forall_le_mul {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hc : IsPreconnected K) {f : X → ℝ} (hf : ContinuousOn f K)
    (h0 : ∀ x ∈ K, f x ≠ 0) : ∃ ε : ℝ, |ε| = 1 ∧ ∃ m, 0 < m ∧ ∀ x ∈ K, m ≤ ε * f x := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, abs_one, 1, one_pos, by simp⟩
  have h1 : f x₀ / |f x₀| * f x₀ = |f x₀| := by
    rw [div_mul_eq_mul_div, div_eq_iff (abs_ne_zero.2 (h0 x₀ hx₀)), abs_mul_abs_self]
  have h2 (x) (hx : x ∈ K) : 0 < f x₀ / |f x₀| * f x := by
    by_contra! h
    obtain ⟨y, hy, hy0⟩ := hc.intermediate_value hx hx₀ (continuousOn_const.mul hf)
      ⟨h, (abs_nonneg _).trans_eq h1.symm⟩
    have := h0 x₀ hx₀
    have := h0 y hy
    simp_all
  refine ⟨f x₀ / |f x₀|, ?_, hK.exists_forall_le' (continuousOn_const.mul hf) h2⟩
  rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (h0 x₀ hx₀))]

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {f : OpenPartialHomeomorph (ℂ × ℝ) M} {A : Set M} {s t : ℝ}
  (hf : F.IsPageChart A s t f) (hT : 6 < T) (hA : F.handles ⊆ A)
  {v : M → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {U : Set M} (hU : IsOpen U) (hvF : ∀ y ∈ U, v y = F.field y)
  {u : (x : M) → TangentSpace (𝓡 3) x}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction F.isFrame u))
  (hn : ∀ y, direction F.isFrame u y ⬝ᵥ direction F.isFrame u y = 1)

/-- The part of the family of pages over a closed disc, for the times between `s` and `t` and
bounded heights. -/
def pageBlock (c₀ s t R : ℝ) : Set (ℂ × ℂ) :=
  {p | c₀ - p.1.re ∈ Icc s t ∧ p.1.im ∈ Icc (-R) R ∧ p.2 ∈ closedBall 0 R}

theorem pageBlock_eq (c₀ s t R : ℝ) : pageBlock c₀ s t R =
    (Icc (c₀ - t) (c₀ - s) ×ℂ Icc (-R) R) ×ˢ closedBall (0 : ℂ) R := by
  ext p
  simp only [pageBlock, mem_ofPred_eq, mem_prod, mem_reProdIm, mem_Icc]
  refine ⟨fun h => ⟨⟨⟨?_, ?_⟩, h.2.1⟩, h.2.2⟩, fun h => ⟨⟨?_, ?_⟩, h.1.2, h.2⟩⟩ <;>
  linarith [h.1.1, h.1.2]

theorem isCompact_pageBlock (c₀ s t R : ℝ) : IsCompact (pageBlock c₀ s t R) := by
  rw [pageBlock_eq]
  exact (isCompact_Icc.reProdIm isCompact_Icc).prod (isCompact_closedBall _ _)

theorem isPreconnected_pageBlock (c₀ s t R : ℝ) : IsPreconnected (pageBlock c₀ s t R) := by
  rw [pageBlock_eq]
  exact ((((convex_Icc _ _).linear_preimage reLm).inter ((convex_Icc _ _).linear_preimage
    imLm)).prod (convex_closedBall _ _)).isPreconnected

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
include hf hT hA hv hv1 hvF in
/-- The orientation of the pages as complex curves is the same for all. -/
theorem exists_sign_pageFamily (c₀ : ℝ) {s' t' R : ℝ} (hs : s < s') (ht : t' < t)
    (hfU : MapsTo f (closedBall 0 R ×ˢ Icc s' t') U) : ∃ ε : ℝ, |ε| = 1 ∧ ∃ m, 0 < m ∧
      ∀ (τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ), ∀ p ∈ pageBlock c₀ s' t' R,
        -(ε * boxForm (F.pageFamily f c₀) τ p ![(0, 1), (0, I)]) ≤
          m * max 0 (-boxForm (F.pageFamily f c₀) τ p ![(0, 1),
            boxStructure (leftMul F.isFrame v) (F.pageFamily f c₀) p (0, 1)]) := by
  have hX := Flat.isInvariantStructure_leftMul_of_dotProduct (he := F.isFrame) hv hv1
  have hB := isBox_pageFamily (c₀ := c₀) hf hT hX
  set J := boxStructure (leftMul F.isFrame v) (F.pageFamily f c₀)
  have hV (p) (hp : p ∈ pageBlock c₀ s' t' R) : c₀ - p.1.re ∈ Ioo s t :=
    Icc_subset_Ioo hs ht hp.1
  have hJ (p) (hp : p ∈ pageBlock c₀ s' t' R) : (J p (0, 1)).1 = 0 :=
    boxStructure_pageFamily hf hT (hV p hp) hA hv hv1 (hvF _ (hfU ⟨hp.2.2, hp.1⟩)) 1
  have hJ0 (p) (hp : p ∈ pageBlock c₀ s' t' R) : (J p (0, 1)).2.im ≠ 0 := fun h => by
    set r := (J p (0, 1)).2.re
    have h1 : J p (0, 1) = r • (0, 1) := by
      refine Prod.ext ((hJ p hp).trans (smul_zero r).symm) (Complex.ext ?_ ?_)
      · simp [r]
      · simpa using h
    have h2 : J p (J p (0, 1)) = -(0, 1) := hB.injective_boxDeriv p (hV p hp) (by
      rw [hB.boxDeriv_apply p (hV p hp), hB.boxDeriv_apply p (hV p hp), hX.apply_apply, map_neg])
    rw [h1, map_smul, h1, smul_smul] at h2
    have h3 : r * r = -1 := by simpa using congrArg (fun q : ℂ × ℂ => q.2.re) h2
    nlinarith [mul_self_nonneg r]
  have hJc : ContinuousOn (fun p => (J p (0, 1)).2.im) (pageBlock c₀ s' t' R) :=
    continuous_im.comp_continuousOn (continuous_snd.comp_continuousOn
      ((hB.contDiffOn.continuousOn.mono hV).clm_apply continuousOn_const))
  obtain ⟨ε, hε, m, hm, h⟩ := (isCompact_pageBlock c₀ s' t' R).exists_forall_le_mul
    (isPreconnected_pageBlock c₀ s' t' R) hJc hJ0
  refine ⟨ε, hε, m⁻¹, inv_pos.2 hm, fun τ p hp => ?_⟩
  set φ := boxForm (F.pageFamily f c₀) τ p with hφ
  set j := (J p (0, 1)).2.im
  have h1 : φ ![(0, 1), J p (0, 1)] = j * φ ![(0, 1), (0, I)] := by
    have h2 : J p (0, 1) = (J p (0, 1)).2.re • (0, 1) + j • (0, I) := by
      refine Prod.ext ((hJ p hp).trans (by simp)) ?_
      change _ = (J p (0, 1)).2.re • (1 : ℂ) + j • I
      rw [real_smul, real_smul, mul_one, re_add_im]
    rw [h2, ← twoForm_apply, ← twoForm_apply, map_add, map_smul, map_smul, twoForm_self]
    simp
  have h2 : ε * ε = 1 := by
    rw [← abs_mul_abs_self, hε, one_mul]
  rw [h1, le_inv_mul_iff₀ hm]
  rcases le_total (-(ε * φ ![(0, 1), (0, I)])) 0 with h3 | h3
  · exact (mul_nonpos_of_nonneg_of_nonpos hm.le h3).trans (le_max_left _ _)
  · refine ((mul_le_mul_of_nonneg_right (h p hp) h3).trans_eq ?_).trans (le_max_right _ _)
    linear_combination (-j * φ ![(0, 1), (0, I)]) * h2

include hf hT hA hv hv1 hU hvF hdir hn in
/-- **The negative area** of the zeros on the pages is small. -/
theorem exists_lintegral_neg_page_le (c₀ D : ℝ) {s' t' R : ℝ} (hs : s < s') (hs0 : s' ≤ 0)
    (ht : t' < t) (ht0 : 0 ≤ t') (hfU : MapsTo f (closedBall 0 R ×ˢ Icc s' t') U) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z τ, MonopoleFloer.IsSmoothFamily z →
      (∀ R, IsPathOn F.isFrame u v 0 r D R U z) → IsWindingForm F.isFrame u v z τ →
      mass F.isFrame u v r z 1 (F.slab (11 / 4) (13 / 4) ∩ U) ≤ D →
        ∫⁻ p in pageBlock c₀ s' t' R, ENNReal.ofReal
          (-(ε * boxForm (F.pageFamily f c₀) τ p ![(0, 1), (0, I)])) ≤ ENNReal.ofReal (C / √r) := by
  obtain ⟨ε, hε, m, hm, h₁⟩ := exists_sign_pageFamily hf hT hA hv hv1 hvF c₀ hs ht hfU
  refine ⟨ε, hε, ?_⟩
  have hX := Flat.isInvariantStructure_leftMul_of_dotProduct (he := F.isFrame) hv hv1
  have hB := isBox_pageFamily (c₀ := c₀) hf hT hX
  set J := boxStructure (leftMul F.isFrame v) (F.pageFamily f c₀)
  have hK : IsCompact (closedBall (0 : ℂ) R ×ˢ Icc s' t') :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hKf : closedBall (0 : ℂ) R ×ˢ Icc s' t' ⊆ f.source := by
    rw [hf.source_eq]
    exact prod_mono (subset_univ _) (Icc_subset_Ioo hs ht)
  have hKU (p) (hp : p ∈ closedBall (0 : ℂ) R ×ˢ Icc s' t') (τ) (hτ : τ ∈ uIcc 0 p.2) :
      f (p.1, τ) ∈ U := hfU ⟨hp.1, uIcc_subset_Icc ⟨hs0, ht0⟩ hp.2 hτ⟩
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : M → Fin 3 → ℝ) := contMDiff_const
  -- the times on the block are bounded
  obtain ⟨S₁, hS₁⟩ := (isCompact_pageBlock c₀ s' t' R).exists_bound_of_continuousOn
    (f := fun p : ℂ × ℂ => p.1.im - F.backHeight p.2) ((continuous_im.comp continuous_fst).sub
      ((F.contDiff_backHeight hT).continuous.comp continuous_snd)).continuousOn
  set S₂ := |S₁| + 1
  have hS₂ : 0 < S₂ := by positivity
  obtain ⟨N, hN, hKN, C₁, hC₁, h₂⟩ := exists_mass_le_page hf hv hv1 hU hvF hdir hn hK hKf hKU D
    (R := S₂ + 1) (by positivity)
  obtain ⟨K₂, hK₂, hKK₂, hK₂N⟩ := exists_compact_between
    (hK.image_of_continuousOn (f.continuousOn.mono hKf)) (hN.inter hU)
    (image_subset_iff.2 fun p hp => ⟨hKN hp, hfU hp⟩)
  obtain ⟨κ, hκ, h₃⟩ := exists_isBoundedPathAt_of_isPathOn (W := ℝ) (M := {0})
    (he := fun _ => F.isFrame) (u := fun _ => u) (v := fun _ => v) (b := fun _ => 0)
    (isFrameFamily_const F.isFrame) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (hv.comp contMDiff_snd) (fun _ => hv1) (hb.comp contMDiff_snd) (hN.inter hU) hK₂ hK₂N
    (max D C₁) (lt_add_one S₂)
  have hVo : IsOpen {p : ℂ × ℂ | c₀ - p.1.re ∈ Ioo s t} :=
    isOpen_Ioo.preimage (continuous_const.sub (continuous_re.comp continuous_fst))
  have hV := hB.contMDiffOn.continuousOn.isOpen_inter_preimage hVo
    (isOpen_Ioo.prod isOpen_interior : IsOpen (Ioo (-S₂) S₂ ×ˢ interior K₂))
  have hKV : pageBlock c₀ s' t' R ⊆ {p : ℂ × ℂ | c₀ - p.1.re ∈ Ioo s t} ∩
      F.pageFamily f c₀ ⁻¹' (Ioo (-S₂) S₂ ×ˢ interior K₂) := fun p hp => by
    refine ⟨Icc_subset_Ioo hs ht hp.1, abs_lt.1 ?_, hKK₂ ⟨_, ⟨hp.2.2, hp.1⟩, rfl⟩⟩
    exact (hS₁ p hp).trans_lt ((le_abs_self S₁).trans_lt (lt_add_one _))
  obtain ⟨C₂, hC₂, h₄⟩ := exists_lintegral_neg_le (he := F.isFrame) (u := u) hdir hn hv hv1 hb hV
    (hB.mono inter_subset_left) hκ.le (isCompact_pageBlock c₀ s' t' R) hKV hS₂.le
    (U := N ∩ U) (fun p hp => ⟨hp.2.1, hK₂N (interior_subset hp.2.2)⟩) (max D C₁) (0, 1)
  refine ⟨κ + C₁ + C₂ + m * C₂, by positivity, fun r hr z τ hzs hz hτ hm' => ?_⟩
  have hmC : 0 < m * C₂ := by positivity
  have hr0 : 0 ≤ r := by linarith
  have hm₁ := h₂ r (by linarith) z hzs hz hm'
  have hm₂ : mass F.isFrame u v r z (S₂ + 1) (N ∩ U) ≤ max D C₁ :=
    ((mass_mono hdir hv hzs hr0 inter_subset_left le_rfl (by positivity)).trans hm₁).trans
      (le_max_right D C₁)
  have h₅ := h₄ r (by linarith) z τ hzs hτ (fun p hp => h₃ 0 rfl r (by linarith) z
    ((hz _).mono hr0 (le_max_left _ _) inter_subset_right le_rfl (by positivity)) hm₂ _
    (abs_lt.2 hp.2.1).le _ (interior_subset hp.2.2))
    ((mass_mono hdir hv hzs hr0 subset_rfl (lt_add_one S₂).le (by positivity)).trans hm₂)
  calc _ ≤ ∫⁻ p in pageBlock c₀ s' t' R, ENNReal.ofReal m * ENNReal.ofReal
        (-boxForm (F.pageFamily f c₀) τ p ![(0, 1), J p (0, 1)]) := by
        refine setLIntegral_mono' (isCompact_pageBlock c₀ s' t' R).measurableSet fun p hp => ?_
        refine (ENNReal.ofReal_le_ofReal (h₁ τ p hp)).trans_eq ?_
        rw [ENNReal.ofReal_mul hm.le, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
    _ ≤ ENNReal.ofReal m * ENNReal.ofReal (C₂ / √r) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hm.le, ← mul_div_assoc]
        gcongr
        linarith

end SeibergWitten.HeegaardPlug.PlugField
