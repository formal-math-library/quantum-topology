/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.RectTransition
import Canon.Lemmas.Skein.Wall.Reparam

/-!
# Rectangles in a closed band lift to the strip

A closed band of a band family is an embedded annulus, the image of the strip `ℝ × [-1, 1]` whose
first variable is read modulo `1`.  A rectangle which lies in the band is simply connected, so it
lifts from the annulus to the strip, and the lift is as smooth as the rectangle.

## Main statements

* `Skein.exists_contMDiffAt_leftInverse_of_contMDiff`: a smooth map of the plane into a manifold
  has a left inverse near a point where its differential is injective.
* `Skein.IsBandFamily.exists_continuousOn_lift`: a continuous rectangle in a closed band lifts to
  the strip, with a given value at one point.
* `Skein.IsBandFamily.contDiffOn_of_lift`: a continuous lift of a smooth rectangle is smooth.
* `Skein.IsBandFamily.eq_of_lift_segment`: two lifts of one segment which agree in a point
  agree.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- **A local left inverse of an immersed plane.**  A smooth map of the plane into a manifold
whose differential is injective at the point `q₁` has a left inverse near `q₁`, defined on the
manifold and smooth at the image of `q₁`. -/
theorem exists_contMDiffAt_leftInverse_of_contMDiff [IsManifold I ∞ M] {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) {q₁ : ℝ × ℝ}
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g q₁)) :
    ∃ h : M → ℝ × ℝ, ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ h (g q₁) ∧ ∀ᶠ q in 𝓝 q₁, h (g q) = q := by
  -- the map is read on the rectangle translated so that its centre goes to `q₁`
  set p₁ : ℝ × ℝ := (1 / 2, 0) with hp₁
  set v : ℝ × ℝ := q₁ - p₁ with hv
  have hp₁R : p₁ ∈ bandRect := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hRn : bandRect ∈ 𝓝 p₁ :=
    prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => p + v) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hg' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => g (p + v)) := hg.comp hT
  have hpv : p₁ + v = q₁ := by simp [hv]
  have hinj' : Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => g (p + v)) bandRect p₁) := by
    rw [mfderivWithin_of_mem_nhds hRn]
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => g (p + v)) p₁ =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (p₁ + v)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p + v) p₁) :=
      mfderiv_comp p₁ (hg.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
    have hTd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p + v) p₁ =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id p₁).add_const v).fderiv
    rw [hcomp, hpv, hTd]
    exact hinj
  obtain ⟨h', hh', hleft⟩ := exists_contMDiffAt_leftInverse hg'.contMDiffOn hp₁R hinj'
  refine ⟨fun x => h' x + v, ?_, ?_⟩
  · have h1 : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ h' (g q₁) := by
      rw [← hpv]
      exact hh'
    exact hT.contMDiffAt.comp (g q₁) h1
  · have hleft' : ∀ᶠ p in 𝓝 p₁, h' (g (p + v)) = p := by
      rwa [nhdsWithin_eq_nhds.2 hRn] at hleft
    have htend : Tendsto (fun q : ℝ × ℝ => q - v) (𝓝 q₁) (𝓝 p₁) := by
      have h2 : Tendsto (fun q : ℝ × ℝ => q - v) (𝓝 q₁) (𝓝 (q₁ - v)) :=
        (continuous_id.sub continuous_const).tendsto q₁
      rwa [show q₁ - v = p₁ from by rw [← hpv]; simp] at h2
    filter_upwards [htend.eventually hleft'] with q hq
    simp only [sub_add_cancel] at hq
    rw [hq]
    simp

/-- **A rectangle in a closed band lifts to the strip**, with a given value at one point.  Let
`f` be a map of the rectangle `[0, 1] × [-1, 1]` into a Hausdorff manifold, continuous on the
rectangle, with values in the `i`-th band of a band family `b`, and let `q₀` be a point of the
strip `ℝ × [-1, 1]` with `b i q₀ = f p₀`.  Then `f = b i ∘ θ` on the rectangle for a map `θ` into
the strip which is continuous on the rectangle and takes the value `q₀` at `p₀`: the band is an
embedded annulus, and `f`, read in the annulus, lifts to the strip. -/
theorem IsBandFamily.exists_continuousOn_lift [T2Space M] (hb : IsBandFamily I b) (i : Fin n)
    {f : ℝ × ℝ → M} (hf : ContinuousOn f bandRect) (himg : f '' bandRect ⊆ band b i)
    {p₀ q₀ : ℝ × ℝ} (hp₀ : p₀ ∈ bandRect) (hq₀ : |q₀.2| ≤ 1) (h0 : b i q₀ = f p₀) :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, ContinuousOn θ bandRect ∧ θ p₀ = q₀ ∧
      ∀ p ∈ bandRect, |(θ p).2| ≤ 1 ∧ b i (θ p) = f p := by
  -- the retraction of the plane onto the rectangle
  let r : ℝ × ℝ → ℝ × ℝ := fun p => (max 0 (min 1 p.1), max (-1) (min 1 p.2))
  have hr : Continuous r :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hrmem : ∀ p, r p ∈ bandRect := fun p =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hrid : ∀ p ∈ bandRect, r p = p := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    show (max 0 (min 1 p.1), max (-1) (min 1 p.2)) = p
    rw [min_eq_right h2, max_eq_right h1, min_eq_right h4, max_eq_right h3]
  have hfr : Continuous (f ∘ r) := hf.comp_continuous hr hrmem
  -- the rectangle read in the annulus
  have hemb : IsClosedEmbedding (hb.annulus i) :=
    (hb.annulus i).continuous.isClosedEmbedding (hb.annulus_injective i)
  have hex : ∀ p : ℝ × ℝ, ∃ z : Circle × Icc (-1 : ℝ) 1, hb.annulus i z = f (r p) := fun p => by
    have hmem : f (r p) ∈ Set.range (hb.annulus i) := by
      rw [hb.range_annulus]
      exact himg ⟨r p, hrmem p, rfl⟩
    exact hmem
  choose Q hQ using hex
  have hQc : Continuous Q := by
    rw [hemb.isEmbedding.continuous_iff]
    have : hb.annulus i ∘ Q = f ∘ r := funext hQ
    rw [this]
    exact hfr
  have hQ₀ : Q p₀ = (Circle.exp (2 * Real.pi * q₀.1), ⟨q₀.2, abs_le.1 hq₀⟩) := by
    apply hb.annulus_injective i
    rw [hQ, hrid p₀ hp₀, hb.annulus_exp, ← h0]
  -- its first coordinate lifts from the circle to the line
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun p => (Q p).1, continuous_fst.comp hQc⟩ p₀ (2 * Real.pi * q₀.1) (by simp [hQ₀])
  have hF' : ∀ p, Circle.exp (F p) = (Q p).1 := fun p => congrFun hF p
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun p => (F p / (2 * Real.pi), ((Q p).2 : ℝ)), ?_, ?_, fun p hp => ⟨?_, ?_⟩⟩
  · exact ((F.continuous.div_const _).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp hQc))).continuousOn
  · show (F p₀ / (2 * Real.pi), ((Q p₀).2 : ℝ)) = q₀
    rw [hF0, hQ₀, mul_div_cancel_left₀ _ hpi]
  · exact abs_le.2 (Q p).2.2
  · have h1 := hb.annulus_exp i (F p / (2 * Real.pi)) (Q p).2
    rw [mul_div_cancel₀ _ hpi, hF'] at h1
    show b i (F p / (2 * Real.pi), ((Q p).2 : ℝ)) = f p
    rw [← h1, Prod.mk.eta, hQ, hrid p hp]

/-- **A continuous lift of a smooth rectangle to a closed band is smooth.**  If the map `f` of
the rectangle `[0, 1] × [-1, 1]` is smooth on the rectangle and `f = b i ∘ θ` there for a map `θ`
into the strip `ℝ × [-1, 1]` which is continuous on the rectangle, then `θ` is smooth on the
rectangle: near each point it is `f` followed by a local left inverse of the band. -/
theorem IsBandFamily.contDiffOn_of_lift [IsManifold I ∞ M] (hb : IsBandFamily I b) (i : Fin n)
    {f : ℝ × ℝ → M} (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect) {θ : ℝ × ℝ → ℝ × ℝ}
    (hθ : ContinuousOn θ bandRect) (h : ∀ p ∈ bandRect, |(θ p).2| ≤ 1 ∧ b i (θ p) = f p) :
    ContDiffOn ℝ ∞ θ bandRect := by
  intro p₁ hp₁
  obtain ⟨g, hg, hleft⟩ := exists_contMDiffAt_leftInverse_of_contMDiff (hb.1 i)
    (hb.2.2.1 i (θ p₁).1 (θ p₁).2 (h p₁ hp₁).1)
  have hev : ∀ᶠ p in 𝓝[bandRect] p₁, θ p = g (f p) := by
    filter_upwards [(hθ p₁ hp₁).eventually hleft, self_mem_nhdsWithin] with p hp hpm
    rw [← (h p hpm).2]
    exact hp.symm
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (g ∘ f) bandRect p₁ := by
    refine ContMDiffAt.comp_contMDiffWithinAt p₁ ?_ (hf p₁ hp₁)
    rw [← (h p₁ hp₁).2]
    exact hg
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h1).congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin hp₁)

/-- **Two lifts of one segment which agree in a point agree.** -/
theorem IsBandFamily.eq_of_lift_segment [T2Space M] (hb : IsBandFamily I b) (i : Fin n)
    {γ γ' : ℝ → M} (hγ : ContinuousOn γ (Icc (-1 : ℝ) 1)) (hγ' : ContinuousOn γ' (Icc (-1 : ℝ) 1))
    (hinj' : InjOn γ' (Icc (-1 : ℝ) 1)) (himg : γ '' Icc (-1 : ℝ) 1 ⊆ γ' '' Icc (-1 : ℝ) 1)
    {ϑ ϑ' : ℝ → ℝ × ℝ} (hϑ : ContinuousOn ϑ (Icc (-1 : ℝ) 1))
    (hϑ' : ContinuousOn ϑ' (Icc (-1 : ℝ) 1))
    (hl : ∀ s ∈ Icc (-1 : ℝ) 1, |(ϑ s).2| ≤ 1 ∧ b i (ϑ s) = γ s)
    (hl' : ∀ s ∈ Icc (-1 : ℝ) 1, |(ϑ' s).2| ≤ 1 ∧ b i (ϑ' s) = γ' s)
    {s₀ s₀' : ℝ} (hs₀ : s₀ ∈ Icc (-1 : ℝ) 1) (hs₀' : s₀' ∈ Icc (-1 : ℝ) 1) (h0 : ϑ s₀ = ϑ' s₀')
    {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1) (h : γ s = γ' s') :
    ϑ s = ϑ' s' := by
  set J : Set ℝ := Icc (-1 : ℝ) 1 with hJ
  -- the first segment read in the parameter of the second
  have hex : ∀ u ∈ J, ∃ u', u' ∈ J ∧ γ' u' = γ u := fun u hu => himg ⟨u, hu, rfl⟩
  choose! σ hσmem hσ using hex
  have hσeq : ∀ u ∈ J, ∀ u' ∈ J, γ u = γ' u' → σ u = u' := fun u hu u' hu' he =>
    hinj' (hσmem u hu) hu' ((hσ u hu).trans he)
  have hσc : ContinuousOn σ J := by
    have : CompactSpace J := isCompact_iff_compactSpace.1 isCompact_Icc
    have hemb : IsClosedEmbedding (J.domRestrict γ') :=
      (continuousOn_iff_continuous_domRestrict.1 hγ').isClosedEmbedding
        (injOn_iff_injective.1 hinj')
    rw [continuousOn_iff_continuous_domRestrict]
    let σ' : J → J := fun u => ⟨σ u, hσmem u u.2⟩
    have hσ' : Continuous σ' := by
      rw [hemb.isEmbedding.continuous_iff]
      have : J.domRestrict γ' ∘ σ' = J.domRestrict γ := funext fun u => hσ u u.2
      rw [this]
      exact continuousOn_iff_continuous_domRestrict.1 hγ
    exact continuous_subtype_val.comp hσ'
  -- the two lifts differ by an integer translation along the strip
  have hband : ∀ u ∈ J, (ϑ u).2 = (ϑ' (σ u)).2 ∧ ∃ k : ℤ, (ϑ' (σ u)).1 = (ϑ u).1 + k :=
    fun u hu => by
      obtain ⟨h1, h2⟩ := hl u hu
      obtain ⟨h3, h4⟩ := hl' (σ u) (hσmem u hu)
      exact (hb.2.2.2.1 i i _ _ _ _ h1 h3 (by rw [h2, h4, hσ u hu])).2
  have hint : ∀ u ∈ J, ∃ k : ℤ, (ϑ u).1 - (ϑ' (σ u)).1 = k := fun u hu => by
    obtain ⟨-, k, hk⟩ := hband u hu
    exact ⟨-k, by rw [hk]; push_cast; ring⟩
  have hdc : ContinuousOn (fun u => (ϑ u).1 - (ϑ' (σ u)).1) J :=
    (continuous_fst.comp_continuousOn hϑ).sub
      (continuous_fst.comp_continuousOn (hϑ'.comp hσc hσmem))
  have h1 := eq_of_continuousOn_of_forall_exists_intCast isPreconnected_Icc hdc hint hs hs₀
  have hσ0 : σ s₀ = s₀' := hσeq s₀ hs₀ s₀' hs₀' (by rw [← (hl s₀ hs₀).2, h0, (hl' s₀' hs₀').2])
  have hσs : σ s = s' := hσeq s hs s' hs' h
  simp only [hσ0, hσs, h0, sub_self] at h1
  have h2 := (hband s hs).1
  rw [hσs] at h2
  exact Prod.ext (sub_eq_zero.1 h1) h2

end Skein
