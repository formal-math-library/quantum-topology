import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.GermStraightening
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArc

/-!
# Disjoint arcs in the half plane with the same ends

Two systems of disjoint arcs in the closed half plane with the same ends and, near them, the same
points are carried onto
each other by a motion with compact support in the open half plane. The shortest arc of both is
moved to its semicircle, and the rest lies outside that semicircle.
-/

noncomputable section

open Complex Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- A diffeomorphism that keeps all heights, fixes the axis and is supported as near a foot of an
arc as desired makes the arc follow there a circle about a point of the axis. -/
lemma exists_diffeomorph_foot {u : ℝ → ℂ} (hu : IsHalfPlaneArc u) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) {m : ℝ} (hm : (u t₀).re ≠ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ H G : ℂ → ℂ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ G ∧ LeftInverse G H ∧ RightInverse G H ∧
      (∀ z, (H z).im = z.im) ∧ (∀ z : ℂ, z.im = 0 → H z = z) ∧
      (∀ z : ℂ, ε ≤ |z.re - (u t₀).re| → H z = z) ∧
      ∀ᶠ t in 𝓝 t₀, ‖H (u t) - m‖ = |(u t₀).re - m| := by
  obtain ⟨U, hU, hsub, hus⟩ := hu.smooth
  have htI : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have him : (u t₀).im = 0 := by
    rcases ht₀ with rfl | rfl
    exacts [hu.im_zero, hu.im_one]
  have htr : (deriv u t₀).im ≠ 0 := by
    rcases ht₀ with rfl | rfl
    exacts [hu.transverse_zero, hu.transverse_one]
  obtain ⟨g, W, hW, hW0, hg, hg0, hev⟩ := exists_graph_of_transverse hU (hsub htI) hus him htr
  set d := (u t₀).re - m
  have hd : d ≠ 0 := sub_ne_zero.2 hm
  set g' : ℝ → ℝ := fun y => m + d * √(1 - (y / d) ^ 2)
  set W' := W ∩ {y | 0 < 1 - (y / d) ^ 2}
  have hg' : ContDiffOn ℝ ∞ g' W' := fun y hy =>
    (contDiffAt_const.add (contDiffAt_const.mul
      ((contDiffAt_const.sub ((contDiffAt_id.div_const d).pow 2)).sqrt
        hy.2.ne'))).contDiffWithinAt
  obtain ⟨H, G, hH, hG, hGH, hHG, himH, hfix, hgerm⟩ := exists_diffeomorph_germ (g' := g')
    (hW.inter (isOpen_lt continuous_const (by fun_prop)))
    (show (0 : ℝ) ∈ W' from ⟨hW0, by simp⟩) (hg.mono inter_subset_left) hg'
    (by simp [g', d, hg0]) hε
  refine ⟨H, G, hH, hG, hGH, hHG, himH, fun z hz => hfix z (.inr hz),
    fun z hz => hfix z (.inl (by rwa [hg0])), ?_⟩
  have him0 : Tendsto (fun t => (u t).im) (𝓝 t₀) (𝓝 0) := by
    have := (continuous_im.continuousAt.comp (hu.contDiffAt htI).continuousAt).tendsto
    simpa [him, comp_def] using this
  have hpos : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < 1 - (y / d) ^ 2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp)
  filter_upwards [hev, him0.eventually (hgerm.and hpos)] with t ht ⟨h1, h2⟩
  rw [ht, h1]
  have e : ((g' (u t).im : ℝ) : ℂ) + (u t).im * I - m =
      ((d * √(1 - ((u t).im / d) ^ 2) : ℝ) : ℂ) + (u t).im * I := by
    simp only [g']; push_cast; ring
  rw [e, Complex.norm_add_mul_I, mul_pow, Real.sq_sqrt h2.le, ← Real.sqrt_sq_eq_abs]
  congr 1
  field_simp
  ring

/-- An arc whose ends are inside a circle about a point of the axis and an arc that avoids this
circle: all of the arc is inside, and likewise outside. -/
lemma IsHalfPlaneArc.norm_lt_iff {u : ℝ → ℂ} (hu : IsHalfPlaneArc u) {m c : ℝ}
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - m‖ ≠ c) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖u s - m‖ < c ↔ ‖u t - m‖ < c := by
  have key : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → ‖u a - m‖ < c →
      ‖u b - m‖ < c := fun {a b} ha hb h => by
    by_contra hn
    obtain ⟨x, hx, hxc⟩ := (convex_Icc (0 : ℝ) 1).isPreconnected.intermediate_value ha hb
      ((hu.continuousOn.sub continuousOn_const).norm) ⟨h.le, not_lt.1 hn⟩
    exact hne x hx hxc
  exact ⟨key hs ht, key ht hs⟩

/-- Points of an injective compact arc that tend to one of its points have parameters tending to
that of the point. -/
lemma eventually_exists_param {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (hinj : InjOn u (Icc 0 1))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {α : Type*} {l : Filter α} {w : α → ℂ}
    (hw : Tendsto w l (𝓝 (u t₀))) (hmem : ∀ᶠ a in l, w a ∈ u '' Icc 0 1) {P : ℝ → Prop}
    (hP : ∀ᶠ s in 𝓝[Icc 0 1] t₀, P s) :
    ∀ᶠ a in l, ∃ s ∈ Icc (0 : ℝ) 1, u s = w a ∧ P s := by
  obtain ⟨N, hN, hNP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hP
  obtain ⟨O, hON, hO, htO⟩ := mem_nhds_iff.1 hN
  have hK : IsCompact (u '' (Icc 0 1 \ O)) :=
    (isCompact_Icc.diff hO).image_of_continuousOn (hu.mono sdiff_subset)
  have hne : u t₀ ∉ u '' (Icc 0 1 \ O) := fun ⟨s, hs, e⟩ =>
    hs.2 ((hinj hs.1 ht₀ e).symm ▸ htO)
  filter_upwards [hmem, hw.eventually (hK.isClosed.isOpen_compl.mem_nhds hne)] with a ha hna
  obtain ⟨s, hs, e⟩ := ha
  exact ⟨s, hs, e, hNP ⟨hON (not_not.1 fun h => hna ⟨s, ⟨hs, h⟩, e⟩), hs⟩⟩

/-- An arc and the arc run backwards have the same points. -/
lemma image_comp_one_sub (u : ℝ → ℂ) : (fun t => u (1 - t)) '' Icc 0 1 = u '' Icc 0 1 := by
  rw [show (fun t => u (1 - t)) = u ∘ fun t => 1 - t from rfl, image_comp,
    image_const_sub_Icc]
  simp

/-- An arc that follows near its ends the circle on them is carried onto the semicircle, in
whichever direction it runs. -/
lemma IsHalfPlaneArc.exists_motion_semicircle' {u : ℝ → ℂ} (hu : IsHalfPlaneArc u) {m c : ℝ}
    (hc : 0 < c) (hends : u 0 = ((m - c : ℝ) : ℂ) ∧ u 1 = ((m + c : ℝ) : ℂ) ∨
      u 0 = ((m + c : ℝ) : ℂ) ∧ u 1 = ((m - c : ℝ) : ℂ))
    (g0 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ‖u t - m‖ = c) (g1 : ∀ᶠ t in 𝓝[≤] (1 : ℝ), ‖u t - m‖ = c) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ upperHalfSet ∧
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ T.toFun 1 '' (u '' Icc 0 1) = semicircle m c := by
  rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact hu.exists_motion_semicircle hc h0 h1
      (g0.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))
      (g1.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self))
  · rw [← image_comp_one_sub u]
    have hflip : ∀ a : ℝ, Tendsto (fun t => 1 - t) (𝓝 a) (𝓝 (1 - a)) := fun a =>
      (continuous_const.sub continuous_id).tendsto a
    refine hu.reverse.exists_motion_semicircle hc (by simpa using h1) (by simpa using h0) ?_ ?_
    · refine Tendsto.eventually (f := fun t : ℝ => 1 - t) ?_ g1
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (hflip 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact show 1 - t ≤ 1 by linarith [show 0 < t from ht]
    · refine Tendsto.eventually (f := fun t : ℝ => 1 - t) ?_ g0
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (hflip 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact show 0 ≤ 1 - t by linarith [show t < 1 from ht]

/-- Two systems of disjoint arcs in the half plane with the same ends and, near them, the same
points are carried onto each other by a motion with compact support in the open half plane. -/
theorem exists_motion_halfPlaneArcs : ∀ (n : ℕ) (u v : Fin n → ℝ → ℂ),
    (∀ i, IsHalfPlaneArc (u i)) → (∀ i, IsHalfPlaneArc (v i)) →
    Pairwise (Disjoint on fun i => u i '' Icc 0 1) →
    Pairwise (Disjoint on fun i => v i '' Icc 0 1) →
    (∀ i, v i 0 = u i 0) → (∀ i, v i 1 = u i 1) →
    (∀ i, ∀ᶠ t in 𝓝[≥] (0 : ℝ), v i t ∈ u i '' Icc 0 1) →
    (∀ i, ∀ᶠ t in 𝓝[≤] (1 : ℝ), v i t ∈ u i '' Icc 0 1) →
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ upperHalfSet ∧
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ ∀ i, T.toFun 1 '' (u i '' Icc 0 1) = v i '' Icc 0 1
  | 0, _, _, _, _, _, _, _, _, _, _ =>
    ⟨LinkMotion.refl (J := 𝓘(ℝ, ℂ)) (M := ℂ), ∅, isCompact_empty, empty_subset _,
      fun _ _ _ => rfl, fun i => Fin.elim0 i⟩
  | n + 1, u, v, hu, hv, hdu, hdv, huv0, huv1, he0, he1 => by
    have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    -- the shortest arc
    obtain ⟨i₀, hmin⟩ := Finite.exists_min fun i => |(u i 1).re - (u i 0).re|
    set m := ((u i₀ 0).re + (u i₀ 1).re) / 2 with hm
    set c := |(u i₀ 1).re - (u i₀ 0).re| / 2 with hcdef
    have hne01 : (u i₀ 0).re ≠ (u i₀ 1).re := fun e => zero_ne_one
      ((hu i₀).injOn hmem0 hmem1 (Complex.ext e (by rw [(hu i₀).im_zero, (hu i₀).im_one])))
    have hc : 0 < c := half_pos (abs_pos.2 (sub_ne_zero.2 hne01.symm))
    have hdist0 : |(u i₀ 0).re - m| = c := by
      rw [hm, hcdef, abs_sub_comm (u i₀ 1).re,
        show (u i₀ 0).re - ((u i₀ 0).re + (u i₀ 1).re) / 2 =
          ((u i₀ 0).re - (u i₀ 1).re) / 2 by ring, abs_div, abs_two]
    have hdist1 : |(u i₀ 1).re - m| = c := by
      rw [hm, hcdef, show (u i₀ 1).re - ((u i₀ 0).re + (u i₀ 1).re) / 2 =
          ((u i₀ 1).re - (u i₀ 0).re) / 2 by ring, abs_div, abs_two]
    -- make it follow the circle near its feet
    obtain ⟨H₁, G₁, hH₁, hG₁, hGH₁, hHG₁, him₁, hax₁, hfar₁, hg₁⟩ :=
      exists_diffeomorph_foot (hu i₀) (t₀ := 0) (.inl rfl) (m := m) (fun e => by
        rw [e, sub_self, abs_zero] at hdist0
        exact hc.ne hdist0) hc
    have hu₁ : IsHalfPlaneArc (H₁ ∘ u i₀) := (hu i₀).map hH₁ hG₁ hGH₁
      (fun z hz => by rwa [him₁]) fun z _ => Eventually.of_forall him₁
    have hu₁1 : (H₁ ∘ u i₀) 1 = u i₀ 1 := hax₁ _ (hu i₀).im_one
    obtain ⟨H₂, G₂, hH₂, hG₂, hGH₂, hHG₂, him₂, hax₂, hfar₂, hg₂⟩ :=
      exists_diffeomorph_foot hu₁ (t₀ := 1) (.inr rfl) (m := m) (fun e => by
        rw [hu₁1] at e
        rw [e, sub_self, abs_zero] at hdist1
        exact hc.ne hdist1) hc
    rw [hu₁1] at hfar₂ hg₂
    rw [hdist1] at hg₂
    rw [hdist0] at hg₁
    set H := H₂ ∘ H₁
    set G := G₁ ∘ G₂
    have hH : ContDiff ℝ ∞ H := hH₂.comp hH₁
    have hG : ContDiff ℝ ∞ G := hG₁.comp hG₂
    have hGH : LeftInverse G H := hGH₂.comp hGH₁
    have hHG : RightInverse G H := hHG₂.comp hHG₁
    have himH : ∀ z, (H z).im = z.im := fun z => (him₂ _).trans (him₁ z)
    have himG : ∀ z, (G z).im = z.im := fun z => by
      conv_rhs => rw [← hHG z]
      exact (himH (G z)).symm
    have haxH : ∀ z : ℂ, z.im = 0 → H z = z := fun z hz => by
      show H₂ (H₁ z) = z
      rw [hax₁ z hz, hax₂ z hz]
    have hmapH : ∀ w, IsHalfPlaneArc w → IsHalfPlaneArc (H ∘ w) := fun w hw =>
      hw.map hH hG hGH (fun z hz => by rwa [himH]) fun z _ => Eventually.of_forall himH
    have hfoot0 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ‖H (u i₀ t) - m‖ = c := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      have hc₁ : ContinuousAt (fun t => (H₁ (u i₀ t)).re) 0 := continuous_re.continuousAt.comp
        (hH₁.continuous.continuousAt.comp ((hu i₀).contDiffAt hmem0).continuousAt)
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), c ≤ |(H₁ (u i₀ t)).re - (u i₀ 1).re| := by
        refine ((hc₁.sub continuousAt_const).abs.eventually (lt_mem_nhds ?_)).mono fun t ht => ht.le
        show c < |(H₁ (u i₀ 0)).re - (u i₀ 1).re|
        rw [hax₁ _ (hu i₀).im_zero, abs_sub_comm]
        linarith
      filter_upwards [hg₁, hnear] with t h1 h2
      show ‖H₂ (H₁ (u i₀ t)) - m‖ = c
      rw [hfar₂ _ h2, h1]
    have hfoot1 : ∀ᶠ t in 𝓝[≤] (1 : ℝ), ‖H (u i₀ t) - m‖ = c :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hg₂
    have hends : ∀ w : ℝ → ℂ, w 0 = u i₀ 0 → w 1 = u i₀ 1 →
        w 0 = ((m - c : ℝ) : ℂ) ∧ w 1 = ((m + c : ℝ) : ℂ) ∨
          w 0 = ((m + c : ℝ) : ℂ) ∧ w 1 = ((m - c : ℝ) : ℂ) := by
      intro w h0 h1
      have hr : ∀ {z : ℂ} {x : ℝ}, z.im = 0 → z.re = x → z = (x : ℂ) := fun h h' =>
        Complex.ext (by simpa using h') (by simpa using h)
      rw [h0, h1]
      rcases le_total (u i₀ 0).re (u i₀ 1).re with h | h
      · rw [abs_of_nonneg (sub_nonneg.2 h)] at hcdef
        exact .inl ⟨hr (hu i₀).im_zero (by linarith), hr (hu i₀).im_one (by linarith)⟩
      · rw [abs_of_nonpos (sub_nonpos.2 h)] at hcdef
        exact .inr ⟨hr (hu i₀).im_zero (by linarith), hr (hu i₀).im_one (by linarith)⟩
    -- near the feet the two systems have the same points
    have htend : ∀ (w : ℝ → ℂ) (z : ℂ) (t₀ : ℝ) (S : Set ℝ), IsHalfPlaneArc w →
        t₀ ∈ Icc (0 : ℝ) 1 → w t₀ = z → Tendsto w (𝓝[S] t₀) (𝓝 z) := fun w z t₀ S hw ht hz =>
      hz ▸ (hw.contDiffAt ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle0 : 𝓝[Icc (0 : ℝ) 1] (0 : ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Icc_subset_Ici_self
    have hle1 : 𝓝[Icc (0 : ℝ) 1] (1 : ℝ) ≤ 𝓝[≤] 1 := nhdsWithin_mono _ Icc_subset_Iic_self
    -- carry it to the semicircle in both systems
    obtain ⟨Tu, Ku, hKu, hKuH, hTuf, hTu⟩ := (hmapH _ (hu i₀)).exists_motion_semicircle' hc
      (hends (H ∘ u i₀) (haxH _ (hu i₀).im_zero) (haxH _ (hu i₀).im_one)) hfoot0 hfoot1
    obtain ⟨Tv, Kv, hKv, hKvH, hTvf, hTv⟩ := (hmapH _ (hv i₀)).exists_motion_semicircle' hc
      (hends (H ∘ v i₀) ((haxH _ (hv i₀).im_zero).trans (huv0 i₀))
        ((haxH _ (hv i₀).im_one).trans (huv1 i₀)))
      ((eventually_exists_param (hu i₀).continuousOn (hu i₀).injOn hmem0
        (htend _ _ 0 _ (hv i₀) hmem0 (huv0 i₀)) (he0 i₀)
        (hfoot0.filter_mono hle0)).mono fun t ⟨s, _, hs, hP⟩ => by
          show ‖H (v i₀ t) - m‖ = c
          rw [← hs, hP])
      ((eventually_exists_param (hu i₀).continuousOn (hu i₀).injOn hmem1
        (htend _ _ 1 _ (hv i₀) hmem1 (huv1 i₀)) (he1 i₀)
        (hfoot1.filter_mono hle1)).mono fun t ⟨s, _, hs, hP⟩ => by
          show ‖H (v i₀ t) - m‖ = c
          rw [← hs, hP])
    set u₂ : Fin (n + 1) → ℝ → ℂ := fun j => Tu.toFun 1 ∘ (H ∘ u j)
    set v₂ : Fin (n + 1) → ℝ → ℂ := fun j => Tv.toFun 1 ∘ (H ∘ v j)
    have hu₂ : ∀ j, IsHalfPlaneArc (u₂ j) := fun j => (hmapH _ (hu j)).map_motion hKu hKuH hTuf 1
    have hv₂ : ∀ j, IsHalfPlaneArc (v₂ j) := fun j => (hmapH _ (hv j)).map_motion hKv hKvH hTvf 1
    have himg : ∀ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (w : ℝ → ℂ),
        (T.toFun 1 ∘ (H ∘ w)) '' Icc 0 1 = T.toFun 1 '' (H '' (w '' Icc 0 1)) := fun T w => by
      rw [image_comp, image_comp]
    have hdu₂ : Pairwise (Disjoint on fun j => u₂ j '' Icc 0 1) := fun a b hab => by
      simp only [Function.onFun, u₂, himg]
      exact ((hdu hab).image hGH.injective.injOn (subset_univ _) (subset_univ _)).image
        (LeftInverse.injective (Tu.left_inv 1)).injOn (subset_univ _) (subset_univ _)
    have hdv₂ : Pairwise (Disjoint on fun j => v₂ j '' Icc 0 1) := fun a b hab => by
      simp only [Function.onFun, v₂, himg]
      exact ((hdv hab).image hGH.injective.injOn (subset_univ _) (subset_univ _)).image
        (LeftInverse.injective (Tv.left_inv 1)).injOn (subset_univ _) (subset_univ _)
    have hsemiu : u₂ i₀ '' Icc 0 1 = semicircle m c := by
      rw [image_comp]; exact hTu
    have hsemiv : v₂ i₀ '' Icc 0 1 = semicircle m c := by
      rw [image_comp]; exact hTv
    -- the other arcs are outside it
    have hout : ∀ (w : Fin (n + 1) → ℝ → ℂ), (∀ j, IsHalfPlaneArc (w j)) →
        Pairwise (Disjoint on fun j => w j '' Icc 0 1) → w i₀ '' Icc 0 1 = semicircle m c →
        (∀ j, w j 0 = u j 0) → (∀ j, w j 1 = u j 1) →
        ∀ j, j ≠ i₀ → ∀ t ∈ Icc (0 : ℝ) 1, c < ‖w j t - m‖ := by
      intro w hw hdw hws h0 h1 j hj t ht
      have hne : ∀ s ∈ Icc (0 : ℝ) 1, ‖w j s - m‖ ≠ c := fun s hs e => by
        refine (hdw hj).le_bot ⟨mem_image_of_mem _ hs, ?_⟩
        show w j s ∈ w i₀ '' Icc 0 1
        rw [hws]
        refine ⟨?_, e⟩
        rcases hs.1.eq_or_lt with r | r
        · rw [← r, (hw j).im_zero]
        rcases hs.2.eq_or_lt with r' | r'
        · rw [r', (hw j).im_one]
        · exact ((hw j).im_pos s ⟨r, r'⟩).le
      refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne t ht).symm
      have a0 := ((hw j).norm_lt_iff hne ht hmem0).1 hlt
      have a1 := ((hw j).norm_lt_iff hne ht hmem1).1 hlt
      rw [h0] at a0
      rw [h1] at a1
      have b0 := abs_lt.1 ((abs_re_le_norm _).trans_lt a0)
      have b1 := abs_lt.1 ((abs_re_le_norm _).trans_lt a1)
      simp only [sub_re, ofReal_re] at b0 b1
      have := hmin j
      rcases abs_choice ((u j 1).re - (u j 0).re) with r | r <;> rw [r] at this <;>
        linarith [hcdef]
    have hu₂0 : ∀ j, u₂ j 0 = u j 0 := fun j => by
      show Tu.toFun 1 (H (u j 0)) = _
      rw [haxH _ (hu j).im_zero]
      exact (eventually_toFun_eq hKu hKuH hTuf 1 (hu j).im_zero.le).self_of_nhds
    have hu₂1 : ∀ j, u₂ j 1 = u j 1 := fun j => by
      show Tu.toFun 1 (H (u j 1)) = _
      rw [haxH _ (hu j).im_one]
      exact (eventually_toFun_eq hKu hKuH hTuf 1 (hu j).im_one.le).self_of_nhds
    have hgerm : ∀ (j : Fin (n + 1)) (t₀ : ℝ) (S : Set ℝ), t₀ ∈ Icc (0 : ℝ) 1 → (u j t₀).im = 0 →
        v j t₀ = u j t₀ → (∀ᶠ t in 𝓝[S] t₀, v j t ∈ u j '' Icc 0 1) →
        v₂ j t₀ = u₂ j t₀ ∧ ∀ᶠ t in 𝓝[S] t₀, v₂ j t ∈ u₂ j '' Icc 0 1 := by
      intro j t₀ S ht hu0 heq hmem
      have hA : ∀ᶠ t in 𝓝 t₀, u₂ j t = H (u j t) :=
        ((hmapH _ (hu j)).contDiffAt ht).continuousAt.eventually
          (eventually_toFun_eq hKu hKuH hTuf 1 (z := (H ∘ u j) t₀) (by simp [himH, hu0]))
      have hB : ∀ᶠ t in 𝓝 t₀, v₂ j t = H (v j t) :=
        ((hmapH _ (hv j)).contDiffAt ht).continuousAt.eventually
          (eventually_toFun_eq hKv hKvH hTvf 1 (z := (H ∘ v j) t₀) (by simp [himH, heq, hu0]))
      refine ⟨by rw [hB.self_of_nhds, hA.self_of_nhds, heq], ?_⟩
      filter_upwards [eventually_exists_param (hu j).continuousOn (hu j).injOn ht
        (htend _ _ t₀ S (hv j) ht heq) hmem (hA.filter_mono nhdsWithin_le_nhds),
        hB.filter_mono nhdsWithin_le_nhds] with t ⟨s, hs, e, hsA⟩ hb
      exact ⟨s, hs, by rw [hsA, hb, e]⟩
    have hv₂0 : ∀ j, v₂ j 0 = u j 0 := fun j =>
      ((hgerm j 0 (Ici 0) hmem0 (hu j).im_zero (huv0 j) (he0 j)).1).trans (hu₂0 j)
    have hv₂1 : ∀ j, v₂ j 1 = u j 1 := fun j =>
      ((hgerm j 1 (Iic 1) hmem1 (hu j).im_one (huv1 j) (he1 j)).1).trans (hu₂1 j)
    set others : Set ℂ := ⋃ j : Fin n,
      (u₂ (i₀.succAbove j) '' Icc 0 1 ∪ v₂ (i₀.succAbove j) '' Icc 0 1)
    have hothers : ∀ z ∈ others, c < ‖z - m‖ := by
      intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      rcases hj with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact hout u₂ hu₂ hdu₂ hsemiu hu₂0 hu₂1 _ (Fin.succAbove_ne i₀ j) t ht
      · exact hout v₂ hv₂ hdv₂ hsemiv hv₂0 hv₂1 _ (Fin.succAbove_ne i₀ j) t ht
    have hcpt : IsCompact others := isCompact_iUnion fun j =>
      (isCompact_Icc.image_of_continuousOn (hu₂ (i₀.succAbove j)).continuousOn).union
        (isCompact_Icc.image_of_continuousOn (hv₂ (i₀.succAbove j)).continuousOn)
    obtain ⟨ρ, hρ, hρle⟩ := hcpt.exists_forall_le' (f := fun z : ℂ => ‖z - (m : ℂ)‖)
      ((continuous_id.sub continuous_const).norm.continuousOn) hothers
    obtain ⟨e, e', he, he', hem, hem', hl, hr, hefix⟩ := exists_embedding_outside (m := m) hc hρ
    obtain ⟨T₀, K₀, hK₀, hK₀H, hT₀f, hT₀⟩ := exists_motion_halfPlaneArcs n
      (fun j => u₂ (i₀.succAbove j)) (fun j => v₂ (i₀.succAbove j))
      (fun j => hu₂ _) (fun j => hv₂ _)
      (fun a b hab => hdu₂ (fun h => hab (Fin.succAbove_right_injective h)))
      (fun a b hab => hdv₂ (fun h => hab (Fin.succAbove_right_injective h)))
      (fun j => (hgerm _ 0 (Ici 0) hmem0 (hu _).im_zero (huv0 _) (he0 _)).1)
      (fun j => (hgerm _ 1 (Iic 1) hmem1 (hu _).im_one (huv1 _) (he1 _)).1)
      (fun j => (hgerm _ 0 (Ici 0) hmem0 (hu _).im_zero (huv0 _) (he0 _)).2)
      (fun j => (hgerm _ 1 (Iic 1) hmem1 (hu _).im_one (huv1 _) (he1 _)).2)
    obtain ⟨T₂, hT₂f, hT₂⟩ := exists_motion_conj isOpen_upperHalfSet
      (isOpen_upperHalfSet.inter (isOpen_lt continuous_const (by fun_prop)))
      he he' hem hem' hl hr T₀ hK₀ hK₀H hT₀f
    have hK₂ : IsCompact (e '' K₀) := hK₀.image_of_continuousOn (he.continuousOn.mono hK₀H)
    have hK₂V : e '' K₀ ⊆ upperHalfSet ∩ {z | c < ‖z - m‖} :=
      image_subset_iff.2 fun x hx => hem (hK₀H hx)
    have hsame : ∀ j : Fin n, ∀ y ∈ u₂ (i₀.succAbove j) '' Icc 0 1,
        T₂.toFun 1 y = T₀.toFun 1 y := by
      intro j y hy
      have hy' : T₀.toFun 1 y ∈ v₂ (i₀.succAbove j) '' Icc 0 1 := by
        rw [← hT₀ j]; exact mem_image_of_mem _ hy
      by_cases him : 0 < y.im
      · have hey : e y = y := hefix y him (hρle y (mem_iUnion.2 ⟨j, .inl hy⟩))
        have h := hT₂ 1 y him
        rw [hey] at h
        rw [h]
        exact hefix _ (im_toFun_pos hK₀H hT₀f 1 him) (hρle _ (mem_iUnion.2 ⟨j, .inr hy'⟩))
      · rw [hT₂f 1 y fun h => him (hK₂V h).1, hT₀f 1 y fun h => him (hK₀H h)]
    set M := (Tu.trans T₂).trans Tv.symm
    set K := Ku ∪ e '' K₀ ∪ Kv
    have hMfix : ∀ τ, ∀ x ∉ K, M.toFun τ x = x := fun τ x hx => by
      simp only [K, mem_union, not_or] at hx
      show Tv.invFun τ (T₂.toFun τ (Tu.toFun τ x)) = x
      rw [hTuf τ x hx.1.1, hT₂f τ x hx.1.2]
      conv_lhs => rw [← hTvf τ x hx.2]
      exact Tv.left_inv τ x
    obtain ⟨T, hTf, hT⟩ := exists_motion_conj isOpen_univ isOpen_univ (e := G) (e' := H)
      hG.contDiffOn hH.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _) (fun x _ => hHG x)
      (fun x _ => hGH x) M ((hKu.union hK₂).union hKv) (subset_univ _) hMfix
    refine ⟨T, G '' K, ((hKu.union hK₂).union hKv).image hG.continuous, ?_, hTf, fun i => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      show 0 < (G x).im
      rw [himG]
      rcases hx with (hx | hx) | hx
      exacts [hKuH hx, (hK₂V hx).1, hKvH hx]
    have hkey : T₂.toFun 1 '' (u₂ i '' Icc 0 1) = v₂ i '' Icc 0 1 := by
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [hsemiu, hsemiv]
        refine (image_congr fun y hy => hT₂f 1 y fun h => ?_).trans (image_id' _)
        exact (hK₂V h).2.ne' hy.2
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [image_congr (hsame j)]
        exact hT₀ j
    have hstep : ∀ x, T.toFun 1 x = G (M.toFun 1 (H x)) := fun x => by
      conv_lhs => rw [← hGH x]
      exact hT 1 (H x) (mem_univ _)
    calc T.toFun 1 '' (u i '' Icc 0 1)
        = G '' (Tv.invFun 1 '' (T₂.toFun 1 '' (u₂ i '' Icc 0 1))) := by
          simp only [u₂, himg, image_image, hstep]; rfl
      _ = v i '' Icc 0 1 := by
          rw [hkey]
          simp only [v₂, himg, image_image, Tv.left_inv, hGH _]

end Canon.PlaneCurves

end
