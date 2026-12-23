/-
A deck transformation turning inside a window crosses one which is long over a translate of it.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Rectangle
import Canon.Lemmas.Surface.FlatCover.Crossing.Assembly

/-!
# Windows

A window is a natural rectangle whose base lies on a horizontal leaf separated by `β` such that
both ends of `β` are between two complete vertical leaves through the base.  Every horizontal
leaf across the window is then separated and has both ends between the same two leaves.  So if
`α` separates the vertical leaves through two points of a horizontal leaf and this leaf crosses a
translate of the window between the two points, then every periodic line of `α` meets a translate
of every one of `β`.

* `StandardForms.CurveGraph.separates_across_window`: the leaves across a window.
* `StandardForms.CurveGraph.inter_nonempty_of_window`: the crossing.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X]
  {D : FlatCover G X} {γ : G} {l p mp mn : ℝ → X} {F : ℂ → X} {xl xr yb yt : ℝ}

/-- A leaf across a window, on either side of the base, is separated. -/
theorem separates_across_window (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ)
    (hp : D.IsHSeg p univ) (hsep : Separates γ (range p)) (hyb : yb < 0) (hyt : 0 < yt)
    (hF : IsNatural D.charts F (Ioo xl xr ×ℂ Ioo yb yt))
    (hFp : ∀ x ∈ Ioo xl xr, F (x : ℂ) = p x) {bp bn : ℝ} (hbp : bp ∈ Ioo 0 xr)
    (hbn : bn ∈ Ioo xl 0) (hmp : D.IsVSeg mp univ) (hmp0 : mp 0 = p bp)
    (hmn : D.IsVSeg mn univ) (hmn0 : mn 0 = p bn) (hbep : EndsBeside γ (range mp) (p 0))
    (hben : EndsBeside γ (range mn) (p 0)) {b : ℝ} (hb : b ∈ Ioo yb yt)
    (hl : D.IsHSeg l univ) (he : F ((b : ℂ) * I) ∈ range l) : Separates γ (range l) := by
  rcases lt_trichotomy b 0 with hneg | rfl | hpos
  · -- the window turned by a half turn
    have hF' : IsNatural D.charts (fun z => F (-z)) (Ioo (-xr) (-xl) ×ℂ Ioo (-yt) (-yb)) := by
      have := hF.comp_affine (-1) 0 (U := Ioo (-xr) (-xl) ×ℂ Ioo (-yt) (-yb)) fun z hz => by
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith
      simpa using this
    have hp' : D.IsHSeg (fun x => p (-x)) univ := by
      simpa using hp.comp_affine (-1) 0 (mapsTo_univ univ univ)
    refine separates_of_natural_rectangle P hγ hp' ?_ (neg_lt_zero.2 hyt) hF' (fun x hx => ?_)
      (bp := -bn) (bn := -bp) ⟨neg_pos.2 hbn.2, neg_lt_neg hbn.1⟩
      ⟨neg_lt_neg hbp.2, neg_lt_zero.2 hbp.1⟩ hmn (by simpa using hmn0) hmp (by simpa using hmp0)
      (by simpa using hben) (by simpa using hbep) (a := -b)
      ⟨neg_pos.2 hneg, neg_lt_neg hb.1⟩ hl (by simpa using he)
    · have e : range (fun x => p (-x)) = range p := neg_surjective.range_comp p
      rwa [e]
    · rw [← hFp (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
      simp
  · have e : range l = range p := by
      refine hl.range_eq hp ⟨_, he, 0, ?_⟩
      rw [← hFp 0 ⟨hbn.1.trans hbn.2, hbp.1.trans hbp.2⟩]
      simp
    rwa [e]
  · exact separates_of_natural_rectangle P hγ hp hsep hyb hF hFp hbp hbn hmp hmp0 hmn hmn0 hbep
      hben ⟨hpos, hb.2⟩ hl he

/-- **Crossing through a window.** Let `β` turn inside a window, and let `α` separate the vertical
leaves through `l 0` and `l a` where the leaf `l` runs through a translate of the window between
these points. Then the periodic lines of `α` meet translates of those of `β`. -/
theorem inter_nonempty_of_window (P : D.IsIrreducible) {α β δ : G} (hp : D.IsHSeg p univ)
    (hsep : Separates β (range p)) (hyb : yb < 0) (hyt : 0 < yt)
    (hF : IsNatural D.charts F (Ioo xl xr ×ℂ Ioo yb yt))
    (hFp : ∀ x ∈ Ioo xl xr, F (x : ℂ) = p x) {bp bn : ℝ} (hbp : bp ∈ Ioo 0 xr)
    (hbn : bn ∈ Ioo xl 0) (hmp : D.IsVSeg mp univ) (hmp0 : mp 0 = p bp)
    (hmn : D.IsVSeg mn univ) (hmn0 : mn 0 = p bn) (hbep : EndsBeside β (range mp) (p 0))
    (hben : EndsBeside β (range mn) (p 0)) (hl : D.IsHSeg l univ) {m₀ m₁ : ℝ → X} {a : ℝ}
    (hm₀ : D.IsVSeg m₀ univ) (hm₁ : D.IsVSeg m₁ univ) (e₀ : m₀ 0 = l 0) (e₁ : m₁ 0 = l a)
    (t₀ : Separates α (range m₀)) (t₁ : Separates α (range m₁)) {b : ℝ} (hb : b ∈ Ioo yb yt)
    (hin : ∀ x ∈ Icc bn bp, ∃ u ∈ Ioo 0 a, δ • F ((x : ℂ) + b * I) = l u) {L L' : ℝ → X}
    (hL : Continuous L) (hL' : Continuous L') (hLp : ∀ t, L (t + 1) = α • L t)
    (hLp' : ∀ t, L' (t + 1) = β • L' t) :
    ∃ k : G, (range L ∩ (k • ·) '' range L').Nonempty := by
  have := D.locallyCompactSpace
  have hβ := hsep.not_isOfFinOrder
  have h0x : (0 : ℝ) ∈ Ioo xl xr := ⟨hbn.1.trans hbn.2, hbp.1.trans hbp.2⟩
  have hIcc : Icc bn bp ⊆ Ioo xl xr := fun x hx => ⟨hbn.1.trans_le hx.1, hx.2.trans_lt hbp.2⟩
  have h0 : (0 : ℝ) ∈ Icc bn bp := ⟨hbn.2.le, hbp.1.le⟩
  have hQ : ∀ x ∈ Ioo xl xr, ∀ y ∈ Ioo yb yt, (x : ℂ) + y * I ∈ Ioo xl xr ×ℂ Ioo yb yt :=
    fun x hx y hy => ⟨by simpa using hx, by simpa using hy⟩
  obtain ⟨σ, hσ, eσ⟩ := hin 0 h0
  simp only [ofReal_zero, zero_add] at eσ
  -- the leaf in the window
  have hlδ : D.IsHSeg (fun u => δ⁻¹ • l u) univ := hl.smul _
  have hmem : F ((b : ℂ) * I) ∈ range fun u => δ⁻¹ • l u := ⟨σ, by simp [← eσ]⟩
  have hsepl : Separates (δ * β * δ⁻¹) (range l) := by
    have h := (separates_across_window P hβ hp hsep hyb hyt hF hFp hbp hbn hmp hmp0 hmn hmn0
      hbep hben hb hlδ hmem).conj δ
    rwa [← range_comp, show (δ • ·) ∘ (fun u => δ⁻¹ • l u) = l from funext fun u => by simp] at h
  -- the two leaves beside it
  have hbound : ∀ x ∈ Icc bn bp, x ≠ 0 → ∀ m, D.IsVSeg m univ → m 0 = p x →
      EndsBeside β (range m) (p 0) → ∃ (s : ℝ) (n : ℝ → X), D.IsVSeg n univ ∧ n 0 = l s ∧
        δ • F ((x : ℂ) + b * I) = l s ∧ s ∈ Ioo 0 a ∧
        EndsBeside (δ * β * δ⁻¹) (range n) (l σ) := by
    intro x hx hx0 m hm hm0 hbe
    obtain ⟨s, hs, es⟩ := hin x hx
    have hxQ := hIcc hx
    obtain ⟨U, V, h, hUV⟩ := rectangle_sides_vertical P hm hF
      (hQ x hxQ 0 ⟨hyb, hyt⟩) ⟨0, by simpa using hm0.trans (hFp x hxQ).symm⟩
    obtain ⟨u, hu⟩ := (hUV _ (hQ x hxQ b hb)).1 (by simp)
    have hbe' : EndsBeside β (range m) (F ((b : ℂ) * I)) := by
      refine hbe.mono (Eq.subset ?_)
      have e0 : p 0 = F ((0 : ℝ) + (0 : ℝ) * I) := by simpa using (hFp 0 h0x).symm
      have e1 : F ((b : ℂ) * I) = F ((0 : ℝ) + (b : ℝ) * I) := by simp
      rcases hx0.lt_or_gt with hlt | hlt
      · rw [e0, e1, h.connectedComponentIn_eq ((hUV _ (hQ 0 h0x 0 ⟨hyb, hyt⟩)).2.1
          (by simpa using hlt)),
          h.connectedComponentIn_eq ((hUV _ (hQ 0 h0x b hb)).2.1 (by simpa using hlt))]
      · rw [e0, e1, h.symm.connectedComponentIn_eq ((hUV _ (hQ 0 h0x 0 ⟨hyb, hyt⟩)).2.2
          (by simpa using hlt)),
          h.symm.connectedComponentIn_eq ((hUV _ (hQ 0 h0x b hb)).2.2 (by simpa using hlt))]
    refine ⟨s, fun t => δ • m (t + u), (hm.smul δ).comp_add_const u (mapsTo_univ _ _),
      by simp [hu, es], es, hs, ?_⟩
    have h := hbe'.conj δ
    rw [eσ, ← range_comp] at h
    have e : range (fun t => δ • m (t + u)) = range ((δ • ·) ∘ m) :=
      (show Function.Surjective (· + u) from fun y => ⟨y - u, sub_add_cancel y u⟩).range_comp
        ((δ • ·) ∘ m)
    rwa [e]
  obtain ⟨sn, nn, hnn, fn, esn, hsn, hbn'⟩ :=
    hbound bn ⟨le_rfl, h0.1.trans h0.2⟩ hbn.2.ne mn hmn hmn0 hben
  obtain ⟨sp, np, hnp, fp, esp, hsp, hbp'⟩ :=
    hbound bp ⟨h0.1.trans h0.2, le_rfl⟩ hbp.1.ne' mp hmp hmp0 hbep
  -- the order along the leaf
  obtain ⟨τ, hτ⟩ := hl.exists_reparam
    ((isHSeg_line hF ((b : ℂ) * I) fun x hx => hQ x hx b hb).smul δ)
    isPreconnected_Ioo h0x (u₀ := σ) (by simpa using eσ)
  have hinj := (P.noInvariantLeaf l hl).1
  have hτn : sn = ((τ : ℤ) : ℝ) * bn + σ :=
    hinj (esn.symm.trans (by simpa using hτ (hIcc ⟨le_rfl, h0.1.trans h0.2⟩)))
  have hτp : sp = ((τ : ℤ) : ℝ) * bp + σ :=
    hinj (esp.symm.trans (by simpa using hτ (hIcc ⟨h0.1.trans h0.2, le_rfl⟩)))
  obtain ⟨s₀, n₀, s₁, n₁, hn₀, hn₁, f₀, f₁, hs₀, hs₁, h₀σ, hσ₁, hb₀, hb₁⟩ : ∃ (s₀ : ℝ)
      (n₀ : ℝ → X) (s₁ : ℝ) (n₁ : ℝ → X), D.IsVSeg n₀ univ ∧ D.IsVSeg n₁ univ ∧ n₀ 0 = l s₀ ∧
      n₁ 0 = l s₁ ∧ 0 < s₀ ∧ s₁ < a ∧ s₀ < σ ∧ σ < s₁ ∧
      EndsBeside (δ * β * δ⁻¹) (range n₀) (l σ) ∧ EndsBeside (δ * β * δ⁻¹) (range n₁) (l σ) := by
    rcases Int.units_eq_one_or τ with rfl | rfl
    · exact ⟨sn, nn, sp, np, hnn, hnp, fn, fp, hsn.1, hsp.2, by simp [hτn]; linarith [hbn.2],
        by simp [hτp]; linarith [hbp.1], hbn', hbp'⟩
    · exact ⟨sp, np, sn, nn, hnp, hnn, fp, fn, hsp.1, hsn.2, by simp [hτp]; linarith [hbp.1],
        by simp [hτn]; linarith [hbn.2], hbp', hbn'⟩
  obtain ⟨k, hk⟩ := not_disjoint_of_configuration (leafFacts P) (crossFacts P)
    (parityFacts P.noInvariantLeaf) hl hm₀ hm₁ hn₀ hn₁ e₀ e₁ f₀ f₁ hs₀ h₀σ hσ₁ hs₁ t₀ t₁ hsepl
    hb₀ hb₁ hL ((continuous_const_smul δ).comp hL') hLp (L' := fun u => δ • L' u)
    (fun u => by simp [hLp', mul_smul])
  refine ⟨k * δ, ?_⟩
  rwa [show (fun u => δ • L' u) = (δ • ·) ∘ L' from rfl, range_comp, image_image,
    show (fun x => k • δ • x) = ((k * δ) • · : X → X) from funext fun x => (mul_smul k δ x).symm]
    at hk

end StandardForms.CurveGraph
