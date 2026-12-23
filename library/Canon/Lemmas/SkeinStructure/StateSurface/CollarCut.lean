/-
A manifold cut open along a collar of a hypersurface.
-/
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# Cutting a manifold along a collar

Let `c : P × ℝ → N` be an open embedding of the product of a compact manifold with boundary and
the line into a manifold with boundary.  The complement `W` of the open band
`c (P × (-1, 1))` is a manifold, with boundary the part of the boundary of `N` in it together
with the two ends `c (P × {±1})`, and the complement of the middle `c (P × {0})` deforms onto it
along the fibres of the collar.

## Main results

* `SkeinStructure.CollarCut.isTopologicalManifold_compl_band`
* `SkeinStructure.CollarCut.mem_boundary_compl_band_iff`
* `SkeinStructure.CollarCut.exists_slide`
-/

open Set Topology TopManifold

namespace SkeinStructure.CollarCut

variable {n : ℕ} [NeZero n] {N P : Type*} [TopologicalSpace N] [TopologicalSpace P]
  {c : P × ℝ → N}

/-- At a point of either end the complement of the band is, by an open embedding, the product of
`P` with a half-open interval. -/
private theorem exists_end_map (hc : IsOpenEmbedding c) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) :
    ∃ g : ↥{q : P × unitInterval | (q.2 : ℝ) < 1} → ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ,
      IsOpenEmbedding g ∧ ∃ z : ↥{q : P × unitInterval | (q.2 : ℝ) < 1},
        (g z : N) = c (p, σ) ∧ z.1.2 = 0 := by
  let h : P × ℝ → N := fun q => c (q.1, σ * (1 + q.2))
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hh : IsOpenEmbedding h := hc.comp
    ((Homeomorph.refl P).prodCongr
      ((Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.mulLeft₀ σ hσ0))).isOpenEmbedding
  have hiff : ∀ (p : P) {s : ℝ}, -1 < s → (h (p, s) ∈ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) ↔ s < 0) := by
    intro p s hs
    rw [show h (p, s) = c (p, σ * (1 + s)) from rfl, hc.injective.mem_set_image]
    simp only [mem_prod, mem_univ, true_and, mem_Ioo]
    rcases hσ with rfl | rfl <;> constructor <;> intro H <;>
      [linarith [H.2]; constructor; linarith [H.1]; constructor] <;> linarith
  set O : Set (P × unitInterval) := {q | (q.2 : ℝ) < 1}
  let g : ↥O → ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := fun q =>
    ⟨h (q.1.1, q.1.2), fun H => absurd ((hiff _ (by linarith [q.1.2.2.1])).1 H)
      (not_lt.2 q.1.2.2.1)⟩
  have hg : IsEmbedding g := by
    refine (hh.isEmbedding.comp ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp
      IsEmbedding.subtypeVal)).codRestrict _ fun q => (g q).2
  have hran : range g = Subtype.val ⁻¹' (h '' (univ ×ˢ Ioo (-1 : ℝ) 1)) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨(q.1.1, q.1.2), ⟨mem_univ _, by linarith [q.1.2.2.1], q.2⟩, congrArg Subtype.val hq⟩
    · rintro ⟨⟨a, s⟩, ⟨-, hs⟩, rfl : h (a, s) = y⟩
      have h0 : 0 ≤ s := not_lt.1 fun h' => hy ((hiff a hs.1).2 h')
      exact ⟨⟨(a, ⟨s, h0, hs.2.le⟩), hs.2⟩, rfl⟩
  refine ⟨g, ⟨hg, hran ▸ (hh.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage
    continuous_subtype_val⟩, ⟨(p, 0), by simp [O]⟩, ?_, rfl⟩
  show c (p, σ * (1 + ((0 : unitInterval) : ℝ))) = _
  simp

omit [TopologicalSpace N] [TopologicalSpace P] in
/-- A point of the complement of the band is in the interior part or at an end. -/
private theorem cases_compl_band
    (y : ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) :
    (y : N) ∉ c '' (univ ×ˢ Icc (-1 : ℝ) 1) ∨
      ∃ p σ, (σ = 1 ∨ σ = -1) ∧ (y : N) = c (p, σ) := by
  refine or_iff_not_imp_left.2 fun hy => ?_
  obtain ⟨⟨p, σ⟩, ⟨-, hσ⟩, hpσ⟩ := not_not.1 hy
  refine ⟨p, σ, ?_, hpσ.symm⟩
  by_contra hne
  push Not at hne
  exact y.2 ⟨(p, σ), ⟨mem_univ _, lt_of_le_of_ne hσ.1 (Ne.symm hne.2),
    lt_of_le_of_ne hσ.2 hne.1⟩, hpσ⟩

variable [CompactSpace P]

omit [NeZero n] in
/-- The closed band is closed. -/
private theorem isOpen_compl_closedBand [T2Space N] (hc : IsOpenEmbedding c) :
    IsOpen (c '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ :=
  ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed.isOpen_compl

/-- **The complement of an open band is a manifold.** -/
theorem isTopologicalManifold_compl_band (hN : IsTopologicalManifold (n + 1) N)
    (hP : IsTopologicalManifold n P) (hc : IsOpenEmbedding c) :
    IsTopologicalManifold (n + 1) ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := by
  have := hN.t2Space
  have := hN.secondCountableTopology
  refine isTopologicalManifold_of_forall_exists_chart fun y => ?_
  rcases cases_compl_band y with hy | ⟨p, σ, hσ, hy⟩
  · have hU : IsOpen (c '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ := isOpen_compl_closedBand hc
    have hsub : (c '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ ⊆ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ :=
      compl_subset_compl.2 (image_mono (prod_mono le_rfl Ioo_subset_Icc_self))
    exact (hN.of_isOpen hU).exists_halfSpace_chart_apply
      (IsOpenEmbedding.of_isEmbedding_isOpenMap (IsEmbedding.inclusion hsub)
        (hU.isOpenMap_inclusion hsub)) ⟨y, hy⟩
  · obtain ⟨g, hg, z, hz, -⟩ := exists_end_map hc hσ p
    rw [show y = g z from Subtype.ext (hy.trans hz.symm)]
    exact ((hP.prod_one isTopologicalManifold_unitInterval).of_isOpen
      (isOpen_lt (by fun_prop) continuous_const)).exists_halfSpace_chart_apply hg z

/-- **The boundary of the complement of an open band** is the old boundary and the two ends. -/
theorem mem_boundary_compl_band_iff (hN : IsTopologicalManifold (n + 1) N)
    (hP : IsTopologicalManifold n P) (hc : IsOpenEmbedding c)
    (y : ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) :
    y ∈ boundary (n + 1) ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ↔
      (y : N) ∈ boundary (n + 1) N ∨ (y : N) ∈ c '' (univ ×ˢ {1, -1}) := by
  have := hN.t2Space
  rcases cases_compl_band y with hy | ⟨p, σ, hσ, hy⟩
  · have hU : IsOpen (c '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ := isOpen_compl_closedBand hc
    have hsub : (c '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ ⊆ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ :=
      compl_subset_compl.2 (image_mono (prod_mono le_rfl Ioo_subset_Icc_self))
    have hne : (y : N) ∉ c '' (univ ×ˢ {1, -1}) := fun H => hy (image_mono
      (prod_mono le_rfl (by rintro x (rfl | rfl) <;> norm_num)) H)
    rw [or_iff_left hne]
    exact (mem_boundary_iff_of_isOpenEmbedding (n := n + 1)
      (IsOpenEmbedding.of_isEmbedding_isOpenMap (IsEmbedding.inclusion hsub)
        (hU.isOpenMap_inclusion hsub)) ⟨y, hy⟩).trans
      (mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal ⟨y, hy⟩).symm
  · obtain ⟨g, hg, z, hz, hz0⟩ := exists_end_map hc hσ p
    refine iff_of_true ?_ (Or.inr (hy ▸ mem_image_of_mem c ⟨mem_univ _, hσ⟩))
    rw [show y = g z from Subtype.ext (hy.trans hz.symm)]
    have hO : IsOpen {q : P × unitInterval | (q.2 : ℝ) < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    refine (mem_boundary_iff_of_isOpenEmbedding hg z).2 ?_
    rw [boundary_subtype_of_isOpen hO, mem_preimage, ← Prod.mk.eta (p := z.1),
      mem_boundary_prod_iff_of_halfSpace_charts (hP.exists_halfSpace_chart _)
        (exists_halfSpaceChart_unitInterval _), boundary_unitInterval, hz0]
    exact Or.inr (Or.inl rfl)

omit [NeZero n] in
/-- **Sliding along the collar.**  The complement of the middle deforms onto the complement of
the band, fixing the latter. -/
theorem exists_slide [T2Space N] (hc : IsOpenEmbedding c) :
    ∃ G : C(unitInterval × ↥(c '' (univ ×ˢ {0}))ᶜ, ↥(c '' (univ ×ˢ {0}))ᶜ),
      (∀ x, G (0, x) = x) ∧
      (∀ x, (G (1, x) : N) ∈ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) ∧
      ∀ t (x : ↥(c '' (univ ×ˢ {0}))ᶜ),
        (x : N) ∈ (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ → G (t, x) = x := by
  classical
  let ψ : ℝ → ℝ → ℝ := fun t s => s + t * (s / |s|) * max 0 (1 - |s|)
  have hψ : ∀ {t s : ℝ}, 0 ≤ t → s ≠ 0 → ψ t s ≠ 0 := by
    intro t s ht hs h
    have h' : s * (1 + t * max 0 (1 - |s|) / |s|) = 0 := by
      refine Eq.trans ?_ h
      simp only [ψ]
      ring
    exact (mul_ne_zero hs (by positivity)) h'
  have hout : ∀ {t s : ℝ}, 1 ≤ |s| → ψ t s = s := fun {t s} hs => by
    simp [ψ, max_eq_left (sub_nonpos.2 hs)]
  have hone : ∀ {s : ℝ}, s ≠ 0 → 1 ≤ |ψ 1 s| := by
    intro s hs
    rcases le_total 1 |s| with h | h
    · rwa [hout h]
    · have : ψ 1 s = s / |s| := by
        simp only [ψ, max_eq_right (sub_nonneg.2 h)]
        field_simp
        ring
      rw [this, abs_div, abs_abs, div_self (abs_ne_zero.2 hs)]
  -- the slide on the image of the collar and the identity off the closed band
  let Z : Set (unitInterval × ↥(c '' (univ ×ˢ {0}))ᶜ) := {q | (q.2 : N) ∈ range c}
  let G₀ : unitInterval × ↥(c '' (univ ×ˢ {0}))ᶜ → N := fun q =>
    if h : (q.2 : N) ∈ range c then c (h.choose.1, ψ q.1 h.choose.2) else q.2
  have hG₀ : ∀ (t : unitInterval) (x : ↥(c '' (univ ×ˢ {0}))ᶜ) (p : P) (s : ℝ), (x : N) = c (p, s) →
      G₀ (t, x) = c (p, ψ t s) := by
    intro t x p s h
    have hx : (x : N) ∈ range c := ⟨(p, s), h.symm⟩
    simp only [G₀, dif_pos hx]
    rw [hc.injective (hx.choose_spec.trans h)]
  have hid : ∀ q : unitInterval × ↥(c '' (univ ×ˢ {0}))ᶜ,
      (q.2 : N) ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) → G₀ q = q.2 := by
    rintro ⟨t, x⟩ hx
    by_cases hr : (x : N) ∈ range c
    · obtain ⟨⟨p, s⟩, hps⟩ := hr
      rw [hG₀ t x p s hps.symm, hout, hps]
      exact not_lt.1 fun h => hx ⟨(p, s), ⟨mem_univ _, abs_lt.1 h⟩, hps⟩
    · simp only [G₀, dif_neg hr]
  have hne : ∀ (x : ↥(c '' (univ ×ˢ {0}))ᶜ) (p : P) (s : ℝ), (x : N) = c (p, s) → s ≠ 0 :=
    fun x p s h hs => x.2 ⟨(p, s), ⟨mem_univ _, hs⟩, h.symm⟩
  have hmem : ∀ q, G₀ q ∈ (c '' (univ ×ˢ {0}))ᶜ := by
    rintro ⟨t, x⟩
    by_cases hr : (x : N) ∈ range c
    · obtain ⟨⟨p, s⟩, hps⟩ := hr
      rw [hG₀ t x p s hps.symm, mem_compl_iff, hc.injective.mem_set_image]
      exact fun h => hψ t.2.1 (hne x p s hps.symm) h.2
    · simp only [G₀, dif_neg hr]
      exact x.2
  have hcont : Continuous G₀ := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hr : (q.2 : N) ∈ range c
    · let e : ↥{z : P × ℝ | z.2 ≠ 0} → ↥(c '' (univ ×ˢ {0}))ᶜ := fun z =>
        ⟨c z, fun h => z.2 ((hc.injective.mem_set_image.1 h).2)⟩
      have he : IsOpenEmbedding e := by
        refine IsOpenEmbedding.of_comp _ ((isCompact_univ.prod isCompact_singleton).image
          hc.continuous).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal ?_
        exact hc.comp (isOpen_ne_fun continuous_snd continuous_const).isOpenEmbedding_subtypeVal
      obtain ⟨⟨p, s⟩, hps⟩ := hr
      have hs := hne q.2 p s hps.symm
      have hq : Prod.map id e (q.1, ⟨(p, s), hs⟩) = q := Prod.ext rfl (Subtype.ext hps)
      rw [← hq, ← (IsOpenEmbedding.id.prodMap he).continuousAt_iff]
      refine Continuous.continuousAt ?_
      have heq : G₀ ∘ Prod.map id e = fun u => c (u.2.1.1, ψ u.1 u.2.1.2) :=
        funext fun u => hG₀ _ _ _ _ rfl
      rw [heq]
      refine hc.continuous.comp (Continuous.prodMk (by fun_prop) ?_)
      simp only [ψ]
      refine Continuous.add (by fun_prop) (Continuous.mul (Continuous.mul (by fun_prop) ?_)
        (by fun_prop))
      exact Continuous.div (by fun_prop) (by fun_prop) fun u => abs_ne_zero.2 u.2.2
    · refine ContinuousAt.congr
        (f := fun q : unitInterval × ↥(c '' (univ ×ˢ {0}))ᶜ => (q.2 : N)) (by fun_prop) ?_
      have hcl : (q.2 : N) ∈ (c '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ :=
        fun h => hr (image_subset_range _ _ h)
      filter_upwards [((isOpen_compl_closedBand hc).preimage
        (by fun_prop : Continuous fun q : unitInterval × ↥(c '' (univ ×ˢ {0}))ᶜ =>
          (q.2 : N))).mem_nhds hcl] with u hu
      exact (hid u fun h => hu (image_mono (prod_mono le_rfl Ioo_subset_Icc_self) h)).symm
  refine ⟨⟨fun q => ⟨G₀ q, hmem q⟩, hcont.subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => ?_,
    fun t x hx => Subtype.ext (hid (t, x) hx)⟩
  · show G₀ (0, x) = x
    by_cases hr : (x : N) ∈ range c
    · obtain ⟨⟨p, s⟩, hps⟩ := hr
      rw [hG₀ 0 x p s hps.symm, ← hps]
      simp [ψ]
    · simp only [G₀, dif_neg hr]
  · show G₀ (1, x) ∉ _
    by_cases hr : (x : N) ∈ range c
    · obtain ⟨⟨p, s⟩, hps⟩ := hr
      rw [hG₀ 1 x p s hps.symm, hc.injective.mem_set_image]
      exact fun h => not_lt.2 (hone (hne x p s hps.symm)) (abs_lt.2 h.2)
    · simp only [G₀, dif_neg hr]
      exact fun h => hr (image_subset_range _ _ h)

end SkeinStructure.CollarCut
