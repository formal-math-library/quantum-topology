import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.FilledLines
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Sections

/-!
# Folding the edge into a bottom and walls

Over the part of the edge of large gauge a strip is folded, along the lines of the window, onto the
same part of the collar so that its bottom goes onto the bottom and the walls below the height.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsGraph.exists_fold`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured

section Corner

variable {a a₁ b c T : ℝ} {v : ℝ × ℝ}

/-- The fold keeps the strip left of `b`. -/
theorem cornerBend_fst_le (ha : a < a₁) (hb : a₁ < b) (hv : v.1 ∈ Icc a b)
    (hτ : v.2 ∈ Icc (0 : ℝ) 1) : (cornerBend a a₁ b c T v).1 ≤ b := by
  rcases le_or_gt v.1 a₁ with h | h
  · rw [cornerBend_of_le ha hb ⟨hv.1, h⟩]
    nlinarith [mul_le_of_le_one_left (sub_nonneg.2 hv.1) hτ.2]
  · obtain ⟨k, -, he, -, hk⟩ := cornerBend_of_ge (c := c) (T := T) ha hb h.le
    have hkb : k ≤ b := by
      rw [hk hv.2]
      exact sub_le_self _ (mul_nonneg (sub_nonneg.2 hv.2) (div_nonneg (by linarith) (by linarith)))
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hkb (sub_nonneg.2 hτ.2),
      mul_le_mul_of_nonneg_left hv.2 hτ.1]

/-- At time one only the height is changed. -/
theorem cornerBend_one (ha : a < a₁) (hb : a₁ < b) {s : ℝ} (hs : a ≤ s) :
    cornerBend a a₁ b c T (s, 1) = (s, T) := by
  rcases le_or_gt s a₁ with h | h
  · rw [cornerBend_of_le ha hb ⟨hs, h⟩]
    simp
  · obtain ⟨k, -, he, -⟩ := cornerBend_of_ge (v := (s, 1)) (c := c) (T := T) ha hb h.le
    rw [he]
    simp

end Corner

namespace CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ}

namespace Bounds

variable {B : C.Bounds} {c ε : ℝ}

/-- The small height is at most an eighth of the depth. -/
theorem IsThin.height_div_le (hB : B.IsThin c ε) : c / C.depth ≤ 1 / 8 := by
  rw [div_le_iff₀ C.depth_pos]
  have hw := pow_lt_one₀ C.width_pos.le C.width_lt_one two_ne_zero
  nlinarith [hB.height_speed, mul_le_mul_of_nonneg_right B.one_le_speed hB.height_pos.le,
    mul_lt_mul_of_pos_left hw C.depth_pos]

namespace IsGraph

variable {η : P.edge → Ioo (-1 : ℝ) 1} (h : IsGraph B c ε η)
include h

/-- **The fold.** -/
theorem exists_fold [T2Space N] {z : N → ℝ} {r : ℝ} (hC : KeepsLevel C z r) :
    ∃ Φ : P.edge × ℝ → P.edge × Ioo (-1 : ℝ) 1,
      ContinuousOn Φ ({x : P.edge | ε / c ≤ cutGauge φ x.1} ×ˢ Icc 0 1) ∧
      InjOn Φ ({x : P.edge | ε / c ≤ cutGauge φ x.1} ×ˢ Icc 0 1) ∧
      Φ '' ({x : P.edge | ε / c ≤ cutGauge φ x.1} ×ˢ Icc 0 1) =
        {x : P.edge | ε / c ≤ cutGauge φ x.1} ×ˢ
          {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Icc 0 (2 * (c / C.depth))} ∧
      (∀ (x : P.edge) (τ : ℝ), z (Φ (x, τ)).1.1 = r ↔ z x.1 = r) ∧
      (∀ (x : P.edge) (τ : ℝ), (Φ (x, τ)).1 ∈ C.filledLines ↔ x ∈ C.filledLines) ∧
      (∀ x : P.edge, ε / c ≤ cutGauge φ x.1 →
        (Φ (x, 1)).1 = x ∧ ((Φ (x, 1)).2 : ℝ) = 2 * (c / C.depth)) ∧
      (∀ (x : P.edge) (τ : ℝ), cutGauge φ x.1 = ε / c → τ ∈ Icc (0 : ℝ) 1 →
        (Φ (x, τ)).1 = x ∧ ((Φ (x, τ)).2 : ℝ) = c / C.depth + c / C.depth * τ) ∧
      (∀ (x : P.edge) (τ : ℝ), ε / c ≤ cutGauge φ x.1 → τ ∈ Icc (0 : ℝ) 1 →
        ((((Φ (x, τ)).2 : ℝ) = 0 ∨ cutGauge φ (Φ (x, τ)).1.1 = ε / c ∧
          ((Φ (x, τ)).2 : ℝ) ≤ c / C.depth) ↔ τ = 0)) ∧
      ∀ x : P.edge, ε / c ≤ cutGauge φ x.1 →
        ((((Φ (x, 0)).2 : ℝ) = 0 ∧ (P.sign (Φ (x, 0)).1.1 = 0 ∨
            cutGauge φ (Φ (x, 0)).1.1 = ε / c ∧
              0 ≤ P.sign (Φ (x, 0)).1.1 * (φ (Φ (x, 0)).1.1).im)) ↔
          (P.sign x.1 = 0 ∧ 2 * ε / c ≤ cutGauge φ x.1 ∨
            cutGauge φ x.1 = 2 * ε / c ∧ 0 ≤ P.sign x.1 * (φ x.1).im)) := by
  classical
  have hε := h.thin.width_pos
  have hc := h.thin.height_pos
  have hw := C.width_pos
  have hγ : 0 < ε / c := div_pos hε hc
  have hγ2 : 0 < 2 * ε / c := by positivity
  have := compactSpace_rim h.sheet
  obtain ⟨ha0, ha, ha8⟩ := h.walls
  set a := C.wall (ε / c)
  set a₁ := C.wall (2 * ε / c)
  set k := c / C.depth
  set T := 2 * k
  have hk0 : 0 < k := div_pos hc C.depth_pos
  have hk8 : k ≤ 1 / 8 := h.thin.height_div_le
  have hb : a₁ < 1 / 2 := by linarith
  set D : Set P.edge := {x | ε / c ≤ cutGauge φ x.1}
  let cb : ℝ × ℝ → ℝ × ℝ := fun v => cornerBend a a₁ (1 / 2) k T (max |v.1| a, v.2)
  let mv : ℝ × ℝ → ℝ := fun v =>
    v.1 + max (-1) (min 1 (v.1 / a)) * ((cb v).1 - max |v.1| a)
  have hcb : Continuous cb :=
    continuous_cornerBend.comp ((continuous_fst.abs.max continuous_const).prodMk continuous_snd)
  have hmv : Continuous mv := continuous_fst.add ((continuous_const.max
    (continuous_const.min (continuous_fst.div_const _))).mul
      (hcb.fst.sub (continuous_fst.abs.max continuous_const)))
  -- the moved parameter
  have hfar : ∀ {s τ : ℝ}, 1 / 2 ≤ |s| → cb (s, τ) = (|s|, T * τ) ∧ mv (s, τ) = s :=
      fun {s τ} hs => by
    have e : max |s| a = |s| := max_eq_left (by linarith)
    have hcbe : cb (s, τ) = (|s|, T * τ) := by
      simp only [cb, e]
      rw [cornerBend_of_right_le ha hb hs]
    exact ⟨hcbe, by simp only [mv, hcbe, e, sub_self, mul_zero, add_zero]⟩
  have hnear : ∀ {s τ : ℝ}, |s| ≤ a → mv (s, τ) = s := fun {s τ} hs => by
    simp only [mv, cb, max_eq_right hs, cornerBend_left ha hb, sub_self, mul_zero, add_zero]
  have hside : ∀ {s τ : ℝ}, a ≤ |s| → τ ∈ Icc (0 : ℝ) 1 →
      a ≤ (cb (s, τ)).1 ∧ (|s| ≤ 1 / 2 → (cb (s, τ)).1 ≤ 1 / 2) ∧
      |mv (s, τ)| = (cb (s, τ)).1 ∧ (0 ≤ mv (s, τ) ↔ 0 ≤ s) ∧
      0 ≤ (cb (s, τ)).2 ∧ (cb (s, τ)).2 ≤ T := fun {s τ} hs hτ => by
    have e : max |s| a = |s| := max_eq_left hs
    have hmem : cb (s, τ) ∈ Ici a ×ˢ Icc 0 T := by
      simp only [cb, e]
      exact cornerBend_mem ha hb hk0 (by linarith) ⟨hs, hτ⟩
    have hle : |s| ≤ 1 / 2 → (cb (s, τ)).1 ≤ 1 / 2 := fun h2 => by
      simp only [cb, e]
      exact cornerBend_fst_le ha hb ⟨hs, h2⟩ hτ
    have hpos : 0 < (cb (s, τ)).1 := lt_of_lt_of_le ha0 hmem.1
    rcases le_or_gt 0 s with h0 | h0
    · have hm : mv (s, τ) = (cb (s, τ)).1 := by
        simp only [mv, e]
        simp only [abs_of_nonneg h0] at hs ⊢
        rw [min_eq_left ((one_le_div ha0).2 hs), max_eq_right (by norm_num)]
        ring
      exact ⟨hmem.1, hle, by rw [hm, abs_of_pos hpos], by rw [hm]; exact iff_of_true hpos.le h0,
        hmem.2.1, hmem.2.2⟩
    · have hm : mv (s, τ) = -(cb (s, τ)).1 := by
        simp only [mv, e]
        simp only [abs_of_neg h0] at hs ⊢
        rw [min_eq_right ((div_le_one ha0).2 (by linarith)),
          max_eq_left (by rw [div_le_iff₀ ha0]; linarith)]
        ring
      exact ⟨hmem.1, hle, by rw [hm, abs_neg, abs_of_pos hpos],
        by rw [hm]; exact iff_of_false (by linarith) h0.not_ge, hmem.2.1, hmem.2.2⟩
  let clamp : ℝ → Ioo (-1 : ℝ) 1 := fun u => middle u
  have hT2 : ∀ {u : ℝ}, u ∈ Icc 0 T → (clamp u).1 = u := fun hu =>
    middle_eq (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  -- the parameter, clamped into the line
  let shift : Ioo (-1 : ℝ) 1 → ℝ → Ioo (-1 : ℝ) 1 := fun s τ =>
    if |s.1| ≤ 1 / 2 then middle (mv (s.1, τ)) else s
  have hshift_far : ∀ (s : Ioo (-1 : ℝ) 1) τ, 1 / 2 ≤ |s.1| → shift s τ = s := fun s τ hs => by
    by_cases h2 : |s.1| ≤ 1 / 2
    · simp only [shift, if_pos h2, (hfar hs).2]
      exact middle_coe h2
    · simp only [shift, if_neg h2]
  have hshift : ∀ (s : Ioo (-1 : ℝ) 1) τ, τ ∈ Icc (0 : ℝ) 1 → (shift s τ).1 = mv (s.1, τ) := by
    intro s τ hτ
    by_cases h2 : |s.1| ≤ 1 / 2
    · simp only [shift, if_pos h2]
      refine middle_eq ?_
      rcases le_or_gt a |s.1| with hs | hs
      · rw [(hside hs hτ).2.2.1]; exact (hside hs hτ).2.1 h2
      · rw [hnear hs.le]; exact h2
    · simp only [shift, if_neg h2, (hfar (not_le.1 h2).le).2]
  have hshiftc : Continuous fun v : Ioo (-1 : ℝ) 1 × ℝ => shift v.1 v.2 := by
    refine Continuous.if_le (continuous_middle.comp
      (hmv.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      continuous_fst (continuous_subtype_val.comp continuous_fst).abs continuous_const
      fun v hv => ?_
    simp only [(hfar hv.ge).2]
    exact middle_coe hv.le
  let Φ : P.edge × ℝ → P.edge × Ioo (-1 : ℝ) 1 := fun v =>
    if hw : v.1 ∈ range C.window then
      (C.window (hw.choose.1, shift hw.choose.2 v.2), clamp (cb (hw.choose.2.1, v.2)).2)
    else (v.1, clamp (T * v.2))
  have hΦw : ∀ l s τ,
      Φ (C.window (l, s), τ) = (C.window (l, shift s τ), clamp (cb (s.1, τ)).2) := fun l s τ => by
    have hw : C.window (l, s) ∈ range C.window := ⟨_, rfl⟩
    have he := C.isOpenEmbedding_window.injective hw.choose_spec
    simp only [Φ, dif_pos hw, he]
  have hΦout : ∀ x τ, x ∉ C.slab (Icc (-(1 / 2) : ℝ) (1 / 2)) → Φ (x, τ) = (x, clamp (T * τ)) := by
    intro x τ hx
    by_cases hw : x ∈ range C.window
    · obtain ⟨⟨l, s⟩, rfl⟩ := hw
      have hs : 1 / 2 < |s.1| :=
        not_le.1 fun hle => hx (C.window_mem_slab_iff.2 (abs_le.1 hle))
      rw [hΦw, hshift_far s τ hs.le, (hfar hs.le).1]
    · simp only [Φ, dif_neg hw]
  have hΦc : Continuous Φ := by
    have hK : IsClosed (C.slab (Icc (-(1 / 2) : ℝ) (1 / 2))) :=
      C.isClosed_slab h.sheet (by norm_num) (by norm_num)
    have hsub : C.slab (Icc (-(1 / 2) : ℝ) (1 / 2)) ⊆ range C.window := fun x hx => by
      obtain ⟨l, s, e, -⟩ := C.exists_eq_window_of_mem_slab
        (Icc_subset_Ioo (by norm_num) (by norm_num)) hx
      exact ⟨_, e⟩
    refine continuousOn_univ.1 (ContinuousOn.mono ?_
      (fun v _ => (em (v.1 ∈ range C.window)).imp id fun hv hm => hv (hsub hm) :
        univ ⊆ {v : P.edge × ℝ | v.1 ∈ range C.window} ∪
          {v | v.1 ∉ C.slab (Icc (-(1 / 2) : ℝ) (1 / 2))}))
    refine ContinuousOn.union_of_isOpen ?_ ?_
      (C.isOpenEmbedding_window.isOpen_range.preimage continuous_fst)
      (hK.isOpen_compl.preimage continuous_fst)
    · rintro ⟨x, τ⟩ ⟨⟨l, s⟩, rfl : C.window (l, s) = x⟩
      refine ContinuousAt.continuousWithinAt ?_
      have hE : IsOpenEmbedding
          (Prod.map C.window id : (P.rim φ × Ioo (-1 : ℝ) 1) × ℝ → P.edge × ℝ) :=
        C.isOpenEmbedding_window.prodMap IsOpenEmbedding.id
      refine (hE.continuousAt_iff (x := ((l, s), τ))).1 ?_
      refine (Continuous.congr ?_
        fun w : (P.rim φ × Ioo (-1 : ℝ) 1) × ℝ => (hΦw w.1.1 w.1.2 w.2).symm).continuousAt
      exact (C.isOpenEmbedding_window.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (hshiftc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).prodMk
        (continuous_middle.comp (hcb.snd.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
            continuous_snd)))
    · exact (continuous_fst.prodMk (continuous_middle.comp
        (continuous_const.mul continuous_snd))).continuousOn.congr fun v hv => hΦout v.1 v.2 hv
  -- off the window
  have hΦn : ∀ x τ, x ∉ range C.window → Φ (x, τ) = (x, clamp (T * τ)) := fun x τ hx => by
    simp only [Φ, dif_neg hx]
  have hgo : ∀ x, x ∉ range C.window → 2 * ε / c < cutGauge φ x.1 := fun x hx => by
    refine lt_of_le_of_lt h.thin.two_mul_div_le (lt_of_lt_of_le ?_ (C.le_cutGauge_edge hx))
    linarith [pow_pos hw 2]
  have hDw : ∀ l (s : Ioo (-1 : ℝ) 1), C.window (l, s) ∈ D ↔ a ≤ |s.1| := fun l s => by
    show ε / c ≤ _ ↔ _
    rw [← not_lt, C.gauge_window_lt_iff hγ h.thin.div_le_width h.sheet, not_lt]
  have hTτ : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → T * τ ∈ Icc 0 T := fun hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  -- the bottom, read on a line
  have hgw := fun l (s : Ioo (-1 : ℝ) 1) =>
    C.gauge_window_eq_iff hγ h.thin.div_le_width h.sheet l s
  refine ⟨Φ, hΦc.continuousOn, ?_, ?_, fun x τ => ?_, fun x τ => ?_, fun x hx => ?_,
    fun x τ hx hτ => ?_, fun x τ hx hτ => ?_, fun x hx => ?_⟩
  · rintro ⟨x, τ⟩ ⟨hx, hτ⟩ ⟨x', τ'⟩ ⟨hx', hτ'⟩ he
    simp only at hx hτ hx' hτ'
    by_cases hxw : x ∈ range C.window <;> by_cases hxw' : x' ∈ range C.window
    · obtain ⟨⟨l, s⟩, rfl⟩ := hxw
      obtain ⟨⟨l', s'⟩, rfl⟩ := hxw'
      rw [hΦw, hΦw] at he
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
      obtain ⟨rfl, e3⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_window.injective e1)
      have hs := (hDw l s).1 hx
      have hs' := (hDw l s').1 hx'
      obtain ⟨-, -, hm1, hm2, hm3, hm4⟩ := hside hs hτ
      obtain ⟨-, -, hn1, hn2, hn3, hn4⟩ := hside hs' hτ'
      have e3' : mv (s.1, τ) = mv (s'.1, τ') := by
        rw [← hshift s τ hτ, ← hshift s' τ' hτ']
        exact congrArg Subtype.val e3
      have e4 : (cb (s.1, τ)).2 = (cb (s'.1, τ')).2 := by
        rw [← hT2 ⟨hm3, hm4⟩, ← hT2 ⟨hn3, hn4⟩]
        exact congrArg Subtype.val e2
      have e5 : cb (s.1, τ) = cb (s'.1, τ') := Prod.ext (by rw [← hm1, ← hn1, e3']) e4
      simp only [cb, max_eq_left hs, max_eq_left hs'] at e5
      obtain ⟨e6, rfl⟩ := Prod.ext_iff.1
        (injOn_cornerBend ha hb hk0 (by linarith)
          (show (|s.1|, τ) ∈ Ici a ×ˢ Icc (0 : ℝ) 1 from ⟨hs, hτ⟩)
          (show (|s'.1|, τ') ∈ Ici a ×ˢ Icc (0 : ℝ) 1 from ⟨hs', hτ'⟩) e5)
      rw [e3'] at hm2
      have hsgn : (0 ≤ s.1 ↔ 0 ≤ s'.1) := hm2.symm.trans hn2
      obtain rfl : s = s' := by
        refine Subtype.ext ?_
        simp only at e6
        rcases le_or_gt 0 s.1 with h0 | h0
        · rwa [abs_of_nonneg h0, abs_of_nonneg (hsgn.1 h0)] at e6
        · rw [abs_of_neg h0, abs_of_neg (not_le.1 fun h' => h0.not_ge (hsgn.2 h'))] at e6
          linarith
      rfl
    · obtain ⟨⟨l, s⟩, rfl⟩ := hxw
      rw [hΦw, hΦn x' τ' hxw'] at he
      exact absurd ⟨_, congrArg Prod.fst he⟩ hxw'
    · obtain ⟨⟨l, s⟩, rfl⟩ := hxw'
      rw [hΦw, hΦn x τ hxw] at he
      exact absurd ⟨_, (congrArg Prod.fst he).symm⟩ hxw
    · rw [hΦn x τ hxw, hΦn x' τ' hxw'] at he
      obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 he
      have e3 := congrArg Subtype.val e2
      simp only [hT2 (hTτ hτ), hT2 (hTτ hτ')] at e3
      exact Prod.ext rfl (mul_left_cancel₀ (by linarith) e3)
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩
      by_cases hxw : x ∈ range C.window
      · obtain ⟨⟨l, s⟩, rfl⟩ := hxw
        obtain ⟨hm0, -, hm1, -, hm3, hm4⟩ := hside ((hDw l s).1 hx) hτ
        rw [hΦw]
        refine ⟨(hDw l _).2 (by rw [hshift s τ hτ, hm1]; exact hm0), ?_⟩
        show (clamp _).1 ∈ Icc 0 T
        rw [hT2 ⟨hm3, hm4⟩]
        exact ⟨hm3, hm4⟩
      · rw [hΦn x τ hxw]
        refine ⟨hx, ?_⟩
        show (clamp _).1 ∈ Icc 0 T
        rw [hT2 (hTτ hτ)]
        exact hTτ hτ
    · rintro ⟨y, t⟩ ⟨hy, ht⟩
      by_cases hyw : y ∈ range C.window
      · obtain ⟨⟨l, u⟩, rfl⟩ := hyw
        have hu := (hDw l u).1 hy
        obtain ⟨⟨v, τ⟩, ⟨hv : a ≤ v, hτ⟩, hve⟩ :=
          surjOn_cornerBend (b := 1 / 2) ha hb hk0 (by linarith : k < T)
            (show (|u.1|, t.1) ∈ Ici a ×ˢ Icc 0 T from ⟨hu, ht⟩)
        have hv1 : v < 1 := by
          by_contra hcon
          rw [cornerBend_of_right_le ha hb (by linarith [not_lt.1 hcon] : (1 / 2 : ℝ) ≤ v)] at hve
          have := congrArg Prod.fst hve
          simp only at this
          linarith [abs_lt.2 ⟨u.2.1, u.2.2⟩, not_lt.1 hcon]
        obtain ⟨s, hs, hsgn⟩ : ∃ s : Ioo (-1 : ℝ) 1, |s.1| = v ∧ (0 ≤ s.1 ↔ 0 ≤ u.1) := by
          rcases le_or_gt 0 u.1 with h0 | h0
          · exact ⟨⟨v, by linarith, hv1⟩, abs_of_nonneg (by linarith),
              iff_of_true (by simp only; linarith) h0⟩
          · exact ⟨⟨-v, by linarith, by linarith⟩, by rw [abs_neg, abs_of_nonneg (by linarith)],
              iff_of_false (by simp only; linarith) h0.not_ge⟩
        refine ⟨(C.window (l, s), τ), ⟨(hDw l s).2 (hs.symm ▸ hv), hτ⟩, ?_⟩
        obtain ⟨-, -, hm1, hm2, -, -⟩ := hside (hs.symm ▸ hv : a ≤ |s.1|) hτ
        have hce : cb (s.1, τ) = (|u.1|, t.1) := by
          simp only [cb, hs, max_eq_left hv]
          exact hve
        rw [hΦw, hce]
        refine Prod.ext (congrArg C.window (Prod.ext rfl (Subtype.ext ?_))) (Subtype.ext (hT2 ht))
        rw [hshift s τ hτ]
        rw [hce] at hm1
        rw [hsgn] at hm2
        rcases le_or_gt 0 u.1 with h0 | h0
        · rw [abs_of_nonneg (hm2.2 h0), abs_of_nonneg h0] at hm1
          exact hm1
        · rw [abs_of_neg (not_le.1 fun h' => h0.not_ge (hm2.1 h')), abs_of_neg h0] at hm1
          linarith
      · have hτ : t.1 / T ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg ht.1 (by linarith), (div_le_one (by linarith)).2 ht.2⟩
        refine ⟨(y, t.1 / T), ⟨hy, hτ⟩, ?_⟩
        rw [hΦn y _ hyw]
        exact Prod.ext rfl (Subtype.ext (by
          rw [mul_div_cancel₀ _ (by linarith : T ≠ 0)]
          exact hT2 ht))
  · by_cases hxw : x ∈ range C.window
    · obtain ⟨⟨l, s⟩, rfl⟩ := hxw
      rw [hΦw]
      exact (hC.window l _).trans (hC.window l s).symm
    · rw [hΦn x τ hxw]
  · by_cases hxw : x ∈ range C.window
    · obtain ⟨⟨l, s⟩, rfl⟩ := hxw
      rw [hΦw]
      exact (C.window_mem_filledLines_iff h.sheet).trans
        (C.window_mem_filledLines_iff h.sheet).symm
    · rw [hΦn x τ hxw]
  · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    by_cases hxw : x ∈ range C.window
    · obtain ⟨⟨l, s⟩, rfl⟩ := hxw
      have hs := (hDw l s).1 hx
      have he : cb (s.1, 1) = (|s.1|, T) := by
        simp only [cb, max_eq_left hs]
        exact cornerBend_one ha hb hs
      obtain ⟨-, -, hm1, hm2, -, -⟩ := hside hs h1
      rw [hΦw, he]
      refine ⟨congrArg C.window (Prod.ext rfl (Subtype.ext ?_)),
        hT2 ⟨by linarith, le_rfl⟩⟩
      rw [hshift s 1 h1]
      simp only [he] at hm1
      rcases le_or_gt 0 s.1 with h0 | h0
      · rwa [abs_of_nonneg (hm2.2 h0), abs_of_nonneg h0] at hm1
      · rw [abs_of_neg (not_le.1 fun h' => h0.not_ge (hm2.1 h')), abs_of_neg h0] at hm1
        linarith
    · rw [hΦn x 1 hxw, mul_one]
      exact ⟨rfl, hT2 ⟨by linarith, le_rfl⟩⟩
  · have hxw : x ∈ range C.window :=
      by_contra fun hxw => (h.thin.div_lt_cutGauge hxw).ne' hx
    obtain ⟨⟨l, s⟩, rfl⟩ := hxw
    have hs := (hgw l s).1 hx
    have he : cb (s.1, τ) = (a, k + k * τ) := by
      have e0 : max |s.1| a = a := max_eq_right hs.le
      simp only [cb, e0]
      rw [cornerBend_left ha hb]
      exact Prod.ext rfl (show k + (T - k) * τ = k + k * τ by simp only [T]; ring)
    rw [hΦw, he]
    refine ⟨congrArg C.window (Prod.ext rfl (Subtype.ext ?_)),
      hT2 ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩⟩
    rw [hshift s τ hτ, hnear hs.le]
  · by_cases hxw : x ∈ range C.window
    · obtain ⟨⟨l, s⟩, rfl⟩ := hxw
      have hs := (hDw l s).1 hx
      obtain ⟨-, -, hm1, -, hm3, hm4⟩ := hside hs hτ
      rw [hΦw, hgw, hshift s τ hτ, hm1, hT2 ⟨hm3, hm4⟩]
      simp only [cb, max_eq_left hs]
      exact cornerBend_bottom_iff ha hb hk0 (by linarith) ⟨hs, hτ⟩
    · rw [hΦn x τ hxw, hT2 (hTτ hτ), or_iff_left fun hh => (h.thin.div_lt_cutGauge hxw).ne' hh.1,
        mul_eq_zero, or_iff_right (by linarith : T ≠ 0)]
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    by_cases hxw : x ∈ range C.window
    · obtain ⟨⟨l, s⟩, rfl⟩ := hxw
      have hs := (hDw l s).1 hx
      obtain ⟨-, -, hm1, hm2, hm3, hm4⟩ := hside hs h0
      have hbz : (cb (s.1, 0)).2 = 0 ↔ a₁ ≤ |s.1| := by
        simp only [cb, max_eq_left hs]
        exact cornerBend_bottom_zero_iff ha hb hk0 hs
      have hg2 : 2 * ε / c ≤ cutGauge φ (C.window (l, s)).1 ↔ a₁ ≤ |s.1| := by
        rw [← not_lt, C.gauge_window_lt_iff hγ2 h.thin.two_mul_div_le h.sheet, not_lt]
      have hz := fun u => C.sign_window_eq_zero_iff l u
      rw [hΦw, hT2 ⟨hm3, hm4⟩, hbz, hgw, hshift s 0 h0, hm1, hz, hz, hg2,
        C.gauge_window_eq_iff hγ2 h.thin.two_mul_div_le h.sheet, C.im_window, C.im_window,
        hshift s 0 h0]
      rcases lt_or_ge |s.1| a₁ with hlt | hge
      · exact iff_of_false (fun hh => hh.1.not_gt hlt)
          fun hh => hh.elim (fun hh => hh.2.not_gt hlt) fun hh => hlt.ne hh.1
      have hcorner : (cb (s.1, 0)).1 = a ↔ |s.1| = a₁ := by
        refine ⟨fun he => ?_, fun he => ?_⟩
        · have hc0 := congrArg Prod.fst (cornerBend_corner (c := k) (T := T) ha hb)
          have hz2 : (cornerBend a a₁ (1 / 2) k T (a₁, 0)).2 = 0 := by
            rw [cornerBend_corner ha hb]
          have h2 : cornerBend a a₁ (1 / 2) k T (|s.1|, 0) =
              cornerBend a a₁ (1 / 2) k T (a₁, 0) := by
            refine Prod.ext ?_ ?_
            · rw [hc0]
              simpa only [cb, max_eq_left hs] using he
            · rw [hz2]
              simpa only [cb, max_eq_left hs] using hbz.2 hge
          exact congrArg Prod.fst
            (injOn_cornerBend ha hb hk0 (by linarith)
              (show (|s.1|, (0 : ℝ)) ∈ Ici a ×ˢ Icc (0 : ℝ) 1 from ⟨hs, h0⟩)
              (show (a₁, (0 : ℝ)) ∈ Ici a ×ˢ Icc (0 : ℝ) 1 from ⟨ha.le, h0⟩) h2)
        · simp only [cb, he, max_eq_left ha.le, cornerBend_corner ha hb]
      have hsign : ∀ (u : Ioo (-1 : ℝ) 1), 0 ≤ P.sign (C.window (l, u)).1 ↔ 0 ≤ P.sign l.1 :=
        fun u => C.le_sign_window_iff (by rw [abs_zero]; linarith [C.margin_pos]) l u
      have hpos : ∀ {v w S S' : ℝ}, v ≠ 0 → w ≠ 0 → (0 ≤ v ↔ 0 ≤ w) → (0 ≤ S ↔ 0 ≤ S') →
          (S = 0 ↔ S' = 0) → (0 ≤ S * (C.width * v) ↔ 0 ≤ S' * (C.width * w)) := by
        intro v w S S' hv hw' h1 h2 h3
        rcases lt_trichotomy S 0 with hS | hS | hS
        · have hS' : S' < 0 := not_le.1 fun hh => hS.not_ge (h2.2 hh)
          rcases le_or_gt 0 v with hv' | hv'
          · have h4 := lt_of_le_of_ne (h1.1 hv') hw'.symm
            have h5 := lt_of_le_of_ne hv' hv.symm
            exact iff_of_false (mul_neg_of_neg_of_pos hS (mul_pos hw h5)).not_ge
              (mul_neg_of_neg_of_pos hS' (mul_pos hw h4)).not_ge
          · have h4 : w < 0 := not_le.1 fun hh => hv'.not_ge (h1.2 hh)
            exact iff_of_true
              (mul_nonneg_of_nonpos_of_nonpos hS.le (mul_neg_of_pos_of_neg hw hv').le)
              (mul_nonneg_of_nonpos_of_nonpos hS'.le (mul_neg_of_pos_of_neg hw h4).le)
        · rw [hS, h3.1 hS]
          simp
        · have hS' : 0 < S' := lt_of_le_of_ne (h2.1 hS.le) fun e => hS.ne' (h3.2 e.symm)
          rcases le_or_gt 0 v with hv' | hv'
          · exact iff_of_true (by positivity)
              (mul_nonneg hS'.le (mul_nonneg hw.le (h1.1 hv')))
          · have h4 : w < 0 := not_le.1 fun hh => hv'.not_ge (h1.2 hh)
            exact iff_of_false (mul_neg_of_pos_of_neg hS (mul_neg_of_pos_of_neg hw hv')).not_ge
              (mul_neg_of_pos_of_neg hS' (mul_neg_of_pos_of_neg hw h4)).not_ge
      rw [and_iff_right hge, and_iff_left hge, hcorner]
      refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
      have hs0 : s.1 ≠ 0 := fun e => by rw [e, abs_zero] at hs; linarith
      refine hpos (fun e => ?_) hs0 hm2 ((hsign _).trans (hsign s).symm)
        ((hz _).trans (hz s).symm)
      rw [e, abs_zero] at hm1
      linarith [(hside hs h0).1]
    · rw [hΦn x 0 hxw, mul_zero, hT2 ⟨le_rfl, by linarith⟩, and_iff_right rfl,
        and_iff_left (hgo x hxw).le]
      exact ⟨fun hh => Or.inl (hh.elim id fun hh => absurd hh.1 (h.thin.div_lt_cutGauge hxw).ne'),
        fun hh => Or.inl (hh.elim id fun hh => absurd hh.1 (hgo x hxw).ne')⟩

end IsGraph

end Bounds

end CutCollar

end Canon.Sutured

end
