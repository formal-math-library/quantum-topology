/-
Arcs that cut a glued polygon less its middle into discs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.ArcSystem
import Canon.Lemmas.Manifold3.SeifertIsotopy.PolygonStar

/-!
# The arcs of a polygon

Over each pair of sides run parallel radial arcs from the middle disc through the sides and back.
They cut the outside into rectangles and the stars of the vertices.

## Main results

* `Manifold3.SeifertIsotopy.PolygonGluing.exists_arcSystem`: the system, with any number of
  marked centres.
-/

open Set Function Topology Metric Real

noncomputable section

namespace Manifold3.SeifertIsotopy.PolygonGluing

variable {n : ℕ} {B : Type*} [TopologicalSpace B] {F : ℂ → B} (P : PolygonGluing n F)

/-- A point at a corner on a double strip has its height from the end of the side. -/
theorem min_eq_of_cellPoint_eq_slot {k l : ℕ} (hk : k < n) (hl : l < n) {u d : ℝ} (hu : |u| < 2)
    (hd : d ∈ Ico (0 : ℝ) 3) {p : ℝ × ℝ} (hp : p ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1)
    (h : P.cellPoint k u d = P.slot l p) :
    min p.2 (1 - p.2) = |u| / 4 ∧ 1 - d / 3 = slotRadius p.1 := by
  have hmin : ∀ (b : Bool) (a : ℝ),
      min (flipParam b a) (1 - flipParam b a) = min a (1 - a) := fun b a => by
    cases b <;> simp [flipParam, min_comm]
  obtain ⟨l', hl', w, hw, e, hc⟩ := P.slot_eq_polar hl hp.2
  have hwm : min w (1 - w) = min p.2 (1 - p.2) := by
    rcases hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [rfl, hmin _ _]
  have hr : 1 - d / 3 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  rw [e] at h
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [cellPoint, zero_div, add_zero] at h
    exact absurd h.symm (P.apply_polar_ne_spoke hl' hk hw (slotRadius_mem hp.1) hr)
  have ha : |u| / 4 ∈ Ioo (0 : ℝ) 1 := ⟨by have := abs_pos.2 hu0; linarith, by linarith⟩
  rw [P.cellPoint_eq_polar hk,
    P.apply_polar_eq_iff (cornerSide_lt hk _) hl' (flipParam_mem ha _) hw hr
      (slotRadius_mem hp.1)] at h
  refine ⟨?_, h.1⟩
  rw [← hwm]
  rcases h.2 with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
  all_goals simp only [hmin]
  all_goals exact min_eq_left (by linarith)

/-- Where a corner meets the disc of radius `2/3`. -/
theorem cellPoint_mem_disc_iff (k : ℕ) (u : ℝ) {d : ℝ} (hd : d ∈ Ico (0 : ℝ) 3) :
    (P.cellPoint k u d ∈ F '' ball 0 (2 / 3) ↔ 1 < d) ∧
      (P.cellPoint k u d ∈ F '' closedBall 0 (2 / 3) ↔ 1 ≤ d) := by
  have hn : ‖((1 - d / 3 : ℝ) : ℂ) * rim n (k + u / 4)‖ = 1 - d / 3 := by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by linarith [hd.2])]
  have key : ∀ v : ℂ, ‖v‖ < 1 → F v = P.cellPoint k u d → ‖v‖ = 1 - d / 3 := fun v hv h => by
    rw [P.apply_eq_of_norm_lt v _ hv (by rw [hn]; linarith [hd.1]) h, hn]
  refine ⟨⟨?_, fun h => ⟨_, mem_ball_zero_iff.2 (hn.trans_lt (by linarith)), rfl⟩⟩,
    ⟨?_, fun h => ⟨_, mem_closedBall_zero_iff.2 (hn.trans_le (by linarith)), rfl⟩⟩⟩
  · rintro ⟨v, hv, h⟩
    rw [mem_ball_zero_iff] at hv
    linarith [key v (by linarith) h]
  · rintro ⟨v, hv, h⟩
    rw [mem_closedBall_zero_iff] at hv
    linarith [key v (by linarith) h]

/-- A point off the spokes and outside the disc of radius `2/3` is on a double strip. -/
theorem exists_slot_eq {l : ℕ} (hl : l < n) {r s : ℝ} (hr : r ∈ Icc (2 / 3 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ k < n, k < P.partner k ∧ ∃ x ∈ Icc (0 : ℝ) 1, ∃ s', (s' = s ∨ s' = 1 - s) ∧
      F ((r : ℂ) * rim n (l + s)) = P.slot k (x, s') := by
  rcases lt_or_gt_of_ne (P.partner_ne l hl) with h | h
  · refine ⟨P.partner l, P.partner_lt l hl, by rwa [P.partner_partner l hl], 2 - 3 * r / 2,
      ⟨by linarith [hr.2], by linarith [hr.1]⟩, flipParam (P.rev l) s, ?_, ?_⟩
    · cases P.rev l <;> simp [flipParam]
    · rw [P.slot_of_ge (P.partner_lt l hl) (flipParam_mem hs _) (by linarith [hr.2]),
        P.partner_partner l hl, P.rev_partner l hl, slotRadius,
        min_eq_right (by linarith [hr.2])]
      have : flipParam (P.rev l) (flipParam (P.rev l) s) = s := by
        cases P.rev l <;> simp [flipParam]
      rw [this, show (2 / 3 * (1 + (1 - (2 - 3 * r / 2))) : ℝ) = r by ring]
  · refine ⟨l, hl, h, 3 * r / 2 - 1, ⟨by linarith [hr.1], by linarith [hr.2]⟩, s, Or.inl rfl, ?_⟩
    rw [P.slot_of_le l (by linarith [hr.2]), slotRadius, min_eq_left (by linarith [hr.2]),
      show (2 / 3 * (1 + (3 * r / 2 - 1)) : ℝ) = r by ring]

/-- Corners at one point are in one class. -/
theorem cls_eq_of_cellPoint_eq {k k' : ℕ} (hk : k < n) (hk' : k' < n) {u u' d d' : ℝ}
    (hu : |u| < 2) (hu' : |u'| < 2) (hd : d ∈ Ico (0 : ℝ) 3) (hd' : d' ∈ Ico (0 : ℝ) 3)
    (h : P.cellPoint k u d = P.cellPoint k' u' d') : P.cls k = P.cls k' := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨-, -, ho⟩⟩ :=
    (P.cellPoint_eq_iff hk hk' hu hu' hd hd').1 h
  · rfl
  · exact h
  · have := (P.otherHalf_spec hk (decide (u < 0))).2.2.1
    rw [ho] at this
    exact this.symm

/-- The heights of the parallel arcs: they rise evenly from `1/4` to `3/4`. -/
def level (N j : ℕ) : ℝ := 1 / 4 + (j : ℝ) * (1 / (2 * ((N : ℝ) + 1)))

/-- The step of the heights. -/
theorem level_step (N : ℕ) : 0 < 1 / (2 * ((N : ℝ) + 1)) ∧ 1 / (2 * ((N : ℝ) + 1)) ≤ 1 / 2 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [N.cast_nonneg (α := ℝ)]

/-- Neighbouring heights differ by the step. -/
theorem level_succ (N j : ℕ) : level N (j + 1) = level N j + 1 / (2 * ((N : ℝ) + 1)) := by
  simp only [level]
  push_cast
  ring

/-- The first height and the last. -/
theorem level_zero_last (N : ℕ) : level N 0 = 1 / 4 ∧ level N (N + 1) = 3 / 4 := by
  refine ⟨by simp [level], ?_⟩
  simp only [level]
  push_cast
  field_simp
  ring

/-- The heights increase. -/
theorem level_mono (N : ℕ) : StrictMono (level N) :=
  strictMono_nat_of_lt_succ fun j => by linarith [level_succ N j, (level_step N).1]

/-- The heights lie in the middle half of a side. -/
theorem level_mem {N j : ℕ} (hj : j ≤ N + 1) : level N j ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
  ⟨(level_zero_last N).1 ▸ (level_mono N).monotone (Nat.zero_le j),
    (level_zero_last N).2 ▸ (level_mono N).monotone hj⟩

/-- The line is mapped into `(-1, 2)` with the unit interval fixed. -/
theorem exists_lineProfile :
    ∃ κ : ℝ → ℝ, Continuous κ ∧ Injective κ ∧ (∀ x, κ x ∈ Ioo (-1 : ℝ) 2) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, κ x = x) ∧ ∀ x, κ x ∈ Icc (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := by
  let σ : ℝ → ℝ := fun y => y / (1 + |y|)
  let κ : ℝ → ℝ := fun x =>
    (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) + σ (x - projIcc (0 : ℝ) 1 zero_le_one x)
  have hσinj : Injective σ := fun a b h => by
    have := (isOpenEmbedding_softSign 0 (one_ne_zero (α := ℝ))).injective
    exact this (by simp only [one_mul, zero_add]; exact h)
  have hfix : ∀ x ∈ Icc (0 : ℝ) 1, κ x = x := fun x hx => by
    simp [κ, σ, projIcc_of_mem _ hx]
  have hneg : ∀ {y : ℝ}, y < 0 → σ y < 0 := fun h => div_neg_of_neg_of_pos h (by positivity)
  have hpos : ∀ {y : ℝ}, 0 < y → 0 < σ y := fun h => div_pos h (by positivity)
  have hleft : ∀ x < (0 : ℝ), κ x = σ x ∧ κ x < 0 := fun x hx => by
    have : κ x = σ x := by simp [κ, projIcc_of_le_left _ hx.le]
    exact ⟨this, this ▸ hneg hx⟩
  have hright : ∀ x, (1 : ℝ) < x → κ x = 1 + σ (x - 1) ∧ 1 < κ x := fun x hx => by
    have : κ x = 1 + σ (x - 1) := by simp [κ, projIcc_of_right_le _ hx.le]
    exact ⟨this, by linarith [hpos (sub_pos.2 hx)]⟩
  have hicc : ∀ x, κ x ∈ Icc (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := fun x => by
    refine ⟨fun h => ⟨not_lt.1 fun hx => ?_, not_lt.1 fun hx => ?_⟩, fun h => (hfix x h).symm ▸ h⟩
    · linarith [h.1, (hleft x hx).2]
    · linarith [h.2, (hright x hx).2]
  refine ⟨κ, ?_, fun a b h => ?_, fun x => ?_, hfix, hicc⟩
  · have hp : Continuous fun x : ℝ => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    have hσc : Continuous σ := continuous_id.div (by fun_prop) fun y => by positivity
    exact hp.add (hσc.comp (continuous_id.sub hp))
  · by_cases ha : a ∈ Icc (0 : ℝ) 1
    · have hb : b ∈ Icc (0 : ℝ) 1 := (hicc b).1 (h ▸ (hicc a).2 ha)
      rwa [hfix a ha, hfix b hb] at h
    · have hb : b ∉ Icc (0 : ℝ) 1 := fun hb => ha ((hicc a).1 (h.symm ▸ (hicc b).2 hb))
      simp only [mem_Icc, not_and_or, not_le] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hσinj ((hleft a ha).1.symm.trans (h.trans (hleft b hb).1))
      · linarith [(hleft a ha).2, (hright b hb).2]
      · linarith [(hright a ha).2, (hleft b hb).2]
      · have := hσinj (add_left_cancel ((hright a ha).1.symm.trans (h.trans (hright b hb).1)))
        linarith
  · rcases lt_or_ge x 0 with h | h
    · have := abs_lt.1 (abs_softSign_lt_one x)
      rw [(hleft x h).1]
      exact ⟨this.1, by linarith⟩
    rcases lt_or_ge 1 x with h' | h'
    · have := abs_lt.1 (abs_softSign_lt_one (x - 1))
      rw [(hright x h').1]
      exact ⟨by linarith, by linarith⟩
    · rw [hfix x ⟨h, h'⟩]
      exact ⟨by linarith, by linarith⟩

/-- An interval of a side is an open arc of directions. -/
theorem isOpenEmbedding_rim_softSign {l : ℕ} (hl : l < n) (c : ℝ) {h : ℝ} (hh : h ≠ 0)
    (hm : ∀ y : ℝ, c + h * (y / (1 + |y|)) ∈ Ioo (0 : ℝ) 1) :
    IsOpenEmbedding fun y : ℝ => rim n (l + (c + h * (y / (1 + |y|)))) := by
  have ho := isOpenEmbedding_softSign c hh
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_rim n).comp (continuous_const.add ho.continuous))
    (fun y z e => ho.injective
      (eq_of_rim_eq hl hl (Ioo_subset_Ico_self (hm y)) (Ioo_subset_Ico_self (hm z)) e).2) ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hl
  have := isLocalHomeomorph_circleExp.isOpenMap.comp
    (((Homeomorph.mulLeft₀ (2 * π / n) (by positivity)).isOpenMap.comp
      ((Homeomorph.addLeft (l : ℝ)).isOpenMap.comp ho.isOpenMap)))
  convert this using 1
  funext y
  simp [rim]
  ring_nf

/-- **The strip about a radial arc.** -/
theorem exists_strip (hB : ∀ x : B, Surface.IsPlanarAt x) {k : ℕ} (hk : k < n)
    (hkπ : k < P.partner k) {c h : ℝ} (hh : 0 < h) (hhc : h ≤ c) (hch : c + h ≤ 1) :
    ∃ S : ℝ × ℝ → B, IsOpenEmbedding S ∧
      (∀ q, ∃ p ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, S q = P.slot k p ∧ |p.2 - c| < h ∧
        (p.1 ∈ Icc (0 : ℝ) 1 ↔ q.1 ∈ Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, S (t, 0) = P.slot k (t, c)) ∧
      ∃ a b : ℝ → Circle, IsOpenEmbedding a ∧ IsOpenEmbedding b ∧ ∀ t y,
        (t ∈ Icc (0 : ℝ) (1 / 2) → S (t, y) = F (((2 / 3 * (1 + t) : ℝ) : ℂ) * a y)) ∧
        (t ∈ Icc (1 / 2 : ℝ) 1 → S (t, y) = F (((2 / 3 * (2 - t) : ℝ) : ℂ) * b y)) := by
  obtain ⟨κ, hκc, hκinj, hκmem, hκfix, hκicc⟩ := exists_lineProfile
  let ht : ℝ → ℝ := fun y => c + h * (y / (1 + |y|))
  have hht := isOpenEmbedding_softSign c hh.ne'
  have hnear : ∀ y, |ht y - c| < h := fun y => by
    simp only [ht, add_sub_cancel_left, abs_mul, abs_of_pos hh]
    exact mul_lt_of_lt_one_right hh (abs_softSign_lt_one y)
  have hin : ∀ y, ht y ∈ Ioo (0 : ℝ) 1 := fun y => by
    have := abs_lt.1 (hnear y)
    exact ⟨by linarith, by linarith⟩
  have hmem : ∀ q : ℝ × ℝ, (κ q.1, ht q.2) ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 :=
    fun q => ⟨hκmem _, hin _⟩
  let S : ℝ × ℝ → B := fun q => P.slot k (κ q.1, ht q.2)
  refine ⟨S, ?_, fun q => ⟨_, hmem q, rfl, hnear _, hκicc _⟩, fun t ht' => ?_,
    fun y => rim n (k + ht y), fun y => rim n (P.partner k + flipParam (P.rev k) (ht y)),
    isOpenEmbedding_rim_softSign hk c hh.ne' hin, ?_, fun t y => ⟨fun ht' => ?_, fun ht' => ?_⟩⟩
  · have hc : Continuous fun v : ℂ => (κ v.re, ht v.im) :=
      (hκc.comp Complex.continuous_re).prodMk (hht.continuous.comp Complex.continuous_im)
    have h' := P.isOpenEmbedding_slot_comp hB hk hkπ hc
      (fun v w e => Complex.ext (hκinj (Prod.ext_iff.1 e).1) (hht.injective (Prod.ext_iff.1 e).2))
      fun v => hmem (v.re, v.im)
    convert h'.comp Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding using 1
    funext q
    simp [S]
  · simp [S, ht, hκfix t ht']
  · have hlt := P.partner_lt k hk
    have hm := fun y => flipParam_mem (hin y) (P.rev k)
    cases hb : P.rev k
    · simp only [hb, flipParam] at hm ⊢
      exact isOpenEmbedding_rim_softSign hlt c hh.ne' hm
    · simp only [hb, flipParam, ht, if_true] at hm ⊢
      have e : ∀ y : ℝ, 1 - (c + h * (y / (1 + |y|))) = 1 - c + -h * (y / (1 + |y|)) :=
        fun y => by ring
      simp only [e] at hm ⊢
      exact isOpenEmbedding_rim_softSign hlt _ (neg_ne_zero.2 hh.ne') hm
  · show P.slot k _ = _
    rw [hκfix t ⟨ht'.1, by linarith [ht'.2]⟩, P.slot_of_le k ht'.2, slotRadius,
      min_eq_left (by linarith [ht'.2])]
  · show P.slot k _ = _
    rw [hκfix t ⟨by linarith [ht'.1], ht'.2⟩, P.slot_of_ge hk (hin y) ht'.1, slotRadius,
      min_eq_right (by linarith [ht'.1]), show (1 + (1 - t) : ℝ) = 2 - t by ring]

/-- **The chart of a rectangle in a double strip**, centred at its centre. -/
theorem exists_rectangle (hB : ∀ x : B, Surface.IsPlanarAt x) {k : ℕ} (hk : k < n)
    (hkπ : k < P.partner k) {c h : ℝ} (hh : 0 < h) (hhc : 2 * h ≤ c) (hch : c + 2 * h ≤ 1) :
    ∃ D : ℂ → B, IsOpenEmbedding D ∧
      (∀ v, ∃ p ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, D v = P.slot k p ∧ |p.2 - c| < 2 * h ∧
        (p = (1 / 2, c) → v = 0)) ∧
      D '' closedBall 0 1 = P.slot k '' (Icc (0 : ℝ) 1 ×ˢ Icc (c - h) (c + h)) ∧
      D '' ball 0 1 = P.slot k '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (c - h) (c + h)) := by
  obtain ⟨ν, hν, hνb, hνfix⟩ := exists_planeShrink (a := 1) (b := 2) one_pos one_lt_two
  obtain ⟨Q, hQ⟩ := exists_normHomeomorph Complex.equivRealProdCLM
  let sq : ℂ → ℝ × ℝ := fun v => Q (ν v)
  let φ : ℂ → ℝ × ℝ := fun v => (1 / 2 + (sq v).1 / 2, c + h * (sq v).2)
  have hsq : ∀ v, |(sq v).1| < 2 ∧ |(sq v).2| < 2 := fun v =>
    ⟨(norm_fst_le (sq v)).trans_lt ((hQ _).trans_lt (hνb v)),
      (norm_snd_le (sq v)).trans_lt ((hQ _).trans_lt (hνb v))⟩
  have hnear : ∀ v, |(φ v).2 - c| < 2 * h := fun v => by
    simp only [φ, add_sub_cancel_left, abs_mul, abs_of_pos hh]
    linarith [mul_lt_mul_of_pos_left (hsq v).2 hh]
  have hmem : ∀ v, φ v ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 := fun v => by
    have h1 := abs_lt.1 (hsq v).1
    have h2 := abs_lt.1 (hnear v)
    exact ⟨⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩, by linarith, by linarith⟩
  have hφc : Continuous φ := by
    have : Continuous sq := Q.continuous.comp hν.continuous
    fun_prop
  have hφinj : Injective φ := fun v w e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [φ] at e1 e2
    exact hν.injective (Q.injective (Prod.ext (show (sq v).1 = (sq w).1 by linarith)
      (show (sq v).2 = (sq w).2 from mul_left_cancel₀ hh.ne' (by linarith))))
  have h0 : φ 0 = (1 / 2, c) := by
    have : Q 0 = 0 := norm_eq_zero.1 ((hQ 0).trans norm_zero)
    simp [φ, sq, hνfix 0 (by simp), this]
  have hfix : ∀ v, ‖v‖ ≤ 1 → ‖sq v‖ = ‖v‖ := fun v hv => by simp only [sq, hQ, hνfix v hv]
  have hsurj : ∀ p : ℝ × ℝ, ‖((2 * (p.1 - 1 / 2), (p.2 - c) / h) : ℝ × ℝ)‖ ≤ 1 →
      ∃ v, ‖v‖ = ‖((2 * (p.1 - 1 / 2), (p.2 - c) / h) : ℝ × ℝ)‖ ∧ φ v = p := fun p hp => by
    have hn : ‖Q.symm (2 * (p.1 - 1 / 2), (p.2 - c) / h)‖ =
        ‖((2 * (p.1 - 1 / 2), (p.2 - c) / h) : ℝ × ℝ)‖ := by rw [← hQ, Q.apply_symm_apply]
    refine ⟨_, hn, ?_⟩
    simp only [φ, sq, hνfix _ (hn.trans_le hp), Q.apply_symm_apply]
    ext
    · simp
    · simp only
      field_simp
      ring
  refine ⟨P.slot k ∘ φ, P.isOpenEmbedding_slot_comp hB hk hkπ hφc hφinj hmem,
    fun v => ⟨_, hmem v, rfl, hnear v, fun e => hφinj (e.trans h0.symm)⟩, ?_, ?_⟩
  · rw [image_comp]
    refine congrArg _ (subset_antisymm ?_ fun p hp => ?_)
    · rintro _ ⟨v, hv, rfl⟩
      have hn := (hfix v (mem_closedBall_zero_iff.1 hv)).trans_le (mem_closedBall_zero_iff.1 hv)
      have h1 := abs_le.1 ((norm_fst_le (sq v)).trans hn)
      have h2 := abs_le.1 ((norm_snd_le (sq v)).trans hn)
      exact ⟨⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩,
        by simp only [φ]; nlinarith, by simp only [φ]; nlinarith⟩
    · have hp' : ‖((2 * (p.1 - 1 / 2), (p.2 - c) / h) : ℝ × ℝ)‖ ≤ 1 := by
        obtain ⟨h1, h2⟩ := hp
        refine max_le (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (abs_le.2 ⟨?_, ?_⟩)
        · rw [le_div_iff₀ hh]; linarith [h2.1]
        · rw [div_le_one hh]; linarith [h2.2]
      obtain ⟨v, hv, rfl⟩ := hsurj p hp'
      exact ⟨v, mem_closedBall_zero_iff.2 (hv.trans_le hp'), rfl⟩
  · rw [image_comp]
    refine congrArg _ (subset_antisymm ?_ fun p hp => ?_)
    · rintro _ ⟨v, hv, rfl⟩
      have hv' := mem_ball_zero_iff.1 hv
      have hn := (hfix v hv'.le).trans_lt hv'
      have h1 := abs_lt.1 ((norm_fst_le (sq v)).trans_lt hn)
      have h2 := abs_lt.1 ((norm_snd_le (sq v)).trans_lt hn)
      exact ⟨⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩,
        by simp only [φ]; nlinarith, by simp only [φ]; nlinarith⟩
    · have hp' : ‖((2 * (p.1 - 1 / 2), (p.2 - c) / h) : ℝ × ℝ)‖ < 1 := by
        obtain ⟨h1, h2⟩ := hp
        refine max_lt (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (abs_lt.2 ⟨?_, ?_⟩)
        · rw [lt_div_iff₀ hh]; linarith [h2.1]
        · rw [div_lt_one hh]; linarith [h2.2]
      obtain ⟨v, hv, rfl⟩ := hsurj p hp'.le
      exact ⟨v, mem_ball_zero_iff.2 (hv.trans_lt hp'), rfl⟩

/-- A chart of the middle disc in which it is the unit disc. -/
theorem exists_middleChart [T2Space B] (P : PolygonGluing n F)
    (hB : ∀ x : B, Surface.IsPlanarAt x) :
    ∃ G : ℂ → B, IsOpenEmbedding G ∧
      (∀ v : ℂ, ‖v‖ ≤ 4 / 3 → G v = F (((2 / 3 : ℝ) : ℂ) * v)) ∧
      G '' ball 0 1 = F '' ball 0 (2 / 3) ∧ G '' closedBall 0 1 = F '' closedBall 0 (2 / 3) := by
  obtain ⟨μ, hμ, hμb, hμfix⟩ :=
    exists_planeShrink (a := 4 / 3) (b := 3 / 2) (by norm_num) (by norm_num)
  let G : ℂ → B := fun v => F (((2 / 3 : ℝ) : ℂ) * μ v)
  have hn : ∀ (a : ℝ) (v : ℂ), 0 ≤ a → ‖(a : ℂ) * v‖ = a * ‖v‖ := fun a v ha => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  have h23 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hGimg : ∀ v : ℂ, ‖v‖ ≤ 4 / 3 → G v = F (((2 / 3 : ℝ) : ℂ) * v) := fun v hv => by
    simp only [G, hμfix v hv]
  have hG : IsOpenEmbedding G := by
    refine Surface.isOpenEmbedding_of_injective_of_isPlanarAt hB
      (P.continuous.comp (continuous_const.mul hμ.continuous)) fun v w h => hμ.injective ?_
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num : (2 / 3 : ℝ) ≠ 0))
      (P.apply_eq_of_norm_lt _ _ (by rw [hn _ _ h23]; linarith [hμb v])
        (by rw [hn _ _ h23]; linarith [hμb w]) h)
  have hback : ∀ v : ℂ, ((2 / 3 : ℝ) : ℂ) * (((3 / 2 : ℝ) : ℂ) * v) = v := fun v => by
    rw [← mul_assoc, ← Complex.ofReal_mul]
    norm_num
  refine ⟨G, hG, hGimg, ?_, ?_⟩ <;> ext x <;> constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    exact ⟨_, mem_ball_zero_iff.2 (by rw [hn _ _ h23]; linarith), (hGimg v (by linarith)).symm⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    have h' : ‖((3 / 2 : ℝ) : ℂ) * v‖ < 1 := by rw [hn _ _ (by norm_num)]; linarith
    exact ⟨_, mem_ball_zero_iff.2 h', by rw [hGimg _ (by linarith), hback]⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    exact ⟨_, mem_closedBall_zero_iff.2 (by rw [hn _ _ h23]; linarith),
      (hGimg v (by linarith)).symm⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    have h' : ‖((3 / 2 : ℝ) : ℂ) * v‖ ≤ 1 := by rw [hn _ _ (by norm_num)]; linarith
    exact ⟨_, mem_closedBall_zero_iff.2 h', by rw [hGimg _ (by linarith), hback]⟩

/-- Off the middle disc every point is in the star of a vertex or in a rectangle. -/
theorem mem_cell_or_rectangle (P : PolygonGluing n F) (N : ℕ) {x : B}
    (hx : x ∉ F '' ball 0 (2 / 3)) :
    (∃ k < n, x ∈ P.cell (P.cls k) 1) ∨ ∃ k < n, k < P.partner k ∧ ∃ j < N + 1,
      x ∈ P.slot k '' (Icc (0 : ℝ) 1 ×ˢ Icc (level N j) (level N (j + 1))) := by
  obtain ⟨v, hv1, rfl⟩ := P.exists_apply_eq x
  have hv2 : 2 / 3 ≤ ‖v‖ := not_lt.1 fun h => hx ⟨v, mem_ball_zero_iff.2 h, rfl⟩
  obtain ⟨l, hl, s, hs, e⟩ := exists_rim_eq P.pos (Circle.exp (Complex.arg v))
  have hpolar : F v = F ((‖v‖ : ℂ) * rim n (l + s)) := by
    rw [e, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hcell : ∀ k < n, ∀ u : ℝ, |u| ≤ 1 → rim n (k + u / 4) = rim n (l + s) →
      F v ∈ P.cell (P.cls k) 1 := fun k hk u hu he => by
    refine ⟨k, hk, rfl, u, 3 * (1 - ‖v‖), hu, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hpolar, cellPoint, he]
    congr 3
    ring
  rcases le_or_gt s (1 / 4) with h1 | h1
  · exact Or.inl ⟨l, hl, hcell l hl (4 * s)
      (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith) (by ring_nf)⟩
  rcases le_or_gt (3 / 4) s with h2 | h2
  · refine Or.inl ⟨sideCorner n l true, sideCorner_lt hl _, hcell _ (sideCorner_lt hl _)
      (-(4 * (1 - s))) (by rw [abs_neg, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.2]) ?_⟩
    have := rim_corner (sideCorner_lt hl true) true (1 - s)
    rw [cornerSide_sideCorner hl] at this
    simp only [if_true, flipParam, sub_sub_cancel] at this
    rw [← this]
    ring_nf
  obtain ⟨k, hk, hkπ, t, ht, s', hs', he⟩ :=
    P.exists_slot_eq hl ⟨hv2, hv1⟩ (s := s) ⟨by linarith, by linarith⟩
  have hs'' : s' ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    rcases hs' with rfl | rfl <;> constructor <;> linarith
  have hδ := (level_step N).1
  set δ := 1 / (2 * ((N : ℝ) + 1)) with hδdef
  set j := ⌊(s' - 1 / 4) / δ⌋₊ with hj
  have hj1 := Nat.floor_le (a := (s' - 1 / 4) / δ) (div_nonneg (by linarith [hs''.1]) hδ.le)
  have hj2 := Nat.lt_floor_add_one ((s' - 1 / 4) / δ)
  rw [← hj, le_div_iff₀ hδ] at hj1
  rw [← hj, div_lt_iff₀ hδ] at hj2
  have hjN : j < N + 1 := by
    by_contra hcon
    have := (level_mono N).monotone (not_lt.1 hcon)
    rw [(level_zero_last N).2, level, ← hδdef] at this
    linarith [hs''.2]
  refine Or.inr ⟨k, hk, hkπ, j, hjN, (t, s'), ⟨ht, ?_, ?_⟩, by rw [hpolar, he]⟩
  · simp only [level, ← hδdef]
    linarith
  · simp only [level, ← hδdef]
    push_cast
    linarith

/-- **The arc system of a polygon.** -/
theorem exists_arcSystem [T2Space B] (P : PolygonGluing n F)
    (hB : ∀ x : B, Surface.IsPlanarAt x) (N : ℕ) :
    ∃ (G : ℂ → B) (R : ℝ) (C : Finset B), IsOpenEmbedding G ∧ 1 < R ∧ C.card = N ∧
      Disjoint (G '' closedBall 0 R) (C : Set B) ∧ Nonempty (ArcSystem G (C : Set B)) := by
  classical
  obtain ⟨G, hG, hGimg, hGball, hGclosed⟩ := P.exists_middleChart hB
  obtain ⟨hδ, hδ2⟩ := level_step N
  set δ := 1 / (2 * ((N : ℝ) + 1)) with hδdef
  have hsucc : ∀ j, level N (j + 1) = level N j + δ := level_succ N
  let Rep := {k : Fin n // (k : ℕ) < P.partner k}
  let Cls : Finset ℕ := (Finset.range n).image P.cls
  choose S hS hSp hS0 hSa hSb hSao hSbo hSrad using fun a : Rep × Fin (N + 2) =>
    P.exists_strip hB a.1.1.2 a.1.2 (c := level N a.2) (h := δ / 3) (by positivity)
      (by linarith [(level_mem (Nat.lt_succ_iff.1 a.2.2)).1])
      (by linarith [(level_mem (Nat.lt_succ_iff.1 a.2.2)).2])
  choose D hD hDp hDc hDo using fun a : Rep × Fin (N + 1) =>
    P.exists_rectangle hB a.1.1.2 a.1.2 (c := level N a.2 + δ / 2) (h := δ / 2) (by positivity)
      (by linarith [(level_mem (N := N) (j := a.2) (by omega)).1])
      (by linarith [(level_mem (N := N) (j := a.2 + 1) (by omega)).2, hsucc a.2])
  simp only [show ∀ j, level N j + δ / 2 - δ / 2 = level N j from fun j => by ring,
    show ∀ j, level N j + δ / 2 + δ / 2 = level N (j + 1) from fun j => by rw [hsucc]; ring]
    at hDc hDo
  have hCls : ∀ c : Cls, ∃ k < n, P.cls k = c := fun c => by
    obtain ⟨k, hk, e⟩ := Finset.mem_image.1 c.2
    exact ⟨k, Finset.mem_range.1 hk, e⟩
  choose root hroot hrootc using hCls
  choose star hstar hstarr hstarc hstaro using fun c : Cls =>
    P.exists_starChart hB hδ hδ2 (hroot c)
  simp only [hrootc] at hstarr hstarc hstaro
  have hk0 : 0 < P.partner 0 := Nat.pos_of_ne_zero (P.partner_ne 0 P.pos)
  let mark : Fin N → B := fun j => P.slot 0 (1 / 2, level N j + δ / 2)
  have hmarkmem : ∀ j : Fin N,
      ((1 / 2 : ℝ), level N j + δ / 2) ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 := fun j =>
    ⟨⟨by norm_num, by norm_num⟩,
      by dsimp only; linarith [(level_mem (N := N) (j := j) (by omega)).1],
      by dsimp only; linarith [(level_mem (N := N) (j := j + 1) (by omega)).2, hsucc j]⟩
  have hmarkmin : ∀ j : Fin N,
      1 / 4 + δ / 2 ≤ min (level N j + δ / 2) (1 - (level N j + δ / 2)) := fun j => le_min
    (by linarith [(level_mem (N := N) (j := j) (by omega)).1])
    (by linarith [(level_mem (N := N) (j := j + 1) (by omega)).2, hsucc j])
  have hmarkinj : Injective mark := fun i j h => by
    have := (Prod.ext_iff.1
      (P.eq_of_slot_eq P.pos P.pos hk0 hk0 (hmarkmem i) (hmarkmem j) h).2).2
    exact Fin.ext ((level_mono N).injective (add_right_cancel this))
  have hapart : ∀ (i j : ℕ) {a b : ℝ}, |a - level N i| < δ / 3 → |b - level N j| < δ / 3 →
      a = b → i = j := fun i j {a b} ha hb hab => by
    rw [abs_lt] at ha hb
    rcases lt_trichotomy i j with h | h | h
    · linarith [(level_mono N).monotone (Nat.succ_le_of_lt h), hsucc i]
    · exact h
    · linarith [(level_mono N).monotone (Nat.succ_le_of_lt h), hsucc j]
  let eA := (Fintype.equivFin (Rep × Fin (N + 2))).symm
  let eP := (Fintype.equivFin ((Rep × Fin (N + 1)) ⊕ Cls)).symm
  let piece : (Rep × Fin (N + 1)) ⊕ Cls → ℂ → B := Sum.elim D star
  set arcs : Set B := ⋃ i, (fun t => S (eA i) (t, 0)) '' Icc (0 : ℝ) 1 with harcs
  have harc : ∀ (k : Rep) (j : ℕ), j < N + 2 → ∀ x ∈ Icc (0 : ℝ) 1,
      P.slot k.1 (x, level N j) ∈ arcs := fun k j hj x hx =>
    mem_iUnion.2 ⟨eA.symm (k, ⟨j, hj⟩), x, hx, by
      show S (eA (eA.symm _)) (x, 0) = _
      rw [eA.apply_symm_apply, hS0 _ x hx]⟩
  have harcmem : ∀ x ∈ arcs, ∃ (k : Rep) (j : ℕ) (t : ℝ), j ≤ N + 1 ∧
      (t, level N j) ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 ∧ x = P.slot k.1 (t, level N j) :=
    fun x hx => by
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      have hj := level_mem (N := N) (Nat.lt_succ_iff.1 (eA i).2.2)
      exact ⟨(eA i).1, (eA i).2, t, Nat.lt_succ_iff.1 (eA i).2.2,
        ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
          by dsimp only; linarith [hj.1], by dsimp only; linarith [hj.2]⟩, hS0 _ t ht⟩
  have hrectmem : ∀ (a : Rep × Fin (N + 1)) (p : ℝ × ℝ),
      p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (level N a.2) (level N (a.2 + 1)) →
        p ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 := fun a p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      by linarith [hp.2.1, (level_mem (N := N) (j := a.2) (by omega)).1],
      by linarith [hp.2.2, (level_mem (N := N) (j := a.2 + 1) (by omega)).2]⟩
  refine ⟨G, 4 / 3, Finset.univ.map ⟨mark, hmarkinj⟩, hG, by norm_num, by simp, ?_, ⟨
    { arcs := _
      strip := fun i => S (eA i)
      isOpenEmbedding_strip := fun i => hS _
      strip_notMem := ?_
      strip_mem_ball_iff := ?_
      disjoint_strip := ?_
      radial := ?_
      pieces := _
      disc := fun i => piece (eP i)
      isOpenEmbedding_disc := fun i => by
        cases h : eP i with
        | inl a => exact hD a
        | inr c => exact hstar c
      disc_notMem := ?_
      disjoint_ball := ?_
      cover := ?_
      ball_subset := ?_
      sphere_subset := ?_
      inter_subset := ?_ }⟩⟩
  · rw [disjoint_left]
    rintro x ⟨v, hv, rfl⟩ hx
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hx
    rw [mem_closedBall_zero_iff] at hv
    change mark j = _ at hj
    rw [hGimg v hv] at hj
    have hl : ‖((2 / 3 : ℝ) : ℂ) * v‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; linarith
    simp only [mark, P.slot_of_le 0 le_rfl, slotRadius_eq_one_iff.2 rfl] at hj
    rw [P.apply_eq_of_norm_lt _ _ hl (by simp [Circle.norm_coe]) hj.symm] at hl
    simp [Circle.norm_coe] at hl
  · intro i q hq
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hq
    change mark j = S (eA i) q at hj
    obtain ⟨p, hp, e, hnear, -⟩ := hSp (eA i) q
    obtain ⟨-, rfl⟩ := P.eq_of_slot_eq P.pos (eA i).1.1.2 hk0 (eA i).1.2 (hmarkmem j) hp
      (hj.trans e)
    rw [abs_lt] at hnear
    rcases le_or_gt ((eA i).2 : ℕ) (j : ℕ) with h | h
    · linarith [(level_mono N).monotone h]
    · linarith [(level_mono N).monotone (Nat.succ_le_of_lt h), hsucc j]
  · intro i q
    obtain ⟨⟨x, s⟩, hp, e, -, hiff⟩ := hSp (eA i) q
    rw [hGball, e, ← hiff]
    exact (P.slot_mem_disc_iff (eA i).1.1.2 hp.1 hp.2).1
  · intro i i' hii
    refine disjoint_left.2 ?_
    rintro x ⟨q, -, rfl⟩ ⟨q', -, hq⟩
    obtain ⟨p, hp, e, hnear, -⟩ := hSp (eA i) q
    obtain ⟨p', hp', e', hnear', -⟩ := hSp (eA i') q'
    obtain ⟨e1, rfl⟩ := P.eq_of_slot_eq (eA i').1.1.2 (eA i).1.1.2 (eA i').1.2 (eA i).1.2 hp' hp
      (e'.symm.trans (hq.trans e))
    exact hii (eA.injective
      (Prod.ext (Subtype.ext (Fin.ext e1.symm)) (Fin.ext (hapart _ _ hnear hnear' rfl))))
  · intro i
    refine ⟨1 / 4, by norm_num, hSa (eA i), hSb (eA i), hSao _, hSbo _, fun t y =>
      ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rw [(hSrad (eA i) t y).1 ⟨ht.1, by linarith [ht.2]⟩, hGimg, Complex.ofReal_mul, mul_assoc]
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    · rw [(hSrad (eA i) t y).2 ⟨by linarith [ht.1], ht.2⟩, hGimg, Complex.ofReal_mul, mul_assoc]
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
  · intro i v hv hx
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hx
    change mark j = piece (eP i) v at hj
    cases h : eP i with
    | inl a =>
      rw [h] at hj
      obtain ⟨p, hp, e, hnear, hzero⟩ := hDp a v
      obtain ⟨-, rfl⟩ := P.eq_of_slot_eq P.pos a.1.1.2 hk0 a.1.2 (hmarkmem j) hp (hj.trans e)
      rw [abs_lt] at hnear
      rcases lt_trichotomy (j : ℕ) (a.2 : ℕ) with hl | hl | hl
      · linarith [(level_mono N).monotone (Nat.succ_le_of_lt hl), hsucc j]
      · exact hv (hzero (by rw [hl]))
      · linarith [(level_mono N).monotone (Nat.succ_le_of_lt hl), hsucc a.2]
    | inr c =>
      rw [h] at hj
      obtain ⟨k, hk, -, u, d, hu, hd, e⟩ := hstarr c (mem_range_self v)
      have := (P.min_eq_of_cellPoint_eq_slot hk P.pos (hu.trans_lt (by linarith))
        ⟨hd.1, hd.2.trans_lt (by linarith)⟩ (hmarkmem j) (e.symm.trans hj.symm)).1
      linarith [hmarkmin j]
  · intro i
    rw [hGball, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩
    cases h : eP i with
    | inl a =>
      have := mem_image_of_mem (D a) hv
      rw [hDc] at this
      obtain ⟨p, hp, e⟩ := this
      show D a v ∉ _
      rw [← e, (P.slot_mem_disc_iff a.1.1.2 (hrectmem a p hp).1 (hrectmem a p hp).2).1, not_not]
      exact hp.1
    | inr c =>
      have := mem_image_of_mem (star c) hv
      rw [hstarc] at this
      obtain ⟨k, -, -, u, d, -, hd, e⟩ := this
      show star c v ∉ _
      rw [e, (P.cellPoint_mem_disc_iff k u ⟨hd.1, by linarith [hd.2]⟩).1]
      linarith [hd.2]
  · intro x hx
    rw [hGball] at hx
    rcases P.mem_cell_or_rectangle N hx with ⟨k, hk, hm⟩ | ⟨k, hk, hkπ, j, hj, hm⟩
    · refine mem_iUnion.2 ⟨eP.symm (.inr ⟨P.cls k,
        Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)⟩), ?_⟩
      rw [eP.apply_symm_apply]
      show _ ∈ star _ '' _
      rw [hstarc]
      exact hm
    · refine mem_iUnion.2 ⟨eP.symm (.inl (⟨⟨k, hk⟩, hkπ⟩, ⟨j, hj⟩)), ?_⟩
      rw [eP.apply_symm_apply]
      show _ ∈ D _ '' _
      rw [hDc]
      exact hm
  · intro i
    rw [hGclosed]
    rintro _ ⟨v, hv, rfl⟩
    cases h : eP i with
    | inl a =>
      have := mem_image_of_mem (D a) hv
      rw [hDo] at this
      obtain ⟨p, hp, e⟩ := this
      have hpm := hrectmem a p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      show D a v ∉ _
      rw [← e, mem_union, not_or, (P.slot_mem_disc_iff a.1.1.2 hpm.1 hpm.2).2, not_not]
      refine ⟨hp.1, fun hm => ?_⟩
      obtain ⟨k, j, t, hj, htm, e'⟩ := harcmem _ hm
      obtain ⟨-, rfl⟩ := P.eq_of_slot_eq a.1.1.2 k.1.2 a.1.2 k.2 hpm htm e'
      rcases le_or_gt j (a.2 : ℕ) with h' | h'
      · linarith [(level_mono N).monotone h', hp.2.1]
      · linarith [(level_mono N).monotone (Nat.succ_le_of_lt h'), hp.2.2]
    | inr c =>
      have := mem_image_of_mem (star c) hv
      rw [hstaro] at this
      obtain ⟨k, hk, -, u, d, hu, hd, e⟩ := this
      show star c v ∉ _
      rw [e, mem_union, not_or, (P.cellPoint_mem_disc_iff k u ⟨hd.1, by linarith [hd.2]⟩).2]
      refine ⟨hd.2.not_ge, fun hm => ?_⟩
      obtain ⟨k', j, t, hj, htm, e'⟩ := harcmem _ hm
      have hmin := (P.min_eq_of_cellPoint_eq_slot hk k'.1.2 (by linarith)
        ⟨hd.1, by linarith [hd.2]⟩ htm e').1
      dsimp only at hmin
      have := le_min (level_mem hj).1
        (show (1 / 4 : ℝ) ≤ 1 - level N j by linarith [(level_mem hj).2])
      linarith
  · intro i
    rw [hGclosed]
    rintro _ ⟨v, hv, rfl⟩
    rw [← closedBall_sdiff_ball] at hv
    cases h : eP i with
    | inl a =>
      have hmem : D a v ∈ D a '' closedBall 0 1 \ D a '' ball 0 1 := by
        rw [← image_sdiff (hD a).injective]
        exact mem_image_of_mem _ hv
      rw [hDc, hDo] at hmem
      obtain ⟨⟨p, hp, e⟩, hno⟩ := hmem
      show D a v ∈ _
      rw [← e]
      have hpm := hrectmem a p hp
      by_cases hx : p.1 ∈ Ioo (0 : ℝ) 1
      swap
      · exact Or.inl ((P.slot_mem_disc_iff a.1.1.2 hpm.1 hpm.2).2.2 hx)
      refine Or.inr ?_
      have hs : p.2 = level N a.2 ∨ p.2 = level N (a.2 + 1) := by
        by_contra hcon
        rw [not_or] at hcon
        exact hno ⟨p, ⟨hx, lt_of_le_of_ne hp.2.1 (Ne.symm hcon.1), lt_of_le_of_ne hp.2.2 hcon.2⟩, e⟩
      rw [show p = (p.1, p.2) from rfl]
      rcases hs with hs | hs <;> rw [hs]
      exacts [harc a.1 _ (by omega) _ hp.1, harc a.1 _ (by omega) _ hp.1]
    | inr c =>
      have hmem : star c v ∈ star c '' closedBall 0 1 \ star c '' ball 0 1 := by
        rw [← image_sdiff (hstar c).injective]
        exact mem_image_of_mem _ hv
      rw [hstarc, hstaro] at hmem
      obtain ⟨⟨k, hk, hkc, u, d, hu, hd, e⟩, hno⟩ := hmem
      show star c v ∈ _
      rw [e]
      rcases lt_or_ge d 1 with hd1 | hd1
      swap
      · exact Or.inl ((P.cellPoint_mem_disc_iff k u ⟨hd.1, by linarith [hd.2]⟩).2.2 hd1)
      have hu1 : |u| = 1 := le_antisymm hu <| not_lt.1 fun hlt =>
        hno ⟨k, hk, hkc, u, d, hlt, ⟨hd.1, hd1⟩, e⟩
      refine Or.inr ?_
      rw [P.cellPoint_eq_polar hk, hu1]
      obtain ⟨k', hk', hkπ, t, ht, s', hs', he⟩ := P.exists_slot_eq (cornerSide_lt hk _)
        (r := 1 - d / 3) ⟨by linarith, by linarith [hd.1]⟩
        (flipParam_mem (s := (1 : ℝ) / 4) ⟨by norm_num, by norm_num⟩ (decide (u < 0)))
      rw [he]
      have h14 : s' = level N 0 ∨ s' = level N (N + 1) := by
        rw [(level_zero_last N).1, (level_zero_last N).2]
        cases hb : decide (u < 0) <;> simp [hb, flipParam] at hs' <;>
          rcases hs' with rfl | rfl <;> norm_num
      rcases h14 with rfl | rfl
      exacts [harc ⟨⟨k', hk'⟩, hkπ⟩ 0 (by omega) t ht,
        harc ⟨⟨k', hk'⟩, hkπ⟩ (N + 1) (by omega) t ht]
  · have mixed : ∀ (a : Rep × Fin (N + 1)) (c : Cls) (x : B), x ∈ D a '' closedBall 0 1 →
        x ∈ star c '' closedBall 0 1 → x ∈ arcs := by
      intro a c x hxa hxc
      rw [hDc] at hxa
      rw [hstarc] at hxc
      obtain ⟨p, hp, rfl⟩ := hxa
      obtain ⟨k, hk, -, u, d, hu, hd, e⟩ := hxc
      have hmin := (P.min_eq_of_cellPoint_eq_slot hk a.1.1.2 (by linarith)
        ⟨hd.1, by linarith [hd.2]⟩ (hrectmem a p hp) e.symm).1
      have h3 := (level_mem (N := N) (j := a.2) (by omega)).1
      have h4 := (level_mem (N := N) (j := a.2 + 1) (by omega)).2
      rw [show p = (p.1, p.2) from rfl]
      rcases min_choice p.2 (1 - p.2) with hc | hc <;> rw [hc] at hmin
      · rw [show p.2 = level N a.2 from le_antisymm (by linarith) hp.2.1]
        exact harc a.1 _ (by omega) _ hp.1
      · rw [show p.2 = level N (a.2 + 1) from le_antisymm hp.2.2 (by linarith)]
        exact harc a.1 _ (by omega) _ hp.1
    intro i i' hii x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hne : eP i ≠ eP i' := fun e => hii (eP.injective e)
    cases h : eP i with
    | inl a => cases h' : eP i' with
      | inl b =>
        simp only [h, piece, Sum.elim_inl, hDc] at hx1
        simp only [h', piece, Sum.elim_inl, hDc] at hx2
        obtain ⟨p, hp, rfl⟩ := hx1
        obtain ⟨q, hq, e⟩ := hx2
        obtain ⟨e1, rfl⟩ :=
          P.eq_of_slot_eq b.1.1.2 a.1.1.2 b.1.2 a.1.2 (hrectmem b q hq) (hrectmem a p hp) e
        have hab : (a.2 : ℕ) ≠ b.2 := fun hj => hne (by
          rw [h, h', show a = b from Prod.ext (Subtype.ext (Fin.ext e1.symm)) (Fin.ext hj)])
        show P.slot _ _ ∈ arcs
        rw [show q = (q.1, q.2) from rfl]
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · rw [show q.2 = level N (a.2 + 1) from le_antisymm hp.2.2
            (((level_mono N).monotone (Nat.succ_le_of_lt hlt)).trans hq.2.1)]
          exact harc a.1 _ (by omega) _ hp.1
        · rw [show q.2 = level N a.2 from le_antisymm
            (hq.2.2.trans ((level_mono N).monotone (Nat.succ_le_of_lt hlt))) hp.2.1]
          exact harc a.1 _ (by omega) _ hp.1
      | inr c =>
        simp only [h, piece, Sum.elim_inl] at hx1
        simp only [h', piece, Sum.elim_inr] at hx2
        exact mixed a c x hx1 hx2
    | inr c => cases h' : eP i' with
      | inl b =>
        simp only [h, piece, Sum.elim_inr] at hx1
        simp only [h', piece, Sum.elim_inl] at hx2
        exact mixed b c x hx2 hx1
      | inr c' =>
        simp only [h, piece, Sum.elim_inr, hstarc] at hx1
        simp only [h', piece, Sum.elim_inr, hstarc] at hx2
        obtain ⟨k, hk, hkc, u, d, hu, hd, e⟩ := hx1
        obtain ⟨k', hk', hkc', u', d', hu', hd', e'⟩ := hx2
        refine absurd ?_ hne
        rw [h, h', Subtype.ext (a1 := c) (a2 := c') ?_]
        rw [← hkc, ← hkc']
        exact P.cls_eq_of_cellPoint_eq hk hk' (by linarith) (by linarith)
          ⟨hd.1, by linarith [hd.2]⟩ ⟨hd'.1, by linarith [hd'.2]⟩ (e.symm.trans e')

end Manifold3.SeifertIsotopy.PolygonGluing

end
