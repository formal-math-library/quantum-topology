import Canon.Other.Proofs.Lemmas.Braid.Braiding.Subdivision

/-!
# The parts of a subdivision in relation to each other

Parts meet only where they follow each other on an arc, a part keeps ahead of its direction at
its left end and behind at its right end, and the push of a part cannot reach a part on the same
side whose middle is further from the origin.
-/

noncomputable section

open Set

namespace Canon.Braiding

open Link (planeCross)

variable {L : Link} {t₀ : Fin L.numComponents → ℝ} {m M ν ρ η w : ℝ}
  (h : Fine L t₀ m M ν ρ η w)
include h

/-- A window stays clear of the ends of its period. -/
theorem Fine.window_subset (k : Part L t₀ w) {t : ℝ} (ht : t ∈ Icc (k.lo - w) (k.hi + w)) :
    t ∈ Ioo (t₀ k.1) (t₀ k.1 + 1) := by
  have hm := h.margin _ _ k.2.1.2
  have := h.w_pos
  exact ⟨by linarith [hm.2.1, h.left_le_lo k, ht.1], by linarith [hm.2.2, h.hi_le_right k, ht.2]⟩

/-- A part whose window reaches the window of a later one on the same component ends where that
one starts. -/
theorem Fine.hi_eq_lo {j k : Part L t₀ w} (hne : j ≠ k) (hjk : j.1 = k.1) (hle : j.lo ≤ k.lo)
    (hmeet : k.lo - w ≤ j.hi + w) : j.hi = k.lo := by
  have hw := h.w_pos
  have hr := h.hi_le_right j
  have hl := h.left_le_lo k
  have hjl := h.left_le_lo j
  have hkr := h.hi_le_right k
  have hlen := (h.length_mem k).1
  obtain ⟨i, x, p⟩ := j
  obtain ⟨i', y, q⟩ := k
  dsimp only at hjk
  subst hjk
  dsimp only at hr hl hjl hkr
  rcases lt_trichotomy x.1.1 y.1.1 with hxy | hxy | hxy
  · linarith [h.apart i x.1 x.2 y.1 y.2 hxy]
  · obtain rfl : x = y := Subtype.ext (Prod.ext hxy ((hxy ▸ x.2.1).unique y.2.1))
    have hx := (h.margin i x.1 x.2).1
    simp only [Part.lo, Part.hi] at hle hmeet ⊢
    rcases lt_trichotomy ((p : ℕ) + 1) q with hpq | hpq | hpq
    · linarith [cut_add_le hw hx hpq]
    · simp [hpq]
    · rcases (show (q : ℕ) ≤ p by omega).eq_or_lt with e | e
      · exact absurd (by simp [Fin.ext e]) hne
      · linarith [cut_add_le hw hx e]
  · linarith [h.apart i y.1 y.2 x.1 x.2 hxy]

theorem Fine.overlap {j k : Part L t₀ w} (hne : j ≠ k) (hjk : j.1 = k.1) {t : ℝ} {n : ℤ}
    (ht : t ∈ Icc (j.lo - w) (j.hi + w)) (hs : t + n ∈ Icc (k.lo - w) (k.hi + w)) :
    n = 0 ∧ (j.hi = k.lo ∧ |t - j.hi| ≤ w ∨ k.hi = j.lo ∧ |t - j.lo| ≤ w) := by
  have hw := h.w_pos
  have hn : n = 0 := by
    have h₁ := h.window_subset j ht
    have h₂ := h.window_subset k hs
    rw [← hjk] at h₂
    have e₁ : (n : ℝ) < (1 : ℤ) := by push_cast; linarith [h₁.1, h₂.2]
    have e₂ : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [h₁.2, h₂.1]
    have := Int.cast_lt.1 e₁
    have := Int.cast_lt.1 e₂
    omega
  subst hn
  rw [Int.cast_zero, add_zero] at hs
  refine ⟨rfl, ?_⟩
  rcases le_total j.lo k.lo with hle | hle
  · have e := h.hi_eq_lo hne hjk hle (by linarith [ht.2, hs.1])
    exact .inl ⟨e, abs_le.2 ⟨by linarith [hs.1], by linarith [ht.2]⟩⟩
  · have e := h.hi_eq_lo hne.symm hjk.symm hle (by linarith [ht.1, hs.2])
    exact .inr ⟨e, abs_le.2 ⟨by linarith [ht.1], by linarith [hs.2]⟩⟩

theorem Fine.ahead_lo (k : Part L t₀ w) {t : ℝ} (ht : t ∈ Icc (k.lo - w) (k.lo + w / 2)) :
    0 < planeCross (L.shadow k.1 k.mid) (L.shadow k.1 t) := by
  have hw := h.w_pos
  have hl := h.length_mem k
  rcases h.lo_eq_or k with e | e
  · have hT : k.mid - k.2.1.1.1 = (k.hi - k.lo) / 2 := by rw [Part.mid, ← e]; ring
    have hneg := h.ahead _ _ k.2.1.2 _ (.inl rfl) k.mid
      (by rw [hT, abs_of_nonneg (by linarith [hl.1])]; linarith [hl.1])
      (by rw [hT, abs_of_nonneg (by linarith [hl.1])]; linarith [hl.2]) t
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    nlinarith [k.isArc.left_slope]
  · have hanti : StrictAntiOn (fun x => planeCross (L.shadow k.1 k.mid) (L.shadow k.1 x))
        (Icc (k.lo - w) k.mid) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
        (fun x _ => (hasDerivAt_planeCross_const _ k.1 x).continuousAt.continuousWithinAt)
        (fun x _ => (hasDerivAt_planeCross_const _ k.1 x).hasDerivWithinAt) fun x hx => ?_
      obtain ⟨hx₁, hx₂⟩ := interior_subset hx
      simp only [Part.mid] at hx₂
      have hx₃ := h.hi_le_right k
      refine h.cross_deriv_neg k ⟨hx₁, by linarith [hl.1]⟩
        (fun h0 => by linarith [(h.turn_lo_eq_zero_iff k).1 h0])
        (fun _ => le_abs.2 (.inr (by linarith [hl.1])))
        (k.isArc.neg x ⟨by linarith, by linarith [hl.1]⟩)
    have hlt : t < k.mid := by simp only [Part.mid]; linarith [ht.2, hl.1]
    simpa [planeCross_self] using hanti ⟨ht.1, hlt.le⟩ ⟨ht.1.trans hlt.le, le_rfl⟩ hlt

theorem Fine.ahead_hi (k : Part L t₀ w) {t : ℝ} (ht : t ∈ Icc (k.hi - w / 2) (k.hi + w)) :
    planeCross (L.shadow k.1 k.mid) (L.shadow k.1 t) < 0 := by
  have hw := h.w_pos
  have hl := h.length_mem k
  rcases h.hi_eq_or k with e | e
  · have hT : k.mid - k.2.1.1.2 = -((k.hi - k.lo) / 2) := by rw [Part.mid, ← e]; ring
    have hneg := h.ahead _ _ k.2.1.2 _ (.inr rfl) k.mid
      (by rw [hT, abs_neg, abs_of_nonneg (by linarith [hl.1])]; linarith [hl.1])
      (by rw [hT, abs_neg, abs_of_nonneg (by linarith [hl.1])]; linarith [hl.2]) t
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    nlinarith [k.isArc.right_slope]
  · have hanti : StrictAntiOn (fun x => planeCross (L.shadow k.1 k.mid) (L.shadow k.1 x))
        (Icc k.mid (k.hi + w)) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
        (fun x _ => (hasDerivAt_planeCross_const _ k.1 x).continuousAt.continuousWithinAt)
        (fun x _ => (hasDerivAt_planeCross_const _ k.1 x).hasDerivWithinAt) fun x hx => ?_
      obtain ⟨hx₁, hx₂⟩ := interior_subset hx
      simp only [Part.mid] at hx₁
      have hx₃ := h.left_le_lo k
      refine h.cross_deriv_neg k ⟨by linarith [hl.1], hx₂⟩
        (fun _ => le_abs.2 (.inl (by linarith [hl.1])))
        (fun h0 => by linarith [(h.turn_hi_eq_zero_iff k).1 h0])
        (k.isArc.neg x ⟨by linarith [hl.1], by linarith⟩)
    have hlt : k.mid < t := by simp only [Part.mid]; linarith [ht.1, hl.1]
    simpa [planeCross_self] using hanti ⟨le_rfl, hlt.le.trans ht.2⟩ ⟨hlt.le, ht.2⟩ hlt

/-- Two parameters in different windows that lie in the opposite order to the middles lie near a
common end, where the velocity is across the direction. -/
theorem Fine.cross_ne_of_reversed {j k : Part L t₀ w} (hne : j ≠ k) (hjk : j.1 = k.1) {t s : ℝ}
    {n : ℤ} (ht : t ∈ Icc (j.lo - w) (j.hi + w)) (hs : s ∈ Icc (k.lo - w) (k.hi + w))
    (hrev : s ≤ t + n ∧ j.mid + n ≤ k.mid ∨ t + n ≤ s ∧ k.mid ≤ j.mid + n) {ξ : ℝ}
    (hξ : ξ ∈ uIcc s (t + n)) :
    planeCross (L.shadow j.1 j.mid) (deriv (L.shadow j.1) ξ) ≠ 0 := by
  have hw := h.w_pos
  have hj := h.length_mem j
  have hk := h.length_mem k
  set z := max (j.lo - w) (k.lo - w - n) with hz
  have hz₁ : j.lo - w ≤ z := le_max_left _ _
  have hz₂ : k.lo - w - n ≤ z := le_max_right _ _
  obtain ⟨hz₃, hz₄⟩ : z ≤ j.hi + w ∧ z ≤ k.hi + w - n := by
    simp only [hz, max_le_iff]
    simp only [Part.mid] at hrev
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hrev <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ht.1, ht.2, hs.1, hs.2, hj.1, hk.1]
  obtain ⟨rfl, hadj⟩ := h.overlap (n := n) hne hjk (t := z) ⟨hz₁, hz₃⟩ ⟨by linarith, by linarith⟩
  simp only [Int.cast_zero, add_zero] at hrev hξ
  have hne0 : ∀ {a b : Part L t₀ w}, a.1 = b.1 → a.hi = b.lo → L.turn a.1 a.hi ≠ 0 := by
    rintro ⟨i, x, p⟩ ⟨i', y, q⟩ rfl e h0
    have e₁ := (h.turn_hi_eq_zero_iff _).1 h0
    have e₂ := (h.turn_lo_eq_zero_iff (⟨i, y, q⟩ : Part L t₀ w)).1 (e ▸ h0)
    have h₁ := (Part.isArc (⟨i, x, p⟩ : Part L t₀ w)).right_slope
    have h₂ := (Part.isArc (⟨i, y, q⟩ : Part L t₀ w)).left_slope
    rw [show x.1.2 = y.1.1 from e₁.symm.trans (e.trans e₂)] at h₁
    exact lt_asymm h₁ h₂
  obtain ⟨hξ₁, hξ₂⟩ := hξ
  rcases hadj with ⟨e, -⟩ | ⟨e, -⟩
  · obtain ⟨hst, -⟩ | ⟨-, hmid⟩ := hrev
    · rw [min_eq_left hst] at hξ₁
      rw [max_eq_right hst] at hξ₂
      exact h.cross_ne j ⟨by linarith [hs.1, hj.1], by linarith [ht.2]⟩
        (fun _ => le_abs.2 (.inl (by linarith [hs.1, hj.1])))
        (fun h0 => absurd h0 (hne0 hjk e))
    · simp only [Part.mid] at hmid
      linarith [hj.1, hk.1]
  · obtain ⟨-, hmid⟩ | ⟨hst, -⟩ := hrev
    · simp only [Part.mid] at hmid
      linarith [hj.1, hk.1]
    · rw [min_eq_right hst] at hξ₁
      rw [max_eq_left hst] at hξ₂
      refine h.cross_ne j ⟨by linarith [ht.1], by linarith [hs.2, hj.1]⟩
        (fun h0 => absurd h0 ?_) (fun _ => le_abs.2 (.inr (by linarith [hs.2, hj.1])))
      rw [hjk, ← e]
      exact hne0 hjk.symm e

/-- A point that the push of a part carries to a point of another part is near it, and nearer to
the origin. -/
theorem Fine.of_pushed {j k : Part L t₀ w} {t s τ : ℝ} (ht : t ∈ Icc (j.lo - w) (j.hi + w))
    (hs : s ∈ Icc (k.lo - w) (k.hi + w)) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hr : sqRadius L j.1 j.mid ≤ sqRadius L k.1 k.mid)
    (he : L.shadow k.1 s = L.shadow j.1 t + τ • push (L.shadow j.1 j.mid) (L.shadow j.1 t)) :
    ‖L.shadow k.1 s - L.shadow j.1 t‖ < η ∧ sqRadius L k.1 s ≤ sqRadius L j.1 t := by
  have hM := h.bounds.pos'
  have hm := h.bounds.pos
  set u := L.shadow j.1 j.mid
  set q := L.shadow j.1 t
  have hu : u ≠ 0 := norm_pos_iff.1 (hm.trans_le (h.bounds.le_shadow _ _))
  have hdot : m ^ 2 / 2 ≤ planeDot q u := h.dot_pos j ht
  have huu : planeDot u u ≤ 2 * M ^ 2 := by
    calc planeDot u u ≤ 2 * ‖u‖ * ‖u‖ := (le_abs_self _).trans (abs_planeDot_le _ _)
      _ ≤ 2 * M * M := by gcongr <;> exact h.bounds.shadow_le _ _
      _ = _ := by ring
  have hdrop : τ * (3 / 16 * m ^ 4) ≤
      (sqRadius L j.1 t - sqRadius L k.1 s) * planeDot u u := by
    have h₁ := planeCross_sq_add_planeDot_sq q u
    have h₂ := planeDot_pushed_self hu τ q
    have h₃ : (m ^ 2 / 2) ^ 2 ≤ planeDot q u ^ 2 := pow_le_pow_left₀ (by positivity) hdot 2
    rw [sqRadius, sqRadius, he]
    nlinarith [mul_le_mul_of_nonneg_left h₃ hτ.1, mul_nonneg hτ.1 (sub_nonneg.2 hτ.2),
      sq_nonneg (planeDot q u)]
  have hle : sqRadius L j.1 t - sqRadius L k.1 s ≤ 40 * M ^ 2 * w := by
    have h₁ := h.bounds.abs_sqRadius_sub_le (i := j.1) j.mid t
    have h₂ := h.bounds.abs_sqRadius_sub_le (i := k.1) k.mid s
    have h₃ := h.abs_sub_mid_le j ht
    have h₄ := h.abs_sub_mid_le k hs
    nlinarith [abs_le.1 h₁, abs_le.1 h₂, sq_nonneg M]
  have huu₀ : 0 < planeDot u u := planeDot_self_pos hu
  have hge : 0 ≤ sqRadius L j.1 t - sqRadius L k.1 s := by
    nlinarith [mul_nonneg hτ.1 (pow_nonneg hm.le 4)]
  refine ⟨?_, by linarith⟩
  rw [he, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  have hτle : τ * (3 / 16 * m ^ 4) ≤ 40 * M ^ 2 * w * (2 * M ^ 2) :=
    hdrop.trans (mul_le_mul hle huu huu₀.le (by have := h.w_pos; positivity))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((norm_push_le u q).trans (mul_le_mul_of_nonneg_left (h.bounds.shadow_le _ _) (by norm_num)))
    hτ.1) ?_
  refine lt_of_mul_lt_mul_right ?_ (pow_nonneg hm.le 4)
  calc τ * (3 * M) * m ^ 4 = τ * (3 / 16 * m ^ 4) * (16 * M) := by ring
    _ ≤ 40 * M ^ 2 * w * (2 * M ^ 2) * (16 * M) :=
      mul_le_mul_of_nonneg_right hτle (by linarith)
    _ = 1280 * M ^ 5 * w := by ring
    _ < _ := h.η_large

/-- The push of a part cannot reach a part on the same side with a middle at least as far from
the origin. -/
theorem Fine.order {j k : Part L t₀ w} (hne : j ≠ k) (hside : j.side ν = k.side ν) {t s τ : ℝ}
    (ht : t ∈ Icc (j.lo - w) (j.hi + w)) (hs : s ∈ Icc (k.lo - w) (k.hi + w))
    (hfar : j.1 = k.1 → ∀ n : ℤ, w / 4 ≤ |t - s - n|) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hr : sqRadius L j.1 j.mid ≤ sqRadius L k.1 k.mid) :
    L.shadow k.1 s ≠ L.shadow j.1 t + τ • push (L.shadow j.1 j.mid) (L.shadow j.1 t) := by
  intro he
  obtain ⟨hclose, hd⟩ := h.of_pushed ht hs hτ hr he
  obtain ⟨hij, n, hn⟩ := h.near (k.side ν) k.1 j.1 s t (h.avoids k hs) (hside ▸ h.avoids j ht)
    hclose
  set y := t + n with hy
  have hn' : |s - y| < ρ := by rw [hy, ← sub_sub]; exact hn
  have hsy : s ≠ y := fun e => by
    have h₁ := hfar hij.symm (-n)
    rw [e, hy] at h₁
    push_cast at h₁
    rw [show t - (t + n) - -(n : ℝ) = 0 by ring, abs_zero] at h₁
    linarith [h.w_pos]
  rw [hij] at he hd hr
  set i := j.1
  have hT : L.shadow i (j.mid + n) = L.shadow i j.mid := L.shadow_add_int i _ n
  set u := L.shadow i j.mid
  -- the pushed point lies on the same line parallel to `u`
  have heq : planeCross u (L.shadow i s) = planeCross u (L.shadow i y) := by
    rw [he, hy, L.shadow_add_int, planeCross_add_right, planeCross_smul_right,
      planeCross_comm u (push _ _), planeCross_push_self, neg_zero, mul_zero, add_zero]
  obtain ⟨ξ, hξ, hξ0⟩ : ∃ ξ ∈ uIcc s y, planeCross u (deriv (L.shadow i) ξ) = 0 := by
    rcases lt_or_gt_of_ne hsy with hlt | hlt
    · obtain ⟨ξ, hξ, h0⟩ := exists_hasDerivAt_eq_zero hlt
        (fun x _ => (hasDerivAt_planeCross_const u i x).continuousAt.continuousWithinAt) heq
        fun x _ => hasDerivAt_planeCross_const u i x
      exact ⟨ξ, uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hξ, h0⟩
    · obtain ⟨ξ, hξ, h0⟩ := exists_hasDerivAt_eq_zero hlt
        (fun x _ => (hasDerivAt_planeCross_const u i x).continuousAt.continuousWithinAt) heq.symm
        fun x _ => hasDerivAt_planeCross_const u i x
      exact ⟨ξ, uIcc_of_ge hlt.le ▸ Ioo_subset_Icc_self hξ, h0⟩
  have hξs : |ξ - s| ≤ ρ := (abs_sub_left_of_mem_uIcc hξ).trans (by rw [abs_sub_comm]; exact hn'.le)
  have hξy : |ξ - y| ≤ ρ :=
    (abs_sub_left_of_mem_uIcc (uIcc_comm s y ▸ hξ)).trans hn'.le
  have hys : |y - (j.mid + n)| ≤ 5 * w := by
    rw [hy, add_sub_add_right_eq_sub]
    exact h.abs_sub_mid_le j ht
  have hks : |s - k.mid| ≤ 5 * w := h.abs_sub_mid_le k hs
  have hw := h.w_le_ρ
  have hw₀ := h.w_pos
  have hturn : |L.turn i ξ| ≤ m ^ 2 / 2 := by
    have h₁ := h.bounds.abs_planeCross_sub_turn_le_linear (i := i) ξ (j.mid + n)
    rw [hT, hξ0, zero_sub, abs_neg] at h₁
    refine h₁.trans ?_
    have h₂ : |j.mid + n - ξ| ≤ 2 * ρ := by
      rw [abs_sub_comm]
      linarith [abs_sub_le ξ y (j.mid + n)]
    calc 2 * M ^ 2 * |j.mid + n - ξ| ≤ 2 * M ^ 2 * (2 * ρ) := by gcongr
      _ ≤ _ := by linarith [h.ρ_small, mul_nonneg (sq_nonneg M) (show 0 ≤ ρ by linarith)]
  have hmem : ∀ x, |ξ - x| ≤ 2 * ρ → x ∈ Icc (ξ - 2 * ρ) (ξ + 2 * ρ) := fun x hx =>
    ⟨by linarith [(abs_le.1 hx).2], by linarith [(abs_le.1 hx).1]⟩
  have hs' := hmem s (by linarith [abs_nonneg (ξ - s)])
  have hy' := hmem y (by linarith [abs_nonneg (ξ - y)])
  have hk' := hmem k.mid (by linarith [abs_sub_le ξ s k.mid])
  have hj' := hmem (j.mid + n) (by linarith [abs_sub_le ξ y (j.mid + n)])
  have hd' : sqRadius L i s ≤ sqRadius L i y := by
    rwa [show sqRadius L i y = sqRadius L i t by simp [sqRadius, hy, L.shadow_add_int]]
  have hr' : sqRadius L i (j.mid + n) ≤ sqRadius L i k.mid := by
    rwa [show sqRadius L i (j.mid + n) = sqRadius L i j.mid by
      simp [sqRadius, L.shadow_add_int]]
  have hR : 8 * M ^ 2 * (2 * ρ) < m ^ 2 := by
    nlinarith [h.ρ_small, pow_pos h.bounds.pos' 2, pow_pos h.bounds.pos 2]
  rcases h.bounds.strictMonoOn_or_strictAntiOn hturn hR with hmono | hanti
  · exact h.cross_ne_of_reversed hne hij.symm ht hs
      (.inl ⟨(hmono.le_iff_le hs' hy').1 hd', (hmono.le_iff_le hj' hk').1 hr'⟩) hξ hξ0
  · exact h.cross_ne_of_reversed hne hij.symm ht hs
      (.inr ⟨(hanti.le_iff_ge hs' hy').1 hd', (hanti.le_iff_ge hj' hk').1 hr'⟩) hξ hξ0

end Canon.Braiding
