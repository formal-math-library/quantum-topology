import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.BirthHandle.Slice

/-!
# The slice of the birth

On the plane `v = 0` the function of the birth has, on the negative half line of a height `w`, the
signs of `u ^ 3 / 3 - u - w ^ 2`, as the cut-off is `1` wherever either is not negative; on the
positive half line it has a single root, since its quotient by `u` increases.

## Main results

* `exists_bentSlice`.
-/

noncomputable section

open Set Real

namespace Canon.CassonHeegaard

open BirthModel

/-- The negative part of the slice of the birth, with the cut-off one. -/
def dipCubic (u : ℝ) : ℝ := u ^ 3 / 3 - u

theorem dipCubic_lt_of_le_neg_one {a b : ℝ} (hab : a < b) (hb : b ≤ -1) :
    dipCubic a < dipCubic b := by
  simp only [dipCubic]
  nlinarith [mul_pos (sub_pos.2 hab) (show 0 < a ^ 2 + a * b + b ^ 2 - 3 by nlinarith)]

theorem dipCubic_lt_of_neg_one_le {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 0) :
    dipCubic b < dipCubic a := by
  simp only [dipCubic]
  nlinarith [mul_pos (sub_pos.2 hab) (show 0 < 3 - (a ^ 2 + a * b + b ^ 2) by nlinarith)]

/-- The dip reaches at most `2 / 3`, at `-1` only. -/
theorem dipCubic_le {u : ℝ} (hu : u ≤ 0) :
    dipCubic u ≤ 2 / 3 ∧ (dipCubic u = 2 / 3 → u = -1) := by
  have h : dipCubic u - 2 / 3 = (u + 1) ^ 2 * (u - 2) / 3 := by simp only [dipCubic]; ring
  refine ⟨by nlinarith [mul_nonneg (sq_nonneg (u + 1)) (show 0 ≤ 2 - u by linarith)], fun he => ?_⟩
  rw [he, sub_self] at h
  rcases mul_eq_zero.1 (show (u + 1) ^ 2 * (u - 2) = 0 by linarith) with h' | h'
  · linarith [(pow_eq_zero_iff two_ne_zero).1 h']
  · linarith

/-- The two knots of the dip: continuous and the ends of where it is above `min (w ^ 2) (2 / 3)`. -/
theorem exists_dipKnots : ∃ k₀ k₁ : ℝ → ℝ, Continuous k₀ ∧ Continuous k₁ ∧ ∀ w,
    -2 ≤ k₀ w ∧ k₀ w ≤ -1 ∧ -1 ≤ k₁ w ∧ k₁ w ≤ 0 ∧
      (2 / 3 ≤ w ^ 2 → k₀ w = -1 ∧ k₁ w = -1) ∧ (w ^ 2 < 2 / 3 → k₀ w < k₁ w) ∧
      ∀ u < 0, (w ^ 2 < dipCubic u ↔ k₀ w < u ∧ u < k₁ w) ∧
        (w ^ 2 = dipCubic u ↔ w ^ 2 ≤ 2 / 3 ∧ (u = k₀ w ∨ u = k₁ w)) := by
  set m : ℝ → ℝ := fun w => min (w ^ 2) (2 / 3)
  set c₀ : ℝ → ℝ := fun u => max (-2) (min u (-1))
  set c₁ : ℝ → ℝ := fun u => max (-1) (min u 0)
  obtain ⟨k₀, hk₀c, hk₀⟩ := exists_continuous_zero
    (F := fun w u => dipCubic (c₀ u) + (u - c₀ u) - m w) (fun u => by simp only [m]; fun_prop)
    (fun w u u' h => by
      have hc : c₀ u ≤ c₀ u' := max_le_max le_rfl (min_le_min_right _ h.le)
      show dipCubic (c₀ u) + (u - c₀ u) - m w < dipCubic (c₀ u') + (u' - c₀ u') - m w
      rcases hc.lt_or_eq with hc | hc
      · have := dipCubic_lt_of_le_neg_one hc (max_le (by norm_num) (min_le_right _ _))
        have hd : c₀ u' - c₀ u ≤ u' - u := by
          simp only [c₀]
          rcases le_total u (-2) with h1 | h1 <;> rcases le_total u (-1) with h2 | h2 <;>
            rcases le_total u' (-2) with h3 | h3 <;> rcases le_total u' (-1) with h4 | h4 <;>
            simp [h1, h2, h3, h4] <;> linarith
        linarith
      · rw [hc]; linarith)
    fun w => by
      have hm0 : 0 ≤ m w := le_min (sq_nonneg _) (by norm_num)
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc (show (-2 : ℝ) ≤ -1 by norm_num)
        (show ContinuousOn dipCubic (Icc (-2) (-1)) by unfold dipCubic; fun_prop)
        (show m w ∈ Icc (dipCubic (-2)) (dipCubic (-1)) from
          ⟨by norm_num [dipCubic]; linarith, (min_le_right _ _).trans (by norm_num [dipCubic])⟩)
      refine ⟨u, ?_⟩
      show dipCubic (c₀ u) + (u - c₀ u) - m w = 0
      simp only [c₀]
      rw [min_eq_left hu.2, max_eq_right hu.1, he]
      ring
  obtain ⟨k₁, hk₁c, hk₁⟩ := exists_continuous_zero
    (F := fun w u => m w - dipCubic (c₁ u) + (u - c₁ u)) (fun u => by simp only [m]; fun_prop)
    (fun w u u' h => by
      have hc : c₁ u ≤ c₁ u' := max_le_max le_rfl (min_le_min_right _ h.le)
      show m w - dipCubic (c₁ u) + (u - c₁ u) < m w - dipCubic (c₁ u') + (u' - c₁ u')
      rcases hc.lt_or_eq with hc | hc
      · have := dipCubic_lt_of_neg_one_le (le_max_left _ _) hc
          (max_le (by norm_num) (min_le_right _ _))
        have hd : c₁ u' - c₁ u ≤ u' - u := by
          simp only [c₁]
          rcases le_total u (-1) with h1 | h1 <;> rcases le_total u 0 with h2 | h2 <;>
            rcases le_total u' (-1) with h3 | h3 <;> rcases le_total u' 0 with h4 | h4 <;>
            simp [h1, h2, h3, h4] <;> linarith
        linarith
      · rw [hc]; linarith)
    fun w => by
      have hm0 : 0 ≤ m w := le_min (sq_nonneg _) (by norm_num)
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 0 by norm_num)
        (show ContinuousOn dipCubic (Icc (-1) 0) by unfold dipCubic; fun_prop)
        (show m w ∈ Icc (dipCubic 0) (dipCubic (-1)) from
          ⟨by simpa [dipCubic] using hm0, (min_le_right _ _).trans (by norm_num [dipCubic])⟩)
      refine ⟨u, ?_⟩
      show m w - dipCubic (c₁ u) + (u - c₁ u) = 0
      simp only [c₁]
      rw [min_eq_left hu.2, max_eq_right hu.1, he]
      ring
  refine ⟨k₀, k₁, hk₀c, hk₁c, fun w => ?_⟩
  have hm0 : 0 ≤ m w := le_min (sq_nonneg _) (by norm_num)
  have hm1 : m w ≤ 2 / 3 := min_le_right _ _
  obtain ⟨hl₀, hr₀⟩ : -2 ≤ k₀ w ∧ k₀ w ≤ -1 := by
    constructor <;> by_contra! h
    · have := (hk₀ w (-2)).2.2.2 h
      norm_num [c₀, dipCubic] at this
      linarith
    · have := (hk₀ w (-1)).1.2 h
      norm_num [c₀, dipCubic] at this
      linarith
  obtain ⟨hl₁, hr₁⟩ : -1 ≤ k₁ w ∧ k₁ w ≤ 0 := by
    constructor <;> by_contra! h
    · have := (hk₁ w (-1)).2.2.2 h
      norm_num [c₁, dipCubic] at this
      linarith
    · have := (hk₁ w 0).1.2 h
      norm_num [c₁, dipCubic] at this
      linarith
  have he₀ : dipCubic (k₀ w) = m w := by
    have he := (hk₀ w (k₀ w)).2.1.2 rfl
    simp only [c₀] at he
    rw [min_eq_left hr₀, max_eq_right hl₀] at he
    linarith
  have he₁ : dipCubic (k₁ w) = m w := by
    have he := (hk₁ w (k₁ w)).2.1.2 rfl
    simp only [c₁] at he
    rw [min_eq_left hr₁, max_eq_right hl₁] at he
    linarith
  have h01 : 2 / 3 ≤ w ^ 2 → k₀ w = -1 ∧ k₁ w = -1 := fun hw =>
    ⟨(dipCubic_le (by linarith)).2 (he₀.trans (min_eq_right hw)),
      (dipCubic_le hr₁).2 (he₁.trans (min_eq_right hw))⟩
  have hne : w ^ 2 < 2 / 3 → k₀ w < k₁ w := fun hw => by
    refine (hr₀.trans hl₁).lt_of_ne fun h => ?_
    have : k₀ w = -1 := le_antisymm hr₀ (h ▸ hl₁)
    rw [this] at he₀
    norm_num [dipCubic] at he₀
    linarith [min_le_left (w ^ 2) (2 / 3)]
  refine ⟨hl₀, hr₀, hl₁, hr₁, h01, hne, fun u hu => ?_⟩
  -- on either side of `-1` the dip is monotone, so its levels are hit at the knots only
  have cmp : (u ≤ -1 → (m w < dipCubic u ↔ k₀ w < u) ∧ (m w = dipCubic u ↔ u = k₀ w)) ∧
      (-1 ≤ u → (m w < dipCubic u ↔ u < k₁ w) ∧ (m w = dipCubic u ↔ u = k₁ w)) := by
    constructor <;> intro h
    · rcases lt_trichotomy (k₀ w) u with h' | h' | h'
      · have := dipCubic_lt_of_le_neg_one h' h
        exact ⟨iff_of_true (by linarith) h', iff_of_false (by linarith) h'.ne'⟩
      · subst h'
        exact ⟨iff_of_false he₀.le.not_gt (lt_irrefl _), iff_of_true he₀.symm rfl⟩
      · have := dipCubic_lt_of_le_neg_one h' hr₀
        exact ⟨iff_of_false (by linarith) h'.not_gt, iff_of_false (by linarith) h'.ne⟩
    · rcases lt_trichotomy u (k₁ w) with h' | h' | h'
      · have := dipCubic_lt_of_neg_one_le h h' hr₁
        exact ⟨iff_of_true (by linarith) h', iff_of_false (by linarith) h'.ne⟩
      · subst h'
        exact ⟨iff_of_false he₁.le.not_gt (lt_irrefl _), iff_of_true he₁.symm rfl⟩
      · have := dipCubic_lt_of_neg_one_le hl₁ h' hu.le
        exact ⟨iff_of_false (by linarith) h'.not_gt, iff_of_false (by linarith) h'.ne'⟩
  have hd := (dipCubic_le hu.le).1
  rcases lt_or_ge (w ^ 2) (2 / 3) with hw | hw
  · have hm : m w = w ^ 2 := min_eq_left hw.le
    have hk₀' : k₀ w < -1 := hr₀.lt_of_ne fun e => by
      rw [e, hm] at he₀
      norm_num [dipCubic] at he₀
      linarith
    have hk₁' : -1 < k₁ w := hl₁.lt_of_ne fun e => by
      rw [← e, hm] at he₁
      norm_num [dipCubic] at he₁
      linarith
    rw [← hm]
    rcases le_total u (-1) with h | h
    · obtain ⟨c1, c2⟩ := cmp.1 h
      rw [c1, c2]
      exact ⟨⟨fun h' => ⟨h', by linarith⟩, And.left⟩,
        ⟨fun h' => ⟨hm1, .inl h'⟩, fun h' => h'.2.resolve_right (by linarith)⟩⟩
    · obtain ⟨c1, c2⟩ := cmp.2 h
      rw [c1, c2]
      exact ⟨⟨fun h' => ⟨by linarith, h'⟩, And.right⟩,
        ⟨fun h' => ⟨hm1, .inr h'⟩, fun h' => h'.2.resolve_left (by linarith)⟩⟩
  · obtain ⟨e₀, e₁⟩ := h01 hw
    refine ⟨iff_of_false (by linarith) (fun h => by linarith), fun h => ?_, ?_⟩
    · exact ⟨by linarith, .inl (((dipCubic_le hu.le).2 (by linarith)).trans e₀.symm)⟩
    · rintro ⟨h, e | e⟩ <;>
      · rw [show u = -1 by linarith]
        norm_num [dipCubic]
        linarith

/-- On the negative half line the slice of the birth has the signs of the dip less `w ^ 2`. -/
theorem bentHeight_neg_iff {u : ℝ} (hu : u < 0) (w : ℝ) :
    (0 < bentHeight (u, w) 0 ↔ w ^ 2 < dipCubic u) ∧
      (bentHeight (u, w) 0 = 0 ↔ w ^ 2 = dipCubic u) := by
  set ρ := smoothTransition (2 - (u ^ 2 + w ^ 2) / 1024)
  have hb : bentHeight (u, w) 0 = u ^ 3 / 3 + u - w ^ 2 - 2 * ρ * u := by
    simp [bentHeight, flatHeight, ρ]
  have hρ1 : ρ ≤ 1 := smoothTransition.le_one _
  rw [hb, dipCubic]
  have hsmall : 0 ≤ u ^ 3 / 3 + u - w ^ 2 - 2 * ρ * u ∨ w ^ 2 ≤ u ^ 3 / 3 - u → ρ = 1 :=
    fun h => by
    have h' : w ^ 2 ≤ u ^ 3 / 3 - u := h.elim (fun h => by nlinarith) id
    have h3 : u ^ 2 ≤ 3 := by
      by_contra! h3
      nlinarith [sq_nonneg w]
    have : w ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u + 1), sq_nonneg w]
    exact smoothTransition.one_of_one_le (by linarith)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hsmall (.inl h.le)] at h; linarith
  · rw [hsmall (.inr h.le)]; linarith
  · rw [hsmall (.inl h.ge)] at h; linarith
  · rw [hsmall (.inr h.le)]; linarith

/-- The quotient of the slice of the birth by `u`, on `u ≥ 1`, continued below. -/
def bentQuotient (w u : ℝ) : ℝ :=
  max u 1 ^ 2 / 3 + 1 - 2 * smoothTransition (2 - (max u 1 ^ 2 + w ^ 2) / 1024) -
    w ^ 2 / max u 1 + min (u - 1) 0

/-- The quotient increases. -/
theorem strictMono_bentQuotient (w : ℝ) : StrictMono (bentQuotient w) := by
  intro u u' h
  have hx : 1 ≤ max u 1 := le_max_right _ _
  have hle : max u 1 ≤ max u' 1 := max_le_max_right 1 h.le
  have hsq : max u 1 ^ 2 ≤ max u' 1 ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
  have h1 : smoothTransition (2 - (max u' 1 ^ 2 + w ^ 2) / 1024) ≤
      smoothTransition (2 - (max u 1 ^ 2 + w ^ 2) / 1024) := smoothTransition.monotone (by linarith)
  have h2 : w ^ 2 / max u' 1 ≤ w ^ 2 / max u 1 :=
    div_le_div_of_nonneg_left (sq_nonneg w) (by linarith) hle
  simp only [bentQuotient]
  rcases le_or_gt u' 1 with h3 | h3
  · rw [min_eq_left (show u - 1 ≤ 0 by linarith), min_eq_left (show u' - 1 ≤ 0 by linarith)]
    linarith
  · have hlt : max u 1 ^ 2 < max u' 1 ^ 2 :=
      pow_lt_pow_left₀ (by rw [max_eq_left h3.le]; exact max_lt h h3) (by linarith) two_ne_zero
    have : min (u - 1) 0 ≤ min (u' - 1) 0 := min_le_min_right _ (by linarith)
    linarith

/-- At `1` the quotient is negative, and so is the slice up to there. -/
theorem bentQuotient_one_neg (w : ℝ) :
    bentQuotient w 1 < 0 ∧ ∀ u, 0 ≤ u → u ≤ 1 →
      bentHeight (u, w) 0 ≤ 0 ∧ (bentHeight (u, w) 0 = 0 → u = 0 ∧ w = 0) := by
  refine ⟨?_, fun u hu hu1 => ?_⟩
  · simp only [bentQuotient, max_self]
    norm_num
    rcases le_or_gt (w ^ 2) 4 with hw | hw
    · rw [smoothTransition.one_of_one_le (by linarith)]
      nlinarith
    · linarith [smoothTransition.nonneg (2 - (1 + w ^ 2) / 1024)]
  · simp only [bentHeight, flatHeight, max_self, add_zero]
    rcases le_or_gt (w ^ 2) 4 with hw | hw
    · rw [smoothTransition.one_of_one_le (by nlinarith)]
      have h3 : u ^ 3 ≤ u := by nlinarith [pow_le_one₀ (n := 2) hu hu1]
      refine ⟨by nlinarith, fun h => ?_⟩
      have : u = 0 := by nlinarith
      subst this
      exact ⟨rfl, (pow_eq_zero_iff two_ne_zero).1 (by linarith)⟩
    · have := smoothTransition.nonneg (2 - (u ^ 2 + w ^ 2) / 1024)
      have h3 : u ^ 3 ≤ 1 := pow_le_one₀ hu hu1
      exact ⟨by nlinarith, fun h => by nlinarith⟩

/-- The slice of the birth. -/
theorem exists_bentSlice :
    ∃ k, SliceKnots (fun p => bentHeight p 0) k ∧ IsFarKnots k := by
  obtain ⟨k₀, k₁, hk₀, hk₁, hk⟩ := exists_dipKnots
  have hKc : Continuous fun q : ℝ × ℝ => bentQuotient q.1 q.2 := by
    have := (smoothTransition.contDiff (n := 0)).continuous
    unfold bentQuotient
    fun_prop (disch := exact fun x => (lt_max_of_lt_right one_pos).ne')
  obtain ⟨k₂, hk₂c, hk₂⟩ := exists_continuous_zero (F := bentQuotient)
    (fun u => by
      simpa [Function.comp_def] using hKc.comp (continuous_id.prodMk (continuous_const (y := u))))
    strictMono_bentQuotient fun w => by
      have h2 : 0 ≤ bentQuotient w (|w| + 3) := by
        have hw := abs_nonneg w
        simp only [bentQuotient]
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        have hρ := smoothTransition.le_one (2 - ((|w| + 3) ^ 2 + w ^ 2) / 1024)
        have : w ^ 2 / (|w| + 3) ≤ |w| :=
          (div_le_iff₀ (by linarith)).2 (by nlinarith [sq_abs w])
        nlinarith
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc
        (show (1 : ℝ) ≤ |w| + 3 by linarith [abs_nonneg w])
        (hKc.comp (Continuous.prodMk_right w)).continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨(bentQuotient_one_neg w).1.le, h2⟩)
      exact ⟨u, hu⟩
  have h2 : ∀ w, 1 < k₂ w := fun w => (hk₂ w 1).1.1 (bentQuotient_one_neg w).1
  have hsign : ∀ u w, 1 ≤ u → bentHeight (u, w) 0 = u * bentQuotient w u := fun u w hu => by
    simp only [bentQuotient, bentHeight, flatHeight, max_self, add_zero]
    rw [max_eq_left hu, min_eq_right (by linarith), add_zero]
    field_simp
    ring
  have hfar : ∀ w, 2116 ≤ w ^ 2 → k₂ w = cubicRoot (w ^ 2) := fun w hw => by
    refine ((hk₂ w _).2.1.1 ?_).symm
    have hc : 1 ≤ cubicRoot (w ^ 2) := by
      rw [← cubicRoot_eq 1]
      exact strictMono_cubicRoot.monotone (by linarith)
    have h := hsign _ w hc
    rw [bentHeight_eq_flat (by simp; nlinarith)] at h
    simp only [flatHeight, add_zero, cubicRoot_spec, sub_self] at h
    simpa [(zero_lt_one.trans_le hc).ne'] using h.symm
  refine ⟨![k₀, k₁, k₂], ⟨fun i => ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_,
    fun w hw => ?_, fun u w => ?_, fun u w => ?_⟩, fun w hw => ⟨?_, ?_, hfar w hw⟩⟩ <;>
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    obtain ⟨hl₀, hr₀, hl₁, hr₁, h01, hne, hsgn⟩ := hk w
  · fin_cases i <;> assumption
  · linarith
  · linarith
  · exact ⟨fun h => not_lt.1 fun hw => (hne hw).ne h, fun h => (h01 h).1.trans (h01 h).2.symm⟩
  · linarith [h2 w]
  · refine (hk₂ w 50).2.2.1 ?_
    simp only [bentQuotient]
    rw [max_eq_left (by norm_num), min_eq_right (by norm_num),
      smoothTransition.zero_of_nonpos (by nlinarith)]
    linarith
  · rcases lt_or_ge u 0 with hu | hu
    · rw [(bentHeight_neg_iff hu w).1, (hsgn u hu).1, or_iff_left (by linarith [h2 w])]
    rw [or_iff_right (fun h => by linarith [h.2])]
    rcases le_or_gt u 1 with hu1 | hu1
    · exact iff_of_false ((bentQuotient_one_neg w).2 u hu hu1).1.not_gt (by linarith [h2 w])
    · rw [hsign u w hu1.le, mul_pos_iff_of_pos_left (by linarith)]
      exact (hk₂ w u).2.2
  · rcases lt_or_ge u 0 with hu | hu
    · rw [(bentHeight_neg_iff hu w).2, (hsgn u hu).2,
        or_iff_right (show ¬u = k₂ w by linarith [h2 w])]
    rcases le_or_gt u 1 with hu1 | hu1
    · constructor
      · intro h
        obtain ⟨rfl, rfl⟩ := ((bentQuotient_one_neg w).2 u hu hu1).2 h
        refine .inr ⟨by norm_num, .inr ?_⟩
        by_contra hne'
        have hk0 : k₁ 0 < 0 := hr₁.lt_of_ne (Ne.symm hne')
        have := ((hsgn _ hk0).2.2 ⟨by norm_num, .inr rfl⟩)
        nlinarith [show dipCubic (k₁ 0) = k₁ 0 * (k₁ 0 ^ 2 - 3) / 3 by simp only [dipCubic]; ring,
          mul_pos_of_neg_of_neg hk0 (show k₁ 0 ^ 2 - 3 < 0 by nlinarith)]
      · rintro (h | ⟨hw, h | h⟩)
        · linarith [h2 w]
        · linarith
        · have hu0 : u = 0 := le_antisymm (h ▸ hr₁) hu
          subst hu0
          have hw0 : w = 0 := by
            by_contra hw0
            have hwp : 0 < w ^ 2 := by positivity
            -- just left of `0` the dip is below `w ^ 2`, yet above it between the knots
            rcases hw.lt_or_eq with hw' | hw'
            · set x := max (k₀ w / 2) (-(w ^ 2) / 2)
              have hx : x < 0 := max_lt (by linarith) (by linarith)
              have hx' : -(w ^ 2) / 2 ≤ x := le_max_right _ _
              have hx2 : k₀ w < x := (show k₀ w < k₀ w / 2 by linarith).trans_le (le_max_left _ _)
              have := (hsgn x hx).1.2 ⟨hx2, h ▸ hx⟩
              simp only [dipCubic] at this
              nlinarith [pow_nonneg (neg_nonneg.2 hx.le) 3]
            · linarith [(h01 hw'.ge).2]
          subst hw0
          simp [bentHeight, flatHeight]
    · rw [hsign u w hu1.le, mul_eq_zero, or_iff_right (by linarith : u ≠ 0), (hk₂ w u).2.1,
        or_iff_left (fun h => by rcases h.2 with h' | h' <;> linarith)]
  · exact (h01 (by linarith)).1
  · exact (h01 (by linarith)).2

end Canon.CassonHeegaard
