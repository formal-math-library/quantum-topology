/-
Rounded corner sequences in which far apart segments may share a coordinate.
-/
import Canon.Lemmas.Grid.RoundedPair

/-!
# Loose corner data

`Grid.RoundStair.IsCorners` asks that two different vertical segments never have nearly the same
first coordinate and two different horizontal ones never nearly the same second coordinate.  When
rows or columns of a picture pass one another this holds only up to segments which are apart in
the other coordinate.  The pair of rounded staircases of such loose data still has no double
points other than the crossings of segments.

* `LowDimensionalTopology.GridPicture.Apart`: two intervals at distance at least one.
* `LowDimensionalTopology.GridPicture.IsLoose`: the loose hypotheses on the two sequences.
* `LowDimensionalTopology.GridPicture.IsLoose.same_or_crossing`: the double points.
* `LowDimensionalTopology.GridPicture.IsLoose.exists_double_point`: every crossing gives one, transversal.
-/

open Real Set Grid.RoundStair

open scoped Real

namespace LowDimensionalTopology.GridPicture

/-- The intervals with the ends `u, v` and `u', v'` are at distance at least one. -/
def Apart (u v u' v' : ℝ) : Prop := max u v + 1 ≤ min u' v' ∨ max u' v' + 1 ≤ min u v

/-- Two sequences of period `n` that move by at least one and at most `K` in a step, and differ by
at least one between different terms of a period, unless the two segments through these terms are
apart in the other coordinate. -/
structure IsLoose (n : ℕ) (K : ℝ) (a b : ℤ → ℝ) : Prop where
  periodic_fst : ∀ q, a (q + n) = a q
  periodic_snd : ∀ q, b (q + n) = b q
  step_fst : ∀ q, 1 ≤ |a (q + 1) - a q| ∧ |a (q + 1) - a q| ≤ K
  step_snd : ∀ q, 1 ≤ |b (q + 1) - b q| ∧ |b (q + 1) - b q| ≤ K
  sep_fst : ∀ q q', |a q - a q'| < 1 →
    (n : ℤ) ∣ q - q' ∨ Apart (b q) (b (q + 1)) (b q') (b (q' + 1))
  sep_snd : ∀ q q', |b q - b q'| < 1 →
    (n : ℤ) ∣ q - q' ∨ Apart (a (q - 1)) (a q) (a (q' - 1)) (a q')

variable {n : ℕ} {K c τ σ : ℝ} {a b : ℤ → ℝ} {q p : ℤ}

/-- Corner data separated in both coordinates are loose. -/
theorem isLoose_of_isCorners (h : IsCorners n K a b) : IsLoose n K a b :=
  ⟨h.periodic_fst, h.periodic_snd, h.step_fst, h.step_snd,
    fun q q' hq => Or.inl (h.sep_fst q q' hq), fun q q' hq => Or.inl (h.sep_snd q q' hq)⟩

namespace IsLoose

/-- The staircases have period `2n`. -/
theorem stair_shift_eq (h : IsLoose n K a b) (c τ : ℝ) (j : ℤ) :
    stair a (shift c (τ + 2 * ((n * j : ℤ) : ℝ))) = stair a (shift c τ) ∧
      stair b (shift c (τ + 2 * ((n * j : ℤ) : ℝ) + 1)) = stair b (shift c (τ + 1)) := by
  constructor
  · rw [shift_add_two_mul, stair_add a fun q => add_mul_eq h.periodic_fst q j]
  · rw [add_right_comm, shift_add_two_mul, stair_add b fun q => add_mul_eq h.periodic_snd q j]

/-- The pair, the roles of the two coordinates exchanged. -/
theorem symm (h : IsLoose n K a b) : IsLoose n K b fun q => a (q - 1) where
  periodic_fst := h.periodic_snd
  periodic_snd q := by rw [← h.periodic_fst (q - 1)]; congr 1; ring
  step_fst := h.step_snd
  step_snd q := by simpa using h.step_fst (q - 1)
  sep_fst q q' hq := by
    simpa only [add_sub_cancel_right] using h.sep_snd q q' hq
  sep_snd q q' hq := by
    refine (h.sep_fst (q - 1) (q' - 1) hq).imp (fun hd => ?_) fun ha => ?_
    · simpa using hd
    · simpa only [sub_add_cancel] using ha

end IsLoose

/-- A point of an interval and one within `1/4` of an end of an interval apart from it differ. -/
theorem Apart.ne_of_near {u v u' v' e X Y S : ℝ} (h : Apart u v u' v')
    (hX : X = u + (v - u) * S) (h0 : 0 ≤ S) (h1 : S ≤ 1) (he : e = u' ∨ e = v')
    (hY : |Y - e| ≤ 1 / 4) : X ≠ Y := by
  intro hXY
  obtain ⟨l, r⟩ := abs_le.1 hY
  have e1 : X ≤ max u v := by
    rcases le_total u v with g | g
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have e2 : min u v ≤ X := by
    rcases le_total u v with g | g
    · exact min_le_of_left_le (by nlinarith)
    · exact min_le_of_right_le (by nlinarith)
  have e3 : min u' v' ≤ e ∧ e ≤ max u' v' := by
    rcases he with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  rcases h with h | h <;> linarith

/-- Two intervals apart have no common point. -/
theorem Apart.ne {u v u' v' X Y S T : ℝ} (h : Apart u v u' v')
    (hX : X = u + (v - u) * S) (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (hY : Y = u' + (v' - u') * T) (g0 : 0 ≤ T) (g1 : T ≤ 1) : X ≠ Y := by
  intro hXY
  rcases h with h | h <;>
  · rcases le_total u v with g | g <;> rcases le_total u' v' with g' | g' <;>
      simp only [max_def, min_def] at h <;> split_ifs at h <;> nlinarith

/-- A vertical part and a horizontal part: the same corner, or a crossing. -/
theorem IsLoose.same_or_crosses (h : IsLoose n K a b) (hc : IsSmall K c)
    (hc' : 0 < c) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1))
    (hσ : σ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2))
    (hx : stair a (shift c τ) = stair a (shift c σ))
    (hy : stair b (shift c (τ + 1)) = stair b (shift c (σ + 1))) :
    (∃ j : ℤ, τ - σ = 2 * ((n * j : ℤ) : ℝ)) ∨
      (Crosses a b q p ∧ τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧
        σ ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2) ∧ stair a (shift c σ) = a q ∧
        stair b (shift c (τ + 1)) = b (p + 1)) := by
  have ha := fun q => (h.step_fst q).2
  have hb := fun q => (h.step_snd q).2
  -- the two ways of meeting at a corner
  have corner1 : (n : ℤ) ∣ q - p → ∃ j : ℤ, τ - σ = 2 * ((n * j : ℤ) : ℝ) := by
    rintro ⟨j, hj⟩
    obtain ⟨e1, e2⟩ := h.stair_shift_eq c σ j
    have hq : (q : ℝ) = p + (n * j : ℤ) := by exact_mod_cast (by omega : q = p + n * j)
    refine ⟨j, ?_⟩
    have := eq_of_corner ha hb (h.step_fst q).1 (h.step_snd q).1 hc
      (σ := σ + 2 * ((n * j : ℤ) : ℝ)) (Or.inl hc') hτ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      (e1.symm ▸ hx) (e2.symm ▸ hy)
    linarith
  have corner2 : (n : ℤ) ∣ q - (p + 1) → ∃ j : ℤ, τ - σ = 2 * ((n * j : ℤ) : ℝ) := by
    rintro ⟨j, hj⟩
    obtain ⟨e1, e2⟩ := h.stair_shift_eq c σ j
    have hq : (q : ℝ) = p + 1 + (n * j : ℤ) := by exact_mod_cast (by omega : q = p + 1 + n * j)
    refine ⟨j, ?_⟩
    have h' := h.symm
    have := eq_of_corner (a := b) (b := fun q => a (q - 1)) (fun q => (h'.step_fst q).2)
      (fun q => (h'.step_snd q).2)
      (h'.step_fst q).1 (h'.step_snd q).1 hc (τ := σ + 2 * ((n * j : ℤ) : ℝ) + 1) (σ := τ + 1)
          (Or.inl hc')
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (e2.trans hy.symm) ?_
    · linarith
    · rw [add_assoc, add_assoc τ, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred,
        stair_shift_pred, e1, hx]
  obtain ⟨eσ, s1, s2⟩ := eq_moving (a := a) hc hσ
  obtain ⟨eτ, t1, t2⟩ := eq_moving (a := b) (q := q) hc
    (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : τ + 1 ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
  have hA : |stair a (shift c σ) - a q| ≤ 1 / 4 := hx ▸ abs_sub_le ha hc hτ
  have hσ' : σ + 1 ∈ Icc (2 * ((p + 1 : ℤ) : ℝ)) (2 * ((p + 1 : ℤ) : ℝ) + 1) :=
    ⟨by push_cast; linarith [hσ.1], by push_cast; linarith [hσ.2]⟩
  have hB : |stair b (shift c (τ + 1)) - b (p + 1)| ≤ 1 / 4 := hy ▸ abs_sub_le hb hc hσ'
  have S0 := smoothTransition.nonneg
  have S1 := smoothTransition.le_one
  by_cases d1 : |a q - a p| < 1
  · refine Or.inl (corner1 ((h.sep_fst _ _ d1).resolve_right fun hA' => ?_))
    exact hA'.ne_of_near eτ (S0 _) (S1 _) (Or.inr rfl) hB rfl
  by_cases d2 : |a q - a (p + 1)| < 1
  · refine Or.inl (corner2 ((h.sep_fst _ _ d2).resolve_right fun hA' => ?_))
    exact hA'.ne_of_near eτ (S0 _) (S1 _) (Or.inl rfl) hB rfl
  by_cases d3 : |b (p + 1) - b q| < 1
  · refine Or.inl (corner2 (dvd_sub_comm.1 ((h.sep_snd _ _ d3).resolve_right fun hA' => ?_)))
    simp only [add_sub_cancel_right] at hA'
    exact hA'.ne_of_near eσ (S0 _) (S1 _) (Or.inr rfl) hA rfl
  by_cases d4 : |b (p + 1) - b (q + 1)| < 1
  · refine Or.inl (corner1 (dvd_sub_comm.1 ?_))
    have h4 := (h.sep_snd _ _ d4).resolve_right fun hA' => by
      simp only [add_sub_cancel_right] at hA'
      exact hA'.ne_of_near eσ (S0 _) (S1 _) (Or.inl rfl) hA rfl
    simpa using h4
  obtain ⟨cA, A1, A2⟩ := strictly_of_near eσ (smoothTransition.nonneg _)
    (smoothTransition.le_one _) hA (not_lt.1 d1) (not_lt.1 d2)
  obtain ⟨cB, B1, B2⟩ := strictly_of_near eτ (smoothTransition.nonneg _)
    (smoothTransition.le_one _) hB (not_lt.1 d3) (not_lt.1 d4)
  obtain ⟨rτ, -, iτ⟩ := eq_of_moving_near (a := a) hb hc hτ B1 B2
  obtain ⟨rσ, -, iσ⟩ := eq_of_moving_near (a := b) (b := fun q => a (q - 1)) (τ := σ + 1)
    (q := p + 1) (fun q => (h.symm.step_snd q).2) hc hσ'
    (by rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]; simpa using A1)
    (by rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred]; simpa using A2)
  refine Or.inr ⟨⟨cA, cB⟩, iτ, ?_, hx.symm.trans rτ, hy.trans rσ⟩
  obtain ⟨i1, i2⟩ := iσ
  push_cast at i1 i2
  exact ⟨by linarith, by linarith⟩

/-- **The double points.**  Two points with the same image are one point of the circle or the
two points over a crossing of a vertical and a horizontal segment. -/
theorem IsLoose.same_or_crossing (h : IsLoose n K a b) (hc : IsSmall K c) {s t : ℝ}
    (hc' : 0 < c)
    (hx : stair a (shift c s) = stair a (shift c t))
    (hy : stair b (shift c (s + 1)) = stair b (shift c (t + 1))) :
    (∃ j : ℤ, s - t = 2 * ((n * j : ℤ) : ℝ)) ∨
      ∃ (q p : ℤ) (τ σ : ℝ), (s = τ ∧ t = σ ∨ t = τ ∧ s = σ) ∧ Crosses a b q p ∧
        τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧ σ ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2) ∧
        stair a (shift c σ) = a q ∧ stair b (shift c (τ + 1)) = b (p + 1) := by
  have ha := fun q => (h.step_fst q).2
  have hb := fun q => (h.step_snd q).2
  obtain ⟨q, hq | hq⟩ := exists_part s <;> obtain ⟨p, hp | hp⟩ := exists_part t
  · left
    have hd : |a q - a p| < 1 := by
      have e1 := abs_le.1 (abs_sub_le ha hc hq)
      have e2 := abs_le.1 (abs_sub_le ha hc hp)
      rw [hx] at e1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨eq', -, -⟩ := eq_moving (a := b) (q := q) hc (τ := s + 1)
      ⟨by linarith [hq.1], by linarith [hq.2]⟩
    obtain ⟨ep', -, -⟩ := eq_moving (a := b) (q := p) hc (τ := t + 1)
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
    obtain ⟨j, hj⟩ := (h.sep_fst _ _ hd).resolve_right fun hA' =>
      hA'.ne eq' (smoothTransition.nonneg _) (smoothTransition.le_one _) ep'
        (smoothTransition.nonneg _) (smoothTransition.le_one _) hy
    refine ⟨j, ?_⟩
    have hq' : (q : ℝ) = p + (n * j : ℤ) := by exact_mod_cast (by omega : q = p + n * j)
    have := injOn_moving hc (q := q) (a := b)
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_snd q).1)))
      (x₁ := s + 1) ⟨by linarith [hq.1], by linarith [hq.2]⟩
      (x₂ := t + 2 * ((n * j : ℤ) : ℝ) + 1) ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (hy.trans (h.stair_shift_eq c t j).2.symm)
    linarith
  · exact (h.same_or_crosses hc hc' hq hp hx hy).imp_right fun hh =>
      ⟨q, p, s, t, Or.inl ⟨rfl, rfl⟩, hh⟩
  · refine (h.same_or_crosses hc hc' hp hq hx.symm hy.symm).imp ?_
      fun hh => ⟨p, q, t, s, Or.inr ⟨rfl, rfl⟩, hh⟩
    rintro ⟨j, hj⟩
    exact ⟨-j, by push_cast at hj ⊢; linarith⟩
  · left
    have hd : |b (q + 1) - b (p + 1)| < 1 := by
      have e1 := abs_le.1 (abs_sub_le hb hc (q := q + 1) (τ := s + 1)
        ⟨by push_cast; linarith [hq.1], by push_cast; linarith [hq.2]⟩)
      have e2 := abs_le.1 (abs_sub_le hb hc (q := p + 1) (τ := t + 1)
        ⟨by push_cast; linarith [hp.1], by push_cast; linarith [hp.2]⟩)
      rw [hy] at e1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨eq', -, -⟩ := eq_moving (a := a) (q := q) hc hq
    obtain ⟨ep', -, -⟩ := eq_moving (a := a) (q := p) hc hp
    obtain ⟨j, hj⟩ := (h.sep_snd _ _ hd).resolve_right fun hA' => by
      simp only [add_sub_cancel_right] at hA'
      exact hA'.ne eq' (smoothTransition.nonneg _) (smoothTransition.le_one _) ep'
        (smoothTransition.nonneg _) (smoothTransition.le_one _) hx
    refine ⟨j, ?_⟩
    have hq' : (q : ℝ) = p + (n * j : ℤ) := by exact_mod_cast (by omega : q = p + n * j)
    have := injOn_moving hc (q := q) (a := a)
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_fst q).1)))
      (x₁ := s) hq (x₂ := t + 2 * ((n * j : ℤ) : ℝ)) ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (hx.trans (h.stair_shift_eq c t j).1.symm)
    linarith

/-- A vertical segment and a horizontal one that cross: the ends of either are a step away from
the other. -/
theorem IsLoose.one_le_abs (h : IsLoose n K a b) (hx : Crosses a b q p) :
    1 ≤ |a q - a p| ∧ 1 ≤ |a q - a (p + 1)| ∧ 1 ≤ |b (p + 1) - b q| ∧
      1 ≤ |b (p + 1) - b (q + 1)| := by
  obtain ⟨hA, hB⟩ := hx
  have per : ∀ f : ℤ → ℝ, (∀ q, f (q + n) = f q) → ∀ u v, (n : ℤ) ∣ u - v → f u = f v := by
    rintro f hf u v ⟨j, hj⟩
    rw [show u = v + n * j by omega, add_mul_eq hf]
  have inside : ∀ {u v u' v' w : ℝ}, Strictly w u v → (w = u' ∨ w = v') → ¬ Apart u v u' v' := by
    intro u v u' v' w hw he hap
    have e3 : min u' v' ≤ w ∧ w ≤ max u' v' := by
      rcases he with rfl | rfl
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    have := le_max_left u v
    have := le_max_right u v
    have := min_le_left u v
    have := min_le_right u v
    rcases hw with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rcases hap with hap | hap <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hlt <;> rw [not_le] at hlt
  · have := per a h.periodic_fst _ _ ((h.sep_fst _ _ hlt).resolve_right (inside hB (Or.inr rfl)))
    rcases hA with ⟨l, r⟩ | ⟨l, r⟩ <;> linarith
  · have := per a h.periodic_fst _ _ ((h.sep_fst _ _ hlt).resolve_right (inside hB (Or.inl rfl)))
    rcases hA with ⟨l, r⟩ | ⟨l, r⟩ <;> linarith
  · have := per b h.periodic_snd _ _ ((h.sep_snd _ _ hlt).resolve_right
      (by simpa only [add_sub_cancel_right] using inside hA (Or.inr rfl)))
    rcases hB with ⟨l, r⟩ | ⟨l, r⟩ <;> linarith
  · have := per b h.periodic_snd _ _ ((h.sep_snd _ _ hlt).resolve_right
      (by simpa only [add_sub_cancel_right] using inside hA (Or.inl rfl)))
    rcases hB with ⟨l, r⟩ | ⟨l, r⟩ <;> linarith

/-- **A crossing of segments gives a double point**, at which both velocities are along the
segments. -/
theorem IsLoose.exists_double_point (h : IsLoose n K a b) (hc : IsSmall K c) (hc' : 0 < c)
    (hx : Crosses a b q p) : ∃ τ σ, τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧
      σ ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2) ∧
      stair a (shift c τ) = a q ∧ stair a (shift c σ) = a q ∧
      stair b (shift c (τ + 1)) = b (p + 1) ∧ stair b (shift c (σ + 1)) = b (p + 1) ∧
      HasDerivAt (fun t => stair a (shift c t)) 0 τ ∧
      HasDerivAt (fun t => stair b (shift c (t + 1))) 0 σ ∧
      (∃ D, HasDerivAt (fun t => stair b (shift c (t + 1))) D τ ∧ 0 < (b (q + 1) - b q) * D) ∧
      ∃ D, HasDerivAt (fun t => stair a (shift c t)) D σ ∧ 0 < (a (p + 1) - a p) * D := by
  obtain ⟨h1, h2, h3, h4⟩ := h.one_le_abs hx
  obtain ⟨τ', hτ', eτ⟩ := exists_eq_moving (fun q => (h.step_snd q).2) hc hx.2 h3 h4
  obtain ⟨σ, hσ, eσ⟩ := exists_eq_moving (fun q => (h.step_fst q).2) hc hx.1 h1 h2
  obtain ⟨τ, rfl⟩ : ∃ τ, τ' = τ + 1 := ⟨τ' - 1, by ring⟩
  have hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1) := ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
  have hσ' : σ + 1 ∈ Icc (2 * ((p + 1 : ℤ) : ℝ)) (2 * ((p + 1 : ℤ) : ℝ) + 1) :=
    ⟨by push_cast; linarith [hσ.1], by push_cast; linarith [hσ.2]⟩
  obtain ⟨rτ, dτ, iτ⟩ := eq_of_moving_near (a := a) (fun q => (h.step_snd q).2) hc hτ
    (by rw [eτ]; linarith) (by rw [eτ]; linarith)
  obtain ⟨rσ, dσ, iσ⟩ := eq_of_moving_near (a := b) (b := fun q => a (q - 1)) (τ := σ + 1)
    (q := p + 1) (fun q => (h.symm.step_snd q).2) hc hσ'
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, eσ]
      simp only [add_sub_cancel_right]
      linarith)
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, eσ]
      simp only [add_sub_cancel_right]
      linarith)
  obtain ⟨D1, hD1, hD1'⟩ := exists_hasDerivAt_moving hc hc'
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_snd q).1))) hτ'
  obtain ⟨D2, hD2, hD2'⟩ := exists_hasDerivAt_moving hc hc'
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_fst p).1))) hσ
  obtain ⟨i1, i2⟩ := iσ
  push_cast at i1 i2
  exact ⟨τ, σ, iτ, ⟨by linarith, by linarith⟩, rτ, eσ, eτ, rσ, dτ, dσ.comp_add_const σ 1,
    ⟨D1, hD1.comp_add_const τ 1, hD1'⟩, D2, hD2, hD2'⟩

end LowDimensionalTopology.GridPicture
