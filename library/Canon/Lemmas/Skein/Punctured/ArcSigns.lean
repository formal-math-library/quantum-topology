/-
The direction in which a curve in normal position crosses the walls at the ends of its arcs.
-/
import Canon.Lemmas.Skein.Punctured.ArcCount
import Canon.Lemmas.Skein.Punctured.WallParams

/-!
# The direction of the wall crossings at the ends of an arc

The arc number `k` of a curve in normal position runs in the closed unit square of its middle
point.  Where it starts or ends on a wall, the direction in which the curve crosses that wall
tells on which side of the square the end point lies: a function on an interval which stays
between two consecutive integers and has an integer value and a derivative different from zero at
an end of the interval takes there the lower integer if it increases into the interval or
decreases out of it, and the upper one otherwise.

## Main definitions and results

* `Skein.Punctured.wallSign`: the direction, `1` or `-1`, of the crossing of a wall.
* `Skein.Punctured.IsNormal.start_isVert`, `Skein.Punctured.IsNormal.start_isHoriz`,
  `Skein.Punctured.IsNormal.end_isVert`, `Skein.Punctured.IsNormal.end_isHoriz`: the side of the
  unit square on which an arc starts or ends, according to the direction of the crossing.
-/

noncomputable section

namespace Skein.Punctured

open Set Filter Topology

/-- A function with a positive derivative at `a` takes a value greater than `f a` at some point
of every interval `(a, b)`. -/
theorem exists_lt_of_hasDerivAt_pos_right {f : ℝ → ℝ} {a b f' : ℝ} (hf : HasDerivAt f f' a)
    (hf' : 0 < f') (hab : a < b) : ∃ s ∈ Ioo a b, f a < f s := by
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (f (a + t) - f a) :=
    hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hf')
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (b - a) := Ioo_mem_nhdsGT (sub_pos.2 hab)
  obtain ⟨t, ht2, ht3⟩ := (h2.and h3).exists
  refine ⟨a + t, ⟨by linarith [ht3.1], by linarith [ht3.2]⟩, ?_⟩
  rw [smul_eq_mul] at ht2
  by_contra hle
  exact absurd ht2 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 ht3.1).le
    (sub_nonpos.2 (not_lt.1 hle))))

/-- A function with a positive derivative at `b` takes a value less than `f b` at some point
of every interval `(a, b)`. -/
theorem exists_lt_of_hasDerivAt_pos_left {f : ℝ → ℝ} {a b f' : ℝ} (hf : HasDerivAt f f' b)
    (hf' : 0 < f') (hab : a < b) : ∃ s ∈ Ioo a b, f s < f b := by
  have h2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ • (f (b + t) - f b) :=
    hf.tendsto_slope_zero_left.eventually (lt_mem_nhds hf')
  have h3 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo (a - b) (0 : ℝ) := Ioo_mem_nhdsLT (sub_neg.2 hab)
  obtain ⟨t, ht2, ht3⟩ := (h2.and h3).exists
  refine ⟨b + t, ⟨by linarith [ht3.1], by linarith [ht3.2]⟩, ?_⟩
  rw [smul_eq_mul] at ht2
  by_contra hle
  exact absurd ht2 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.2 ht3.2).le
    (sub_nonneg.2 (not_lt.1 hle))))

/-- Let `f` be continuous on `[a, b]` without integer values inside, with an integer value at
`a`.  If `f` increases at `a` this value is the integer below the values inside, if it decreases
the integer above. -/
theorem sub_floor_of_hasDerivAt_left {f : ℝ → ℝ} {a b t f' : ℝ} (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Ioo a b, ∀ m : ℤ, f x ≠ m) (ht : t ∈ Ioo a b) (hd : HasDerivAt f f' a)
    {m : ℤ} (hm : f a = m) :
    (0 < f' → f a - ⌊f t⌋ = 0) ∧ (f' < 0 → f a - ⌊f t⌋ = 1) := by
  have hab : a < b := ht.1.trans ht.2
  have h0 := sub_floor_mem_Icc_of_forall_ne hf hne ht (left_mem_Icc.2 hab.le)
  have hcases : f a - ⌊f t⌋ = 0 ∨ f a - ⌊f t⌋ = 1 := by
    rw [hm] at h0 ⊢
    have h1 : (0 : ℤ) ≤ m - ⌊f t⌋ := by exact_mod_cast h0.1
    have h2 : m - ⌊f t⌋ ≤ (1 : ℤ) := by exact_mod_cast h0.2
    have h3 : m - ⌊f t⌋ = 0 ∨ m - ⌊f t⌋ = 1 := by omega
    rcases h3 with h3 | h3
    · exact Or.inl (by exact_mod_cast h3)
    · exact Or.inr (by exact_mod_cast h3)
  constructor
  · intro hpos
    rcases hcases with h1 | h1
    · exact h1
    · obtain ⟨s, hs, hlt⟩ := exists_lt_of_hasDerivAt_pos_right hd hpos hab
      have h2 := (sub_floor_mem_Icc_of_forall_ne hf hne ht (Ioo_subset_Icc_self hs)).2
      linarith
  · intro hneg
    rcases hcases with h1 | h1
    · obtain ⟨s, hs, hlt⟩ := exists_lt_of_hasDerivAt_pos_right hd.neg (neg_pos.2 hneg) hab
      have h2 := (sub_floor_mem_Icc_of_forall_ne hf hne ht (Ioo_subset_Icc_self hs)).1
      simp only [Pi.neg_apply] at hlt
      linarith
    · exact h1

/-- Let `f` be continuous on `[a, b]` without integer values inside, with an integer value at
`b`.  If `f` increases at `b` this value is the integer above the values inside, if it decreases
the integer below. -/
theorem sub_floor_of_hasDerivAt_right {f : ℝ → ℝ} {a b t f' : ℝ} (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Ioo a b, ∀ m : ℤ, f x ≠ m) (ht : t ∈ Ioo a b) (hd : HasDerivAt f f' b)
    {m : ℤ} (hm : f b = m) :
    (0 < f' → f b - ⌊f t⌋ = 1) ∧ (f' < 0 → f b - ⌊f t⌋ = 0) := by
  have hab : a < b := ht.1.trans ht.2
  have h0 := sub_floor_mem_Icc_of_forall_ne hf hne ht (right_mem_Icc.2 hab.le)
  have hcases : f b - ⌊f t⌋ = 0 ∨ f b - ⌊f t⌋ = 1 := by
    rw [hm] at h0 ⊢
    have h1 : (0 : ℤ) ≤ m - ⌊f t⌋ := by exact_mod_cast h0.1
    have h2 : m - ⌊f t⌋ ≤ (1 : ℤ) := by exact_mod_cast h0.2
    have h3 : m - ⌊f t⌋ = 0 ∨ m - ⌊f t⌋ = 1 := by omega
    rcases h3 with h3 | h3
    · exact Or.inl (by exact_mod_cast h3)
    · exact Or.inr (by exact_mod_cast h3)
  constructor
  · intro hpos
    rcases hcases with h1 | h1
    · obtain ⟨s, hs, hlt⟩ := exists_lt_of_hasDerivAt_pos_left hd hpos hab
      have h2 := (sub_floor_mem_Icc_of_forall_ne hf hne ht (Ioo_subset_Icc_self hs)).1
      linarith
    · exact h1
  · intro hneg
    rcases hcases with h1 | h1
    · exact h1
    · obtain ⟨s, hs, hlt⟩ := exists_lt_of_hasDerivAt_pos_left hd.neg (neg_pos.2 hneg) hab
      have h2 := (sub_floor_mem_Icc_of_forall_ne hf hne ht (Ioo_subset_Icc_self hs)).2
      simp only [Pi.neg_apply] at hlt
      linarith

variable {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-- The middle parameter of the arc number `k` lies strictly between its ends. -/
theorem IsNormal.mid_mem_Ioo (h : IsNormal N c w) (k : ℤ) :
    ((k : ℝ) + 1 / 2) / N ∈ Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 h.1
  exact ⟨(div_lt_div_iff_of_pos_right hN).2 (by linarith),
    (div_lt_div_iff_of_pos_right hN).2 (by linarith)⟩

open Classical in
/-- The direction in which the curve `c` crosses the wall at a wall parameter `s`: `1` if the
coordinate which is an integer at `s` increases there, `-1` if it decreases (the abscissa on a
vertical wall, the ordinate on a horizontal wall). -/
def wallSign (c : ℝ → ℝ × ℝ) (s : ℝ) : ℤ :=
  if IsVert c s then (if 0 < (deriv c s).1 then 1 else -1)
  else if 0 < (deriv c s).2 then 1 else -1

/-- The direction of a crossing is `1` or `-1`. -/
theorem wallSign_eq_one_or (c : ℝ → ℝ × ℝ) (s : ℝ) : wallSign c s = 1 ∨ wallSign c s = -1 := by
  unfold wallSign
  split_ifs <;> simp

/-- An arc of a curve in normal position which starts on a vertical wall starts on the left
side of its square, going to the right, or on the right side, going to the left. -/
theorem IsNormal.start_isVert (h : IsNormal N c w) (k : ℤ) (hv : IsVert c ((k : ℝ) / N)) :
    ((c ((k : ℝ) / N)).1 = ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ ∧ wallSign c ((k : ℝ) / N) = 1) ∨
      ((c ((k : ℝ) / N)).1 = ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ + 1 ∧
        wallSign c ((k : ℝ) / N) = -1) := by
  have hd : (deriv c ((k : ℝ) / N)).1 ≠ 0 := (h.2.2.1 _).1 hv
  obtain ⟨m, hm⟩ := id hv
  have key : (0 < (deriv c ((k : ℝ) / N)).1 →
        (c ((k : ℝ) / N)).1 - ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ = 0) ∧
      ((deriv c ((k : ℝ) / N)).1 < 0 →
        (c ((k : ℝ) / N)).1 - ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ = 1) :=
    sub_floor_of_hasDerivAt_left (f := fun s => (c s).1)
      (continuous_fst.comp h.2.1.1.continuous).continuousOn
      (fun x hx m hm => h.not_isWall k hx (Or.inl ⟨m, hm⟩)) (h.mid_mem_Ioo k)
      (h.2.1.hasDerivAt_fst _) hm
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine Or.inr ⟨by linarith [key.2 hneg], ?_⟩
    rw [wallSign, if_pos hv, if_neg (not_lt.2 hneg.le)]
  · refine Or.inl ⟨by linarith [key.1 hpos], ?_⟩
    rw [wallSign, if_pos hv, if_pos hpos]

/-- An arc of a curve in normal position which starts on a horizontal wall starts on the bottom
side of its square, going up, or on the top side, going down. -/
theorem IsNormal.start_isHoriz (h : IsNormal N c w) (k : ℤ) (hv : IsHoriz c ((k : ℝ) / N)) :
    ((c ((k : ℝ) / N)).2 = ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ ∧ wallSign c ((k : ℝ) / N) = 1) ∨
      ((c ((k : ℝ) / N)).2 = ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ + 1 ∧
        wallSign c ((k : ℝ) / N) = -1) := by
  have hd : (deriv c ((k : ℝ) / N)).2 ≠ 0 := (h.2.2.1 _).2 hv
  have hnv : ¬ IsVert c ((k : ℝ) / N) := fun hv' => h.2.1.not_isVert_and_isHoriz _ ⟨hv', hv⟩
  obtain ⟨m, hm⟩ := id hv
  have key : (0 < (deriv c ((k : ℝ) / N)).2 →
        (c ((k : ℝ) / N)).2 - ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ = 0) ∧
      ((deriv c ((k : ℝ) / N)).2 < 0 →
        (c ((k : ℝ) / N)).2 - ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ = 1) :=
    sub_floor_of_hasDerivAt_left (f := fun s => (c s).2)
      (continuous_snd.comp h.2.1.1.continuous).continuousOn
      (fun x hx m hm => h.not_isWall k hx (Or.inr ⟨m, hm⟩)) (h.mid_mem_Ioo k)
      (h.2.1.hasDerivAt_snd _) hm
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine Or.inr ⟨by linarith [key.2 hneg], ?_⟩
    rw [wallSign, if_neg hnv, if_neg (not_lt.2 hneg.le)]
  · refine Or.inl ⟨by linarith [key.1 hpos], ?_⟩
    rw [wallSign, if_neg hnv, if_pos hpos]

/-- An arc of a curve in normal position which ends on a vertical wall ends on the right side
of its square, going to the right, or on the left side, going to the left. -/
theorem IsNormal.end_isVert (h : IsNormal N c w) (k : ℤ)
    (hv : IsVert c (((k : ℝ) + 1) / N)) :
    ((c (((k : ℝ) + 1) / N)).1 = ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ + 1 ∧
        wallSign c (((k : ℝ) + 1) / N) = 1) ∨
      ((c (((k : ℝ) + 1) / N)).1 = ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ ∧
        wallSign c (((k : ℝ) + 1) / N) = -1) := by
  have hd : (deriv c (((k : ℝ) + 1) / N)).1 ≠ 0 := (h.2.2.1 _).1 hv
  obtain ⟨m, hm⟩ := id hv
  have key : (0 < (deriv c (((k : ℝ) + 1) / N)).1 →
        (c (((k : ℝ) + 1) / N)).1 - ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ = 1) ∧
      ((deriv c (((k : ℝ) + 1) / N)).1 < 0 →
        (c (((k : ℝ) + 1) / N)).1 - ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ = 0) :=
    sub_floor_of_hasDerivAt_right (f := fun s => (c s).1)
      (continuous_fst.comp h.2.1.1.continuous).continuousOn
      (fun x hx m hm => h.not_isWall k hx (Or.inl ⟨m, hm⟩)) (h.mid_mem_Ioo k)
      (h.2.1.hasDerivAt_fst _) hm
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine Or.inr ⟨by linarith [key.2 hneg], ?_⟩
    rw [wallSign, if_pos hv, if_neg (not_lt.2 hneg.le)]
  · refine Or.inl ⟨by linarith [key.1 hpos], ?_⟩
    rw [wallSign, if_pos hv, if_pos hpos]

/-- An arc of a curve in normal position which ends on a horizontal wall ends on the top side
of its square, going up, or on the bottom side, going down. -/
theorem IsNormal.end_isHoriz (h : IsNormal N c w) (k : ℤ)
    (hv : IsHoriz c (((k : ℝ) + 1) / N)) :
    ((c (((k : ℝ) + 1) / N)).2 = ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ + 1 ∧
        wallSign c (((k : ℝ) + 1) / N) = 1) ∨
      ((c (((k : ℝ) + 1) / N)).2 = ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ ∧
        wallSign c (((k : ℝ) + 1) / N) = -1) := by
  have hd : (deriv c (((k : ℝ) + 1) / N)).2 ≠ 0 := (h.2.2.1 _).2 hv
  have hnv : ¬ IsVert c (((k : ℝ) + 1) / N) := fun hv' =>
    h.2.1.not_isVert_and_isHoriz _ ⟨hv', hv⟩
  obtain ⟨m, hm⟩ := id hv
  have key : (0 < (deriv c (((k : ℝ) + 1) / N)).2 →
        (c (((k : ℝ) + 1) / N)).2 - ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ = 1) ∧
      ((deriv c (((k : ℝ) + 1) / N)).2 < 0 →
        (c (((k : ℝ) + 1) / N)).2 - ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ = 0) :=
    sub_floor_of_hasDerivAt_right (f := fun s => (c s).2)
      (continuous_snd.comp h.2.1.1.continuous).continuousOn
      (fun x hx m hm => h.not_isWall k hx (Or.inr ⟨m, hm⟩)) (h.mid_mem_Ioo k)
      (h.2.1.hasDerivAt_snd _) hm
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine Or.inr ⟨by linarith [key.2 hneg], ?_⟩
    rw [wallSign, if_neg hnv, if_neg (not_lt.2 hneg.le)]
  · refine Or.inl ⟨by linarith [key.1 hpos], ?_⟩
    rw [wallSign, if_neg hnv, if_pos hpos]

end Skein.Punctured
