import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.GraphLevels

/-!
# From the square domain to the drawn-in quadrant domain

Column by column the three graphs of the square domain go linearly to those of the quadrant
domain, and the line is moved so that the corners match. This carries walls onto walls and is the
identity far out.

## Main definitions

* `Canon.SeifertHandle.graphWall`: the walls of the drawn-in quadrant domain;
* `Canon.SeifertHandle.interpolation`: the homeomorphism from the half-space of the square.
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

/-- The map of a column taking `-1, 0, squareGraph w, 1, 2` to `-1`, the three levels and `2`,
linear between and the identity outside. -/
def columnMap (w s : ℝ) : ℝ :=
  min (s + 1) 0 - 1 + (lowerLevel (lineReparam w) + 1) * clampUnit (s + 1) +
    (middleLevel (lineReparam w) - lowerLevel (lineReparam w)) * clampUnit (s / squareGraph w) +
    (upperLevel (lineReparam w) - middleLevel (lineReparam w)) *
      clampUnit ((s - squareGraph w) / (1 - squareGraph w)) +
    (2 - upperLevel (lineReparam w)) * clampUnit (s - 1) + max (s - 2) 0

theorem continuous_columnMap : Continuous fun p : ℝ × ℝ => columnMap p.1 p.2 := by
  have hl := continuous_lowerLevel.comp (continuous_lineReparam.comp
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)))
  have hm := continuous_middleLevel.comp (continuous_lineReparam.comp
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)))
  have hu := continuous_upperLevel.comp (continuous_lineReparam.comp
    (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)))
  have hg := continuous_squareGraph.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have hc := fun (f : ℝ × ℝ → ℝ) (hf : Continuous f) => continuous_clampUnit.comp hf
  refine ((((((continuous_snd.add continuous_const).min continuous_const).sub
    continuous_const).add ((hl.add continuous_const).mul
      (hc _ (continuous_snd.add continuous_const)))).add ?_).add ?_ |>.add
    ((continuous_const.sub hu).mul (hc _ (continuous_snd.sub continuous_const)))).add
    ((continuous_snd.sub continuous_const).max continuous_const)
  · refine continuous_mul_clampUnit_div (hm.sub hl) hg continuous_snd fun p hp => ?_
    simp [squareGraph_eq_zero_iff.1 hp]
  · refine continuous_mul_clampUnit_div (hu.sub hm) (continuous_const.sub hg)
      (continuous_snd.sub hg) fun p hp => ?_
    simp [squareGraph_eq_one_iff.1 (show squareGraph p.1 = 1 from (sub_eq_zero.1 hp).symm)]

theorem clampUnit_lt {x y : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) (h : x < y) :
    clampUnit x < clampUnit y := by
  rw [clampUnit_of_mem ⟨h₀, h₁.le⟩, clampUnit, max_eq_right (le_min (h₀.trans h.le) zero_le_one)]
  exact lt_min h h₁

theorem strictMono_columnMap (w : ℝ) : StrictMono (columnMap w) := fun s t hst => by
  obtain ⟨l0, lm, mu, u1⟩ := levels_order (lineReparam w)
  obtain ⟨g0, g1⟩ := squareGraph_mem w
  set g := squareGraph w
  set L := lowerLevel (lineReparam w)
  set N := middleLevel (lineReparam w)
  set U := upperLevel (lineReparam w)
  have t1 : min (s + 1) 0 ≤ min (t + 1) 0 := min_le_min (by linarith) le_rfl
  have t2 : (L + 1) * clampUnit (s + 1) ≤ (L + 1) * clampUnit (t + 1) :=
    mul_le_mul_of_nonneg_left (monotone_clampUnit (by linarith)) (by linarith)
  have t3 : (N - L) * clampUnit (s / g) ≤ (N - L) * clampUnit (t / g) :=
    mul_le_mul_of_nonneg_left (monotone_clampUnit (div_le_div_of_nonneg_right hst.le g0))
      (by linarith)
  have t4 : (U - N) * clampUnit ((s - g) / (1 - g)) ≤ (U - N) * clampUnit ((t - g) / (1 - g)) :=
    mul_le_mul_of_nonneg_left (monotone_clampUnit
      (div_le_div_of_nonneg_right (by linarith) (by linarith))) (by linarith)
  have t5 : (2 - U) * clampUnit (s - 1) ≤ (2 - U) * clampUnit (t - 1) :=
    mul_le_mul_of_nonneg_left (monotone_clampUnit (by linarith)) (by linarith)
  have t6 : max (s - 2) 0 ≤ max (t - 2) 0 := max_le_max (by linarith) le_rfl
  unfold columnMap
  rcases lt_or_ge s (-1) with h | h
  · have : min (s + 1) 0 < min (t + 1) 0 := by
      rw [min_eq_left (by linarith)]; exact lt_min (by linarith) (by linarith)
    linarith
  rcases lt_or_ge s 0 with h0 | h0
  · have := mul_lt_mul_of_pos_left
      (clampUnit_lt (x := s + 1) (y := t + 1) (by linarith) (by linarith) (by linarith))
      (show 0 < L + 1 by linarith)
    linarith
  rcases lt_or_ge s g with h1 | h1
  · have hg : 0 < g := h0.trans_lt h1
    have hd : 0 < N - L := by
      rcases (sub_nonneg.2 lm).lt_or_eq with hd | hd
      · exact hd
      · exact absurd (squareGraph_eq_zero_iff.2 (show L = N by linarith)) hg.ne'
    have := mul_lt_mul_of_pos_left (clampUnit_lt (div_nonneg h0 hg.le)
      ((div_lt_one hg).2 h1) (div_lt_div_of_pos_right hst hg)) hd
    linarith
  rcases lt_or_ge s 1 with h2 | h2
  · have hg : 0 < 1 - g := by linarith
    have hd : 0 < U - N := by
      rcases (sub_nonneg.2 mu).lt_or_eq with hd | hd
      · exact hd
      · exact absurd (squareGraph_eq_one_iff.2 (show N = U by linarith))
          (show g ≠ 1 by intro hg1; linarith)
    have := mul_lt_mul_of_pos_left (clampUnit_lt (div_nonneg (by linarith) hg.le)
      ((div_lt_one hg).2 (by linarith)) (div_lt_div_of_pos_right (by linarith : s - g < t - g) hg))
      hd
    linarith
  rcases lt_or_ge s 2 with h3 | h3
  · have := mul_lt_mul_of_pos_left
      (clampUnit_lt (x := s - 1) (y := t - 1) (by linarith) (by linarith) (by linarith))
      (show 0 < 2 - U by linarith)
    linarith
  · have : max (s - 2) 0 < max (t - 2) 0 := by
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    linarith

theorem columnMap_values (w : ℝ) : columnMap w 0 = lowerLevel (lineReparam w) ∧
    columnMap w (squareGraph w) = middleLevel (lineReparam w) ∧
      columnMap w 1 = upperLevel (lineReparam w) := by
  obtain ⟨g0, g1⟩ := squareGraph_mem w
  set g := squareGraph w
  have e : ∀ x ∈ Icc (0 : ℝ) 1, columnMap w x = lowerLevel (lineReparam w) +
      (middleLevel (lineReparam w) - lowerLevel (lineReparam w)) * clampUnit (x / g) +
      (upperLevel (lineReparam w) - middleLevel (lineReparam w)) *
        clampUnit ((x - g) / (1 - g)) := fun x hx => by
    rw [columnMap, min_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.2]),
      clampUnit_of_one_le (x := x + 1) (by linarith [hx.1]),
      clampUnit_of_nonpos (x := x - 1) (by linarith [hx.2])]
    ring
  have hd : (middleLevel (lineReparam w) - lowerLevel (lineReparam w)) * clampUnit (g / g) =
      middleLevel (lineReparam w) - lowerLevel (lineReparam w) := by
    by_cases hg : g = 0
    · rw [squareGraph_eq_zero_iff.1 hg, sub_self, zero_mul]
    · rw [div_self hg, clampUnit_of_one_le le_rfl, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [e 0 ⟨le_rfl, zero_le_one⟩, zero_div, clampUnit_of_nonpos le_rfl,
      clampUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring
  · rw [e g ⟨g0, g1⟩, sub_self, zero_div, clampUnit_of_nonpos le_rfl, hd]
    ring
  · rw [e 1 ⟨zero_le_one, le_rfl⟩]
    have h1 : (middleLevel (lineReparam w) - lowerLevel (lineReparam w)) * clampUnit (1 / g) =
        middleLevel (lineReparam w) - lowerLevel (lineReparam w) := by
      by_cases hg : g = 0
      · rw [squareGraph_eq_zero_iff.1 hg, sub_self, zero_mul]
      · rw [clampUnit_of_one_le (by
          rw [le_div_iff₀ (lt_of_le_of_ne g0 (Ne.symm hg))]; linarith), mul_one]
    rw [h1]
    by_cases hg : g = 1
    · rw [squareGraph_eq_one_iff.1 hg]; ring
    · rw [div_self (sub_ne_zero.2 (Ne.symm hg)), clampUnit_of_one_le le_rfl]; ring

theorem columnMap_eq_self {w s : ℝ} (h : s ≤ -1 ∨ 2 ≤ s ∨ 3 ≤ |w|) : columnMap w s = s := by
  rcases h with h | h | h
  · have hg := squareGraph_mem w
    rw [columnMap, min_eq_left (by linarith), max_eq_right (by linarith),
      clampUnit_of_nonpos (x := s + 1) (by linarith),
      clampUnit_of_nonpos (x := s - 1) (by linarith),
      clampUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.1),
      clampUnit_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hg.1]) (by linarith [hg.2]))]
    ring
  · have hg := squareGraph_mem w
    have h1 : (middleLevel (lineReparam w) - lowerLevel (lineReparam w)) *
        clampUnit (s / squareGraph w) =
        middleLevel (lineReparam w) - lowerLevel (lineReparam w) := by
      by_cases hg0 : squareGraph w = 0
      · rw [squareGraph_eq_zero_iff.1 hg0, sub_self, zero_mul]
      · rw [clampUnit_of_one_le (by
          rw [le_div_iff₀ (lt_of_le_of_ne hg.1 (Ne.symm hg0))]; linarith [hg.2]), mul_one]
    have h2 : (upperLevel (lineReparam w) - middleLevel (lineReparam w)) *
        clampUnit ((s - squareGraph w) / (1 - squareGraph w)) =
        upperLevel (lineReparam w) - middleLevel (lineReparam w) := by
      by_cases hg1 : squareGraph w = 1
      · rw [squareGraph_eq_one_iff.1 hg1, sub_self, zero_mul]
      · rw [clampUnit_of_one_le (by
          rw [le_div_iff₀ (lt_of_le_of_ne (sub_nonneg.2 hg.2)
            (Ne.symm (sub_ne_zero.2 (Ne.symm hg1))))]; linarith), mul_one]
    rw [columnMap, h1, h2, min_eq_right (by linarith), max_eq_left (by linarith),
      clampUnit_of_one_le (x := s + 1) (by linarith),
      clampUnit_of_one_le (x := s - 1) (by linarith)]
    ring
  · have key : min (s + 1) 0 - 1 + clampUnit (s + 1) + clampUnit s + clampUnit (s - 1) +
        max (s - 2) 0 = s := by
      have e : ∀ x : ℝ, clampUnit x = max x 0 - max (x - 1) 0 := fun x => by
        rcases le_total x 0 with h | h
        · rw [clampUnit_of_nonpos h, max_eq_right h, max_eq_right (by linarith)]; ring
        rcases le_total x 1 with h' | h'
        · rw [clampUnit_of_mem ⟨h, h'⟩, max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [clampUnit_of_one_le h', max_eq_left h, max_eq_left (by linarith)]; ring
      rw [e, e, e, add_sub_cancel_right, show s - 1 - 1 = s - 2 by ring]
      linarith [min_add_max (s + 1) 0]
    have hr := lineReparam_of_three_le h
    rcases le_abs.1 h with h | h
    · have hg : squareGraph w = 1 := by
        unfold squareGraph
        rw [clampUnit_of_one_le (by linarith), clampUnit_of_one_le (by linarith),
          clampUnit_of_one_le (by linarith)]; ring
      have hc := cornerGraph_eq_one_iff.2 (show 2 / 3 ≤ w by linarith)
      rw [columnMap, hr, lowerLevel, upperLevel, middleLevel, hc, hg,
        notch_eq_zero (le_abs.2 (Or.inl (by linarith)) : 1 / 20 ≤ |w - 1 / 3|), div_one]
      ring_nf at key ⊢
      linarith
    · have hg : squareGraph w = 0 := by
        unfold squareGraph
        rw [clampUnit_of_nonpos (by linarith), clampUnit_of_nonpos (by linarith),
          clampUnit_of_nonpos (by linarith)]; ring
      have hc := cornerGraph_eq_zero_iff.2 (show w ≤ -(2 / 3) by linarith)
      rw [columnMap, hr, lowerLevel, upperLevel, middleLevel, hc, hg,
        notch_eq_zero (le_abs.2 (Or.inr (by linarith)) : 1 / 20 ≤ |w + 1 / 3|), sub_zero, div_one]
      ring_nf at key ⊢
      linarith

/-- The motion of the columns, tapered in the depth. -/
def columnShear : FibreShear (ℝ × ℝ) where
  toFun x s := (1 - taper 0 x.2) * s + taper 0 x.2 * columnMap x.1 s
  continuous := by
    have h := continuous_columnMap.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ =>
      (p.1.1, p.2))
    have ht : Continuous fun p : (ℝ × ℝ) × ℝ => taper 0 p.1.2 := by unfold taper; fun_prop
    exact ((continuous_const.sub ht).mul continuous_snd).add (ht.mul h)
  strictMono x := strictMono_blend (strictMono_columnMap x.1) (taper_mem 0 x.2)
  exists_bound x := exists_bound_of_eq_self
    (((continuous_const).mul continuous_id).add (continuous_const.mul
      (continuous_columnMap.comp (continuous_const.prodMk continuous_id)))) 2 fun s hs => by
    rw [columnMap_eq_self (by rcases le_abs.1 hs with h | h
                              · exact Or.inr (Or.inl h)
                              · exact Or.inl (by linarith))]
    ring

/-- The motion along the line, tapered off the strip. -/
def lineShear : FibreShear (ℝ × ℝ) where
  toFun x w := (1 - taper x.1 x.2) * w + taper x.1 x.2 * lineReparam w
  continuous := by
    have h := continuous_lineReparam.comp (continuous_snd :
      Continuous (Prod.snd : (ℝ × ℝ) × ℝ → ℝ))
    have ht : Continuous fun p : (ℝ × ℝ) × ℝ => taper p.1.1 p.1.2 := by unfold taper; fun_prop
    exact ((continuous_const.sub ht).mul continuous_snd).add (ht.mul h)
  strictMono x := strictMono_blend strictMono_lineReparam (taper_mem x.1 x.2)
  exists_bound x := exists_bound_of_eq_self
    ((continuous_const.mul continuous_id).add (continuous_const.mul continuous_lineReparam)) 3
    fun w hw => by rw [lineReparam_of_three_le hw]; ring

/-- The homeomorphism of space: the square domain's shear, the columns, then the line. -/
def interpolation : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
  squareShear.trans ((acrossShear columnShear).trans (alongShear lineShear))

theorem interpolation_depth (p : ℝ × ℝ × ℝ) : (interpolation p).2.2 = p.2.2 := rfl

theorem interpolation_eq_self {p : ℝ × ℝ × ℝ}
    (h : 3 ≤ |p.1| ∨ 1 ≤ |p.2.2| ∨ p.2.1 ≤ -1 ∨ 2 ≤ p.2.1) : interpolation p = p := by
  have e₁ : squareShear p = p := by
    rw [squareShear_apply]
    rcases h with h | h | h | h
    · rw [zigzag_of_two_le (by linarith), mul_zero, add_zero]
    all_goals
      rw [taper_of_far (by first | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h) |
        exact Or.inl h), mul_zero, zero_mul, add_zero]
  have e₂ : acrossShear columnShear p = p := by
    rw [acrossShear_apply]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (1 - taper 0 p.2.2) * p.2.1 + taper 0 p.2.2 * columnMap p.1 p.2.1 = p.2.1
    rcases h with h | h | h | h
    · rw [columnMap_eq_self (Or.inr (Or.inr h))]; ring
    · rw [taper_of_far (Or.inr (Or.inr h))]; ring
    · rw [columnMap_eq_self (Or.inl h)]; ring
    · rw [columnMap_eq_self (Or.inr (Or.inl h))]; ring
  have e₃ : alongShear lineShear p = p := by
    rw [alongShear_apply]
    refine Prod.ext ?_ rfl
    show (1 - taper p.2.1 p.2.2) * p.1 + taper p.2.1 p.2.2 * lineReparam p.1 = p.1
    rcases h with h | h | h | h
    · rw [lineReparam_of_three_le h]; ring
    all_goals
      rw [taper_of_far (by first | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h) |
        exact Or.inl h)]; ring
  rw [interpolation, Homeomorph.trans_apply, Homeomorph.trans_apply, e₁, e₂, e₃]

/-- The parts of the line under which the first kind of walls lies. -/
def levelUpperPart : Set ℝ := Iic (-(43 / 120)) ∪ Icc (-(37 / 120)) (2 / 3)

/-- The parts of the line over which the second kind of walls lies. -/
def levelLowerPart : Set ℝ := Icc (-(2 / 3)) (37 / 120) ∪ Ici (43 / 120)

/-- The walls of the quadrant domain, the two ellipses drawn in to short segments. -/
def graphWall : Fin 3 → Set (ℝ × ℝ × ℝ) :=
  ![{q | q.2.2 = 0 ∧ q.2.1 ∈ Icc (middleLevel q.1) (upperLevel q.1) ∧ q.1 ∈ levelUpperPart},
    {q | q.2.2 = 0 ∧ q.2.1 ∈ Icc (lowerLevel q.1) (middleLevel q.1) ∧ q.1 ∈ levelLowerPart},
    {q | q.2.2 = 0 ∧ (q.2.1 ≤ lowerLevel q.1 ∨ upperLevel q.1 ≤ q.2.1)}]

theorem interpolation_mem_graphWall_iff (p : ℝ × ℝ × ℝ) (i : Fin 3) :
    interpolation p ∈ graphWall i ↔ p ∈ halfSquareWall i := by
  rw [← squareShear_mem_graphSquareWall_iff p i,
    show interpolation p = alongShear lineShear (acrossShear columnShear (squareShear p)) from rfl]
  generalize squareShear p = q
  obtain ⟨w, s, τ⟩ := q
  by_cases hτ : τ = 0
  swap
  · fin_cases i <;> exact ⟨fun h => absurd h.1 hτ, fun h => absurd h.1 hτ⟩
  subst hτ
  obtain ⟨v0, vg, v1⟩ := columnMap_values w
  have hm := strictMono_columnMap w
  have hval : alongShear lineShear (acrossShear columnShear (w, s, 0)) =
      ((1 - taper (columnMap w s) 0) * w + taper (columnMap w s) 0 * lineReparam w,
        columnMap w s, 0) := by
    simp [alongShear_apply, acrossShear_apply, lineShear, columnShear,
      taper_of_mem (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)]
  rw [hval]
  set t := columnMap w s with ht
  set ρ := (1 - taper t 0) * w + taper t 0 * lineReparam w with hρ
  have hin : t ∈ Icc (0 : ℝ) 1 → ρ = lineReparam w := fun h => by
    rw [hρ, taper_of_mem h]; ring
  obtain ⟨l0, -, -, u1⟩ := levels_order ρ
  obtain ⟨l0', lm', mu', u1'⟩ := levels_order (lineReparam w)
  obtain ⟨g0, g1⟩ := squareGraph_mem w
  have i₁ := hm.le_iff_le (a := squareGraph w) (b := s)
  have i₂ := hm.le_iff_le (a := s) (b := 1)
  have i₃ := hm.le_iff_le (a := 0) (b := s)
  have i₄ := hm.le_iff_le (a := s) (b := squareGraph w)
  have i₅ := hm.le_iff_le (a := s) (b := 0)
  have i₆ := hm.le_iff_le (a := 1) (b := s)
  rw [vg, ← ht] at i₁ i₄
  rw [v1, ← ht] at i₂ i₆
  rw [v0, ← ht] at i₃ i₅
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := lineReparam_knots
  have hmem : ∀ x y : ℝ, lineReparam x ≤ lineReparam y ↔ x ≤ y :=
    fun x y => strictMono_lineReparam.le_iff_le
  by_cases hin' : t ∈ Icc (0 : ℝ) 1
  · rw [hin hin']
    fin_cases i
    · show (0 : ℝ) = 0 ∧ t ∈ Icc (middleLevel (lineReparam w)) (upperLevel (lineReparam w)) ∧
        lineReparam w ∈ levelUpperPart ↔ (0 : ℝ) = 0 ∧ s ∈ Icc (squareGraph w) 1 ∧ w ∈ squareUpper
      simp only [mem_Icc, i₁, i₂, levelUpperPart, squareUpper, mem_union, mem_Iic, ← k₂, ← k₃,
        ← k₆, hmem]
    · show (0 : ℝ) = 0 ∧ t ∈ Icc (lowerLevel (lineReparam w)) (middleLevel (lineReparam w)) ∧
        lineReparam w ∈ levelLowerPart ↔ (0 : ℝ) = 0 ∧ s ∈ Icc 0 (squareGraph w) ∧ w ∈ squareLower
      simp only [mem_Icc, i₃, i₄, levelLowerPart, squareLower, mem_union, mem_Ici, ← k₁, ← k₄,
        ← k₅, hmem]
    · show (0 : ℝ) = 0 ∧ (t ≤ lowerLevel (lineReparam w) ∨ upperLevel (lineReparam w) ≤ t) ↔
        (0 : ℝ) = 0 ∧ (s ≤ 0 ∨ 1 ≤ s)
      rw [i₅, i₆]
  · rw [mem_Icc, not_and_or, not_le, not_le] at hin'
    fin_cases i
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨-, ⟨h₁, h₂⟩, -⟩ := h
        obtain ⟨-, n1, -, -⟩ := levels_order ρ
        rcases hin' with h | h <;> linarith
      · obtain ⟨-, ⟨h₁, h₂⟩, -⟩ := h
        rcases hin' with h | h
        · linarith [i₁.2 h₁]
        · linarith [i₂.2 h₂]
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨-, ⟨h₁, h₂⟩, -⟩ := h
        obtain ⟨-, -, n2, -⟩ := levels_order ρ
        rcases hin' with h | h <;> linarith
      · obtain ⟨-, ⟨h₁, h₂⟩, -⟩ := h
        rcases hin' with h | h
        · linarith [i₃.2 h₁]
        · linarith [i₄.2 h₂]
    · refine ⟨fun _ => ⟨rfl, ?_⟩, fun _ => ⟨rfl, ?_⟩⟩
      · rcases hin' with h | h
        · exact Or.inl (i₅.1 (by linarith))
        · exact Or.inr (i₆.1 (by linarith))
      · rcases hin' with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)

end Canon.SeifertHandle

end
