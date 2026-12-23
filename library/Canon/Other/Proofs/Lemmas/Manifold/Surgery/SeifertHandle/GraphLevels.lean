import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.SquareShear

/-!
# The levels of the two handles

The three graphs over which the walls of the quadrant domain lie once the two ellipses are drawn in
to short segments, and the map of the line matching them with those of the square domain.

## Main definitions

* `Canon.SeifertHandle.lineReparam`: the map of the line;
* `Canon.SeifertHandle.lowerLevel`, `Canon.SeifertHandle.middleLevel`,
  `Canon.SeifertHandle.upperLevel`: the graphs.
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

/-- The map of the half-line: linear between `0 ↦ 0`, `1/4 ↦ 37/120`, `3/4 ↦ 43/120`,
`5/4 ↦ 2/3` and `3 ↦ 3`, the identity beyond. -/
def reparamHalf (a : ℝ) : ℝ :=
  if a ≤ 1 / 4 then 37 / 30 * a
  else if a ≤ 3 / 4 then 37 / 120 + (a - 1 / 4) / 10
  else if a ≤ 5 / 4 then 43 / 120 + (a - 3 / 4) * (37 / 60)
  else if a ≤ 3 then 2 / 3 + (a - 5 / 4) * (4 / 3) else a

theorem continuous_reparamHalf : Continuous reparamHalf := by
  refine continuous_if_le continuous_id continuous_const (by fun_prop) ?_
    fun a ha => ?_
  · refine ContinuousOn.mono (s := univ) ?_ (subset_univ _)
    refine Continuous.continuousOn ?_
    refine continuous_if_le continuous_id continuous_const (by fun_prop) ?_ fun a ha => ?_
    · refine Continuous.continuousOn ?_
      refine continuous_if_le continuous_id continuous_const (by fun_prop) ?_ fun a ha => ?_
      · refine Continuous.continuousOn ?_
        refine continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop)
          fun a ha => ?_
        subst ha; norm_num
      · subst ha; norm_num
    · subst ha; norm_num
  · subst ha; norm_num

theorem strictMono_reparamHalf : StrictMono reparamHalf := fun a b h => by
  unfold reparamHalf; split_ifs <;> linarith

theorem reparamHalf_of_three_le {a : ℝ} (h : 3 ≤ a) : reparamHalf a = a := by
  unfold reparamHalf; split_ifs <;> linarith

/-- The odd map of the line matching the corners of the graphs. -/
def lineReparam (w : ℝ) : ℝ := if 0 ≤ w then reparamHalf w else -reparamHalf (-w)

theorem continuous_lineReparam : Continuous lineReparam :=
  continuous_if_le continuous_const continuous_id continuous_reparamHalf.continuousOn
    ((continuous_reparamHalf.comp continuous_neg).neg.continuousOn)
    fun w hw => by subst hw; norm_num [reparamHalf]

theorem strictMono_lineReparam : StrictMono lineReparam := fun a b h => by
  unfold lineReparam
  split_ifs with ha hb
  · exact strictMono_reparamHalf h
  · linarith
  · have h0 : reparamHalf 0 = 0 := by norm_num [reparamHalf]
    have := strictMono_reparamHalf (show 0 < -a by linarith)
    have := strictMono_reparamHalf.monotone ‹0 ≤ b›
    linarith
  · have := strictMono_reparamHalf (show -b < -a by linarith)
    linarith

theorem lineReparam_of_three_le {w : ℝ} (h : 3 ≤ |w|) : lineReparam w = w := by
  rcases le_or_gt 0 w with hw | hw
  · rw [lineReparam, if_pos hw, reparamHalf_of_three_le (by rwa [abs_of_nonneg hw] at h)]
  · rw [lineReparam, if_neg hw.not_ge, reparamHalf_of_three_le (by rwa [abs_of_neg hw] at h),
      neg_neg]

theorem lineReparam_knots : lineReparam (-(5 / 4)) = -(2 / 3) ∧
    lineReparam (-(3 / 4)) = -(43 / 120) ∧ lineReparam (-(1 / 4)) = -(37 / 120) ∧
      lineReparam (1 / 4) = 37 / 120 ∧ lineReparam (3 / 4) = 43 / 120 ∧
        lineReparam (5 / 4) = 2 / 3 := by
  norm_num [lineReparam, reparamHalf]

/-- The middle of the strip between the corners, cut off to it. -/
def cornerGraph (ρ : ℝ) : ℝ := clampUnit (1 / 2 + 3 * ρ / 4)

/-- The notch over a band of half-width `1 / 20`: one half over the middle half of the band. -/
def notch (x : ℝ) : ℝ := max 0 (min (1 - |20 * x|) (1 / 2))

theorem notch_mem (x : ℝ) : notch x ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem notch_eq_zero {x : ℝ} (h : 1 / 20 ≤ |x|) : notch x = 0 := by
  rw [notch, max_eq_left]
  exact (min_le_left _ _).trans (by rw [abs_mul]; norm_num; linarith)

theorem notch_eq_half_iff {x : ℝ} : notch x = 1 / 2 ↔ x ∈ Icc (-(1 / 40) : ℝ) (1 / 40) := by
  rw [mem_Icc, ← abs_le]
  constructor
  · intro h
    by_contra hc
    have h2 : notch x ≤ max 0 (1 - |20 * x|) := max_le_max le_rfl (min_le_left _ _)
    rw [h, abs_mul, show |(20 : ℝ)| = 20 by norm_num] at h2
    rcases max_cases (0 : ℝ) (1 - 20 * |x|) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      linarith [not_le.1 hc]
  · intro h
    have h1 : 1 / 2 ≤ 1 - |20 * x| := by rw [abs_mul]; norm_num; linarith
    rw [notch, min_eq_right h1, max_eq_right (by norm_num)]

/-- The lower graph. -/
def lowerLevel (ρ : ℝ) : ℝ := cornerGraph ρ * notch (ρ - 1 / 3)

/-- The upper graph. -/
def upperLevel (ρ : ℝ) : ℝ := 1 - (1 - cornerGraph ρ) * notch (ρ + 1 / 3)

/-- The middle graph. -/
def middleLevel (ρ : ℝ) : ℝ :=
  cornerGraph ρ - cornerGraph ρ * notch (ρ - 1 / 3) +
    (1 - cornerGraph ρ) * notch (ρ + 1 / 3)

theorem continuous_lowerLevel : Continuous lowerLevel := by
  unfold lowerLevel cornerGraph clampUnit notch; fun_prop

theorem continuous_upperLevel : Continuous upperLevel := by
  unfold upperLevel cornerGraph clampUnit notch; fun_prop

theorem continuous_middleLevel : Continuous middleLevel := by
  unfold middleLevel cornerGraph clampUnit notch; fun_prop

theorem levels_order (ρ : ℝ) : 0 ≤ lowerLevel ρ ∧ lowerLevel ρ ≤ middleLevel ρ ∧
    middleLevel ρ ≤ upperLevel ρ ∧ upperLevel ρ ≤ 1 := by
  have h0 : 0 ≤ cornerGraph ρ := clampUnit_nonneg _
  have h1 : 0 ≤ 1 - cornerGraph ρ := sub_nonneg.2 (clampUnit_le_one _)
  obtain ⟨a0, a1⟩ := notch_mem (ρ - 1 / 3)
  obtain ⟨b0, b1⟩ := notch_mem (ρ + 1 / 3)
  unfold lowerLevel middleLevel upperLevel
  refine ⟨mul_nonneg h0 a0, ?_, ?_, ?_⟩ <;> nlinarith

theorem cornerGraph_eq_zero_iff {ρ : ℝ} : cornerGraph ρ = 0 ↔ ρ ≤ -(2 / 3) := by
  refine ⟨fun h => ?_, fun h => clampUnit_of_nonpos (by linarith)⟩
  by_contra hc
  have : 0 < cornerGraph ρ := by
    rw [cornerGraph, clampUnit]
    exact lt_max_of_lt_right (lt_min (by linarith [not_le.1 hc]) one_pos)
  linarith

theorem cornerGraph_eq_one_iff {ρ : ℝ} : cornerGraph ρ = 1 ↔ 2 / 3 ≤ ρ := by
  refine ⟨fun h => ?_, fun h => clampUnit_of_one_le (by linarith)⟩
  by_contra hc
  have : cornerGraph ρ < 1 := by
    rw [cornerGraph, clampUnit]
    exact max_lt zero_lt_one (min_lt_of_left_lt (by linarith [not_le.1 hc]))
  linarith

theorem lowerLevel_eq_middleLevel_iff {ρ : ℝ} : lowerLevel ρ = middleLevel ρ ↔
    ρ ≤ -(2 / 3) ∨ ρ ∈ Icc (37 / 120 : ℝ) (43 / 120) := by
  obtain ⟨a0, a1⟩ := notch_mem (ρ - 1 / 3)
  obtain ⟨b0, -⟩ := notch_mem (ρ + 1 / 3)
  have g0 : 0 ≤ cornerGraph ρ := clampUnit_nonneg _
  have g1 : cornerGraph ρ ≤ 1 := clampUnit_le_one _
  have key : middleLevel ρ - lowerLevel ρ = cornerGraph ρ * (1 - 2 * notch (ρ - 1 / 3)) +
      (1 - cornerGraph ρ) * notch (ρ + 1 / 3) := by unfold middleLevel lowerLevel; ring
  constructor
  · intro h
    have hz : cornerGraph ρ * (1 - 2 * notch (ρ - 1 / 3)) = 0 := by
      nlinarith [mul_nonneg g0 (by linarith : 0 ≤ 1 - 2 * notch (ρ - 1 / 3)),
        mul_nonneg (by linarith : 0 ≤ 1 - cornerGraph ρ) b0]
    rcases mul_eq_zero.1 hz with hg | hg
    · exact Or.inl (cornerGraph_eq_zero_iff.1 hg)
    · obtain ⟨h1, h2⟩ := notch_eq_half_iff.1 (show notch (ρ - 1 / 3) = 1 / 2 by linarith)
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (h | ⟨h, h'⟩)
    · rw [cornerGraph_eq_zero_iff.2 h, notch_eq_zero (le_abs.2 (Or.inr (by linarith)) :
        1 / 20 ≤ |ρ + 1 / 3|)] at key
      linarith
    · rw [notch_eq_half_iff.2 ⟨by linarith, by linarith⟩,
        notch_eq_zero (le_abs.2 (Or.inl (by linarith)) : 1 / 20 ≤ |ρ + 1 / 3|)] at key
      linarith

theorem middleLevel_eq_upperLevel_iff {ρ : ℝ} : middleLevel ρ = upperLevel ρ ↔
    2 / 3 ≤ ρ ∨ ρ ∈ Icc (-(43 / 120) : ℝ) (-(37 / 120)) := by
  obtain ⟨b0, b1⟩ := notch_mem (ρ + 1 / 3)
  obtain ⟨a0, -⟩ := notch_mem (ρ - 1 / 3)
  have g0 : 0 ≤ cornerGraph ρ := clampUnit_nonneg _
  have g1 : cornerGraph ρ ≤ 1 := clampUnit_le_one _
  have key : upperLevel ρ - middleLevel ρ =
      (1 - cornerGraph ρ) * (1 - 2 * notch (ρ + 1 / 3)) +
        cornerGraph ρ * notch (ρ - 1 / 3) := by unfold middleLevel upperLevel; ring
  constructor
  · intro h
    have hz : (1 - cornerGraph ρ) * (1 - 2 * notch (ρ + 1 / 3)) = 0 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - cornerGraph ρ)
        (by linarith : 0 ≤ 1 - 2 * notch (ρ + 1 / 3)), mul_nonneg g0 a0]
    rcases mul_eq_zero.1 hz with hg | hg
    · exact Or.inl (cornerGraph_eq_one_iff.1 (by linarith))
    · obtain ⟨h1, h2⟩ := notch_eq_half_iff.1 (show notch (ρ + 1 / 3) = 1 / 2 by linarith)
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (h | ⟨h, h'⟩)
    · rw [cornerGraph_eq_one_iff.2 h, notch_eq_zero (le_abs.2 (Or.inl (by linarith)) :
        1 / 20 ≤ |ρ - 1 / 3|)] at key
      linarith
    · rw [notch_eq_half_iff.2 ⟨by linarith, by linarith⟩,
        notch_eq_zero (le_abs.2 (Or.inr (by linarith)) : 1 / 20 ≤ |ρ - 1 / 3|)] at key
      linarith

theorem squareGraph_eq_zero_iff {w : ℝ} :
    squareGraph w = 0 ↔ lowerLevel (lineReparam w) = middleLevel (lineReparam w) := by
  obtain ⟨k₁, -, -, k₄, k₅, -⟩ := lineReparam_knots
  rw [lowerLevel_eq_middleLevel_iff, mem_Icc, ← k₁, ← k₄, ← k₅,
    strictMono_lineReparam.le_iff_le, strictMono_lineReparam.le_iff_le,
    strictMono_lineReparam.le_iff_le]
  rcases squareGraph_cases w with ⟨h, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ |
    ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨h, e⟩ <;> rw [e]
  · simp [h]
  · exact ⟨fun he => Or.inl (by linarith), fun hd => by rcases hd with hd | hd <;> linarith⟩
  · exact ⟨fun he => by linarith, fun hd => by rcases hd with hd | hd <;> linarith⟩
  · exact ⟨fun he => Or.inr ⟨by linarith, by linarith⟩,
      fun hd => by rcases hd with hd | hd <;> linarith⟩
  · exact ⟨fun _ => Or.inr ⟨h, h'⟩, fun _ => rfl⟩
  · exact ⟨fun he => Or.inr ⟨by linarith, by linarith⟩,
      fun hd => by rcases hd with hd | hd <;> linarith⟩
  · exact ⟨fun he => by linarith, fun hd => by rcases hd with hd | hd <;> linarith⟩

theorem squareGraph_eq_one_iff {w : ℝ} :
    squareGraph w = 1 ↔ middleLevel (lineReparam w) = upperLevel (lineReparam w) := by
  obtain ⟨-, k₂, k₃, -, -, k₆⟩ := lineReparam_knots
  rw [middleLevel_eq_upperLevel_iff, mem_Icc, ← k₂, ← k₃, ← k₆,
    strictMono_lineReparam.le_iff_le, strictMono_lineReparam.le_iff_le,
    strictMono_lineReparam.le_iff_le]
  rcases squareGraph_cases w with ⟨h, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ |
    ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨h, e⟩ <;> rw [e]
  · exact ⟨fun he => by linarith, fun hd => by rcases hd with hd | hd <;> linarith⟩
  · exact ⟨fun he => Or.inr ⟨by linarith, by linarith⟩,
      fun hd => by rcases hd with hd | hd <;> linarith⟩
  · exact ⟨fun _ => Or.inr ⟨h, h'⟩, fun _ => rfl⟩
  · exact ⟨fun he => Or.inr ⟨by linarith, by linarith⟩,
      fun hd => by rcases hd with hd | hd <;> linarith⟩
  · exact ⟨fun he => by linarith, fun hd => by rcases hd with hd | hd <;> linarith⟩
  · exact ⟨fun he => Or.inl (by linarith), fun hd => by rcases hd with hd | hd <;> linarith⟩
  · simp [h]

end Canon.SeifertHandle

end
