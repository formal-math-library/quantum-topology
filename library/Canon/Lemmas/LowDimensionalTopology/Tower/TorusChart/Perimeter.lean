/-
The boundary of the square as a loop of period one.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Radial
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The perimeter of the square

The boundary of the unit square of the maximum norm is run through once in each period one, at
constant speed, from the middle of the right side upwards.

## Main definitions and results

* `LowDimensionalTopology.Tower.perimeter`, `LowDimensionalTopology.Tower.perimeterArg`: the loop and its inverse.
* `LowDimensionalTopology.Tower.loopMap`: the map of the boundary given by a function of the parameter.
-/

open Set Metric

noncomputable section

namespace LowDimensionalTopology.Tower

/-- One coordinate along the perimeter. -/
def perimeterWave (u : ℝ) : ℝ :=
  max (-1) (min 1 (|8 * Int.fract u - 4| - 2))

/-- The perimeter of the square. -/
def perimeter (u : ℝ) : ℝ × ℝ :=
  (perimeterWave u, perimeterWave (u - 1 / 4))

/-- The coordinate is continuous. -/
theorem continuous_perimeterWave : Continuous perimeterWave := by
  have h : ContinuousOn (fun v : ℝ => max (-1) (min 1 (|8 * v - 4| - 2))) (Icc 0 1) := by fun_prop
  exact h.comp_fract'' (by norm_num)

/-- The perimeter is continuous. -/
@[fun_prop]
theorem continuous_perimeter : Continuous perimeter :=
  continuous_perimeterWave.prodMk (continuous_perimeterWave.comp (by fun_prop))

/-- The perimeter has period one. -/
@[simp]
theorem perimeter_add_intCast (u : ℝ) (k : ℤ) : perimeter (u + k) = perimeter u := by
  have h : u + k - 1 / 4 = u - 1 / 4 + k := by ring
  simp only [perimeter, perimeterWave, h, Int.fract_add_intCast]

/-- The perimeter is read in one period. -/
theorem perimeter_fract (u : ℝ) : perimeter (Int.fract u) = perimeter u := by
  conv_rhs => rw [← Int.fract_add_floor u, perimeter_add_intCast]

/-- The coordinate on the ranges of a period where it is affine. -/
theorem perimeterWave_eq {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    perimeterWave u = if u ≤ 1 / 8 ∨ 7 / 8 ≤ u then 1 else
      if u ≤ 3 / 8 then 2 - 8 * u else if u ≤ 5 / 8 then -1 else 8 * u - 6 := by
  rw [perimeterWave, Int.fract_eq_self.2 ⟨h0, h1⟩]
  rcases le_total (8 * u - 4) 0 with h | h
  · rw [abs_of_nonpos h]
    split_ifs with a b c
    · rw [min_eq_left (by rcases a with a | a <;> linarith), max_eq_right (by norm_num)]
    · rw [not_or] at a
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · linarith
  · rw [abs_of_nonneg h]
    split_ifs with a b c
    · rw [min_eq_left (by rcases a with a | a <;> linarith), max_eq_right (by norm_num)]
    · linarith
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · rw [not_or] at a
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring

/-- The five sides and half sides run through in one period. -/
theorem perimeter_cases {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    (u ≤ 1 / 8 ∧ perimeter u = (1, 8 * u)) ∨
      (1 / 8 < u ∧ u ≤ 3 / 8 ∧ perimeter u = (2 - 8 * u, 1)) ∨
      (3 / 8 < u ∧ u ≤ 5 / 8 ∧ perimeter u = (-1, 4 - 8 * u)) ∨
      (5 / 8 < u ∧ u ≤ 7 / 8 ∧ perimeter u = (8 * u - 6, -1)) ∨
      (7 / 8 < u ∧ perimeter u = (1, 8 * u - 8)) := by
  have low : u < 1 / 4 → perimeterWave (u - 1 / 4) = perimeterWave (u + 3 / 4) := fun _ => by
    rw [show u + 3 / 4 = u - 1 / 4 + ((1 : ℤ) : ℝ) by push_cast; ring]
    simp only [perimeterWave, Int.fract_add_intCast]
  simp only [perimeter, Prod.mk.injEq, perimeterWave_eq h0 h1]
  rcases le_or_gt u (1 / 8) with a | a
  · refine .inl ⟨a, if_pos (.inl a), ?_⟩
    rw [low (by linarith), perimeterWave_eq (by linarith) (by linarith)]
    split_ifs with e <;> first | linarith | (rcases e with e | e <;> linarith)
  refine .inr ?_
  rcases le_or_gt u (3 / 8) with b | b
  · refine .inl ⟨a, b, ?_, ?_⟩
    · rw [if_neg (by rintro (e | e) <;> linarith), if_pos b]
    · rcases le_or_gt (1 / 4) u with h | h
      · rw [perimeterWave_eq (by linarith) (by linarith), if_pos (.inl (by linarith))]
      · rw [low h, perimeterWave_eq (by linarith) (by linarith), if_pos (.inr (by linarith))]
  refine .inr ?_
  rcases le_or_gt u (5 / 8) with c | c
  · refine .inl ⟨b, c, ?_, ?_⟩
    · rw [if_neg (by rintro (e | e) <;> linarith), if_neg (by linarith), if_pos c]
    · rw [perimeterWave_eq (by linarith) (by linarith), if_neg (by rintro (e | e) <;> linarith),
        if_pos (by linarith)]
      ring
  refine .inr ?_
  rcases le_or_gt u (7 / 8) with d | d
  · refine .inl ⟨c, d, ?_, ?_⟩
    · split_ifs with e <;> first | rfl | linarith | (rcases e with e | e <;> linarith)
    · rw [perimeterWave_eq (by linarith) (by linarith), if_neg (by rintro (e | e) <;> linarith),
        if_neg (by linarith), if_pos (by linarith)]
  · refine .inr ⟨d, if_pos (.inr d.le), ?_⟩
    rw [perimeterWave_eq (by linarith) (by linarith), if_neg (by rintro (e | e) <;> linarith),
      if_neg (by linarith), if_neg (by linarith)]
    ring

/-- The perimeter lies on the boundary of the square. -/
@[simp]
theorem norm_perimeter (u : ℝ) : ‖perimeter u‖ = 1 := by
  rw [← perimeter_fract]
  obtain h | h | h | h | h := perimeter_cases (Int.fract_nonneg u) (Int.fract_lt_one u)
  all_goals
    simp only [h, Prod.norm_def, Real.norm_eq_abs, abs_one, abs_neg]
  all_goals
    first | refine max_eq_left (abs_le.2 ⟨?_, ?_⟩) | refine max_eq_right (abs_le.2 ⟨?_, ?_⟩)
  all_goals linarith [h.1, Int.fract_nonneg u, Int.fract_lt_one u]

/-- The perimeter meets each point once in a period. -/
theorem perimeter_injOn : InjOn perimeter (Ico 0 1) := by
  rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ h
  obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ := perimeter_cases hu0 hu1 <;>
    obtain ⟨b, e'⟩ | ⟨b, b', e'⟩ | ⟨b, b', e'⟩ | ⟨b, b', e'⟩ | ⟨b, e'⟩ :=
      perimeter_cases hv0 hv1 <;>
      (rw [e, e', Prod.mk.injEq] at h; linarith [h.1, h.2])

/-- The perimeter covers the boundary of the square. -/
theorem exists_perimeter_eq {x : ℝ × ℝ} (hx : ‖x‖ = 1) : ∃ u ∈ Ico (0 : ℝ) 1, perimeter u = x := by
  obtain ⟨a, b⟩ := x
  have ha : |a| ≤ 1 := by simpa [Prod.norm_def] using (le_max_left _ _).trans hx.le
  have hb : |b| ≤ 1 := by simpa [Prod.norm_def] using (le_max_right _ _).trans hx.le
  rw [abs_le] at ha hb
  have one : a = 1 ∨ a = -1 ∨ b = 1 ∨ b = -1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
    rcases max_choice |a| |b| with e | e <;> rw [e] at hx <;>
      rcases (abs_eq zero_le_one).1 hx with e | e <;> simp [e]
  have fin : ∀ u : ℝ, 0 ≤ u → u < 1 →
      (∀ v, v = u → (perimeter v).1 = a ∧ (perimeter v).2 = b) →
      ∃ u ∈ Ico (0 : ℝ) 1, perimeter u = (a, b) :=
    fun u h0 h1 h => ⟨u, ⟨h0, h1⟩, Prod.ext (h _ rfl).1 (h _ rfl).2⟩
  rcases one with rfl | rfl | rfl | rfl
  on_goal 1 => rcases le_or_gt 0 b with h | h
  on_goal 1 => refine fin (b / 8) (by linarith) (by linarith) ?_
  on_goal 2 => refine fin (1 + b / 8) (by linarith) (by linarith) ?_
  on_goal 3 => refine fin (4 / 8 - b / 8) (by linarith) (by linarith) ?_
  on_goal 4 => refine fin (2 / 8 - a / 8) (by linarith) (by linarith) ?_
  on_goal 5 => refine fin (6 / 8 + a / 8) (by linarith) (by linarith) ?_
  all_goals
    intro v hv
    obtain ⟨c, e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, e⟩ :=
      perimeter_cases (u := v) (by linarith) (by linarith) <;>
      (rw [e]; constructor <;> linarith)

/-- The parameter of a point of the boundary of the square. -/
def perimeterArg : ℝ × ℝ → ℝ :=
  Function.invFunOn perimeter (Ico 0 1)

/-- The parameter is in the period and gives the point. -/
theorem perimeterArg_spec {x : ℝ × ℝ} (hx : ‖x‖ = 1) :
    perimeterArg x ∈ Ico (0 : ℝ) 1 ∧ perimeter (perimeterArg x) = x :=
  have h : ∃ u ∈ Ico (0 : ℝ) 1, perimeter u = x := exists_perimeter_eq hx
  ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

/-- The parameter of the point of a parameter is its fractional part. -/
@[simp]
theorem perimeterArg_perimeter (u : ℝ) : perimeterArg (perimeter u) = Int.fract u := by
  obtain ⟨hm, he⟩ := perimeterArg_spec (norm_perimeter u)
  exact perimeter_injOn hm ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
    (he.trans (perimeter_fract u).symm)

/-- The perimeter has at most `24` pieces on one period. -/
theorem hasPiecesOn_perimeter : HasPiecesOn (4 * 6) perimeter (Icc 0 1) := by
  let L : ℝ → ℝ → ℝ →ᵃ[ℝ] ℝ := fun m k =>
    m • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ k
  have hL : ∀ m k u, L m k u = m * u + k := fun m k u => by simp [L]
  refine HasPiecesOn.prodMk ⟨![L 0 1, L (-8) 2, L 0 (-1), L 8 (-6)], fun u hu => ?_⟩
    ⟨![L 8 0, L 0 1, L (-8) 4, L 0 (-1), L 8 (-8), L 0 0], fun u hu => ?_⟩
  · rcases hu.2.eq_or_lt with rfl | hlt
    · exact ⟨0, by norm_num [hL, perimeterWave]⟩
    rw [perimeterWave_eq hu.1 hlt]
    split_ifs
    exacts [⟨0, by simp [hL]⟩, ⟨1, by simp [hL]; ring⟩, ⟨2, by simp [hL]⟩, ⟨3, by simp [hL]; ring⟩]
  · rcases hu.2.eq_or_lt with rfl | hlt
    · refine ⟨5, ?_⟩
      rw [show (![L 8 0, L 0 1, L (-8) 4, L 0 (-1), L 8 (-8), L 0 0] : Fin 6 → _) 5 = L 0 0
        from rfl]
      norm_num [hL, perimeterWave, show Int.fract (3 / 4 : ℝ) = 3 / 4 by norm_num]
    show ∃ i, perimeterWave (u - 1 / 4) = _
    obtain ⟨c, e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, c', e⟩ | ⟨c, e⟩ := perimeter_cases hu.1 hlt <;>
      rw [show perimeterWave (u - 1 / 4) = _ from congrArg Prod.snd e]
    exacts [⟨0, by simp [hL]⟩, ⟨1, by simp [hL]⟩, ⟨2, by simp [hL]; ring⟩, ⟨3, by simp [hL]⟩,
      ⟨4, by simp [hL]; ring⟩]

/-- The parameter has at most `24` pieces on the boundary of the square. -/
theorem hasPiecesOn_perimeterArg : HasPiecesOn (4 * 6) perimeterArg (sphere 0 1) :=
  ((hasPiecesOn_perimeter.mono_set Ico_subset_Icc_self).of_leftInverse fun u hu => by
    rw [perimeterArg_perimeter, Int.fract_eq_self.2 hu]).mono_set fun x hx =>
      exists_perimeter_eq (by simpa using hx)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : ℝ → W}

/-- The map of the boundary of the square given by a function of the parameter. -/
def loopMap (θ : ℝ → W) (x : ℝ × ℝ) : W := θ (perimeterArg x)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- A function with equal values at the ends of a period gives the loop back. -/
theorem loopMap_perimeter (h : θ 0 = θ 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    loopMap θ (perimeter u) = θ u := by
  rw [loopMap, perimeterArg_perimeter]
  rcases hu.2.eq_or_lt with rfl | hlt
  · simpa using h
  · rw [Int.fract_eq_self.2 ⟨hu.1, hlt⟩]

omit [NormedSpace ℝ W] in
/-- A function with equal values at the ends of a period gives a continuous map. -/
theorem continuousOn_loopMap (hθ : ContinuousOn θ (Icc 0 1)) (h : θ 0 = θ 1) :
    ContinuousOn (loopMap θ) (sphere 0 1) := by
  refine ContinuousOn.mono (continuousOn_image_of_comp isCompact_Icc
    continuous_perimeter.continuousOn (hθ.congr fun u hu => loopMap_perimeter h hu)) fun x hx => ?_
  obtain ⟨u, hu, e⟩ := exists_perimeter_eq (x := x) (by simpa using hx)
  exact ⟨u, Ico_subset_Icc_self hu, e⟩

/-- The pieces of the map multiply. -/
theorem HasPiecesOn.loopMap {K : ℕ} (h : HasPiecesOn K θ (Icc 0 1)) :
    HasPiecesOn (K * 24) (Tower.loopMap θ) (sphere 0 1) :=
  h.comp hasPiecesOn_perimeterArg fun x hx =>
    Ico_subset_Icc_self (perimeterArg_spec (by simpa using hx)).1

end LowDimensionalTopology.Tower
