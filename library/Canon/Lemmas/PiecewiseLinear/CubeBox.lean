/-
A piecewise linear chart of the boundary of the 4-cube minus a small hole in a box of 3-space.
-/
import Canon.Lemmas.PiecewiseLinear.CubeSphere
import Canon.Lemmas.PiecewiseLinear.PolygonMove

/-!
# The boundary of the cube minus a hole as a box

Write a point of `ℝ⁴` as a triple `x` and a height.  The top facet of `∂[-1, 1]⁴` is the unit box
of `Fin 3 → ℝ`; the side facets are laid around it as a shell, and the bottom facet, without the
open box of half side `δ` around its centre, as a further shell, so that all of it becomes the box
of half side `4 - δ`.  The shells are made by adding to each coordinate a multiple of itself,
clamped at the depth of the point, so that the map and its inverse are built from finitely many
affine maps by sums, maxima and minima.  Beyond the box the inverse goes on radially into the
hole and covers everything but its centre.

## Main results

* `Knot.BoxChart.ofBox_toBox`, `Knot.BoxChart.toBox_ofBox`: the two maps are inverse.
* `Knot.BoxChart.continuous_extend`, `Knot.BoxChart.injective_extend`,
  `Knot.BoxChart.range_extend`, `Knot.BoxChart.tendsto_extend`: the inverse extended to `ℝ³`.
-/

open Set Metric Filter Topology
open PiecewiseLinear (IsAffineSelectionOn)

namespace Knot.BoxChart

/-! ### One coordinate -/

/-- The number `a` clamped between `-s` and `s`. -/
def clampTo (s a : ℝ) : ℝ := max (-s) (min s a)

/-- Clamping a number above the bound. -/
theorem clampTo_of_le {s a : ℝ} (hs : 0 ≤ s) (h : s ≤ a) : clampTo s a = s := by
  rw [clampTo, min_eq_left h, max_eq_right (by linarith)]

/-- Clamping a number below the opposite of the bound. -/
theorem clampTo_of_le_neg {s a : ℝ} (hs : 0 ≤ s) (h : a ≤ -s) : clampTo s a = -s := by
  rw [clampTo, min_eq_right (by linarith), max_eq_left h]

/-- Clamping a number within the bounds. -/
theorem clampTo_of_abs_le {s a : ℝ} (h : |a| ≤ s) : clampTo s a = a := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clampTo, min_eq_right h2, max_eq_right h1]

/-- Clamping is odd. -/
theorem clampTo_neg {s : ℝ} (hs : 0 ≤ s) (a : ℝ) : clampTo s (-a) = -clampTo s a := by
  rcases le_total |a| s with h | h
  · rw [clampTo_of_abs_le h, clampTo_of_abs_le (by rwa [abs_neg])]
  · rcases abs_choice a with e | e <;> rw [e] at h
    · rw [clampTo_of_le hs h, clampTo_of_le_neg hs (by linarith : -a ≤ -s)]
    · rw [clampTo_of_le_neg hs (by linarith : a ≤ -s), clampTo_of_le hs h, neg_neg]

/-- Clamping is monotone. -/
theorem monotone_clampTo (s : ℝ) : Monotone (clampTo s) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

/-- The number `v` moved outwards by at most `s`. -/
def stretch (κ s v : ℝ) : ℝ := v + clampTo s (κ * v)

/-- The inverse of `Knot.BoxChart.stretch`. -/
noncomputable def shrink (κ s u : ℝ) : ℝ := u - clampTo s (κ / (1 + κ) * u)

/-- Stretching is odd. -/
theorem stretch_neg {κ s : ℝ} (hs : 0 ≤ s) (v : ℝ) : stretch κ s (-v) = -stretch κ s v := by
  rw [stretch, stretch, mul_neg, clampTo_neg hs]
  ring

/-- Shrinking is odd. -/
theorem shrink_neg {κ s : ℝ} (hs : 0 ≤ s) (u : ℝ) : shrink κ s (-u) = -shrink κ s u := by
  rw [shrink, shrink, mul_neg, clampTo_neg hs]
  ring

/-- Stretching is monotone. -/
theorem monotone_stretch {κ : ℝ} (hκ : 0 ≤ κ) (s : ℝ) : Monotone (stretch κ s) := fun _ _ h =>
  add_le_add h (monotone_clampTo s (mul_le_mul_of_nonneg_left h hκ))

/-- Shrinking is monotone. -/
theorem monotone_shrink {κ : ℝ} (hκ : 0 ≤ κ) (s : ℝ) : Monotone (shrink κ s) := fun a b h => by
  have h1 := (abs_le.1 (PiecewiseLinear.abs_clamp_sub_le (κ / (1 + κ) * b) s
    (κ / (1 + κ) * a) s)).2
  rw [sub_self, abs_zero, max_eq_left (a := |κ / (1 + κ) * b - κ / (1 + κ) * a|) (abs_nonneg _),
    ← mul_sub,
    abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h))] at h1
  have h2 : κ / (1 + κ) * (b - a) ≤ 1 * (b - a) :=
    mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith)) (sub_nonneg.2 h)
  simp only [shrink, clampTo] at h1 ⊢
  linarith

/-- A number far enough out is stretched by `s`. -/
theorem stretch_of_le {κ s v : ℝ} (hs : 0 ≤ s) (h : s ≤ κ * v) : stretch κ s v = v + s := by
  rw [stretch, clampTo_of_le hs h]

/-- A number far enough out is shrunk by `s`. -/
theorem shrink_of_le {κ s u : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (h : (1 + κ) * s ≤ κ * u) :
    shrink κ s u = u - s := by
  rw [shrink, clampTo_of_le hs]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- Without depth nothing is stretched. -/
theorem stretch_zero (κ v : ℝ) : stretch κ 0 v = v := by
  simp [stretch, clampTo]

/-- Without depth nothing is shrunk. -/
theorem shrink_zero (κ u : ℝ) : shrink κ 0 u = u := by
  simp [shrink, clampTo]

/-- Shrinking undoes stretching. -/
theorem shrink_stretch {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (v : ℝ) :
    shrink κ s (stretch κ s v) = v := by
  have key : ∀ w, s ≤ κ * w → shrink κ s (stretch κ s w) = w := fun w h => by
    rw [stretch_of_le hs h, shrink_of_le hκ hs (by linarith), add_sub_cancel_right]
  rcases le_total |κ * v| s with h | h
  · have e : stretch κ s v = (1 + κ) * v := by
      rw [stretch, clampTo_of_abs_le h]
      ring
    have hκ' : (1 + κ) ≠ 0 := by linarith
    have e' : κ / (1 + κ) * ((1 + κ) * v) = κ * v := by
      rw [← mul_assoc, div_mul_cancel₀ _ hκ']
    rw [e, shrink, e', clampTo_of_abs_le h]
    ring
  · rcases abs_choice (κ * v) with e | e <;> rw [e] at h
    · exact key v h
    · have := key (-v) (by linarith)
      rwa [stretch_neg hs, shrink_neg hs, neg_inj] at this

/-- Stretching undoes shrinking. -/
theorem stretch_shrink {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (u : ℝ) :
    stretch κ s (shrink κ s u) = u := by
  have key : ∀ w, (1 + κ) * s ≤ κ * w → stretch κ s (shrink κ s w) = w := fun w h => by
    rw [shrink_of_le hκ hs h, stretch_of_le hs (by linarith), sub_add_cancel]
  rcases le_total |κ * u| ((1 + κ) * s) with h | h
  · have h1 : |κ / (1 + κ) * u| ≤ s := by
      rw [div_mul_eq_mul_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + κ),
        div_le_iff₀ (by linarith)]
      linarith
    have e : shrink κ s u = u / (1 + κ) := by
      rw [shrink, clampTo_of_abs_le h1]
      field_simp
      ring
    have e' : κ * (u / (1 + κ)) = κ / (1 + κ) * u := by ring
    rw [e, stretch, e', clampTo_of_abs_le h1]
    field_simp
  · rcases abs_choice (κ * u) with e | e <;> rw [e] at h
    · exact key u h
    · have := key (-u) (by linarith)
      rwa [shrink_neg hs, stretch_neg hs, neg_inj] at this

/-- An odd monotone function applied to each coordinate acts on the maximum norm as on a
coordinate. -/
theorem norm_map_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (hodd : ∀ a, f (-a) = -f a)
    (X : Fin 3 → ℝ) : ‖fun i => f (X i)‖ = f ‖X‖ := by
  have h0 : f 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  have hpos : 0 ≤ f ‖X‖ := h0 ▸ hf (norm_nonneg X)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hpos).2 fun i => ?_) ?_
  · have hi : |X i| ≤ ‖X‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm X i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by rw [← hodd]; exact hf (abs_le.1 hi).1, hf (abs_le.1 hi).2⟩
  · obtain ⟨i, hi⟩ : ∃ i, ∀ j, |X j| ≤ |X i| := Finite.exists_max fun j => |X j|
    have hX : ‖X‖ = |X i| := le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => hi j)
      (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm X i)
    have hle := norm_le_pi_norm (fun i => f (X i)) i
    rw [Real.norm_eq_abs] at hle
    rw [hX]
    rcases abs_choice (X i) with e | e <;> rw [e]
    · exact (le_abs_self _).trans hle
    · rw [hodd]
      exact (neg_le_abs _).trans hle

/-! ### The two maps -/

/-- The first three coordinates. -/
def first3 (y : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => y i.castSucc

/-- How far the shells push a point of the boundary of the cube outwards. -/
noncomputable def depth (y : Fin 4 → ℝ) : ℝ :=
  (1 - y 3) + 2 * min (1 - ‖first3 y‖) (1 - y 3)

/-- The depth read in the box. -/
noncomputable def level (X : Fin 3 → ℝ) : ℝ := max 0 (‖X‖ - 1) + max 0 (‖X‖ - 3)

/-- The chart from the boundary of the cube to the box. -/
noncomputable def toBox (δ : ℝ) (y : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun i => stretch (4 / δ) (depth y) (first3 y i)

/-- The inverse chart from the box to the boundary of the cube. -/
noncomputable def ofBox (δ : ℝ) (X : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.snoc (fun i => shrink (4 / δ) (level X) (X i)) (1 - min 2 (max 0 (‖X‖ - 1)))

/-- The boundary of the cube without the open hole of half side `δ` about the centre of the bottom
facet. -/
def punctured (δ : ℝ) : Set (Fin 4 → ℝ) := {y | ‖y‖ = 1 ∧ (δ ≤ ‖first3 y‖ ∨ y 3 = 1)}

/-- The first three coordinates of a point put together from a triple and a height. -/
theorem first3_snoc (x : Fin 3 → ℝ) (h : ℝ) : first3 (Fin.snoc x h) = x := by
  funext i
  exact Fin.snoc_castSucc _ _ i

/-- The height of a point put together from a triple and a height. -/
theorem snoc_three (x : Fin 3 → ℝ) (h : ℝ) : (Fin.snoc x h : Fin 4 → ℝ) 3 = h :=
  Fin.snoc_last (α := fun _ : Fin 4 => ℝ) h x

/-- A point is determined by its first three coordinates and its height. -/
theorem eq_of_first3_eq {y y' : Fin 4 → ℝ} (h : first3 y = first3 y') (h3 : y 3 = y' 3) :
    y = y' :=
  funext fun i => Fin.lastCases (motive := fun i => y i = y' i) h3 (fun j => congrFun h j) i

/-- The maximum norm is that of the first three coordinates or the absolute height. -/
theorem norm_eq_max (y : Fin 4 → ℝ) : ‖y‖ = max ‖first3 y‖ |y 3| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => norm_le_pi_norm y _) ?_)
  · refine Fin.lastCases (motive := fun i => ‖y i‖ ≤ _) ?_ (fun j => ?_) i
    · exact le_max_right _ _
    · exact (norm_le_pi_norm (first3 y) j).trans (le_max_left _ _)
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y 3

variable {δ : ℝ}

/-- The level is never negative. -/
theorem level_nonneg (X : Fin 3 → ℝ) : 0 ≤ level X := by
  unfold level
  positivity

/-- The norm of the triple of a point of the box chart. -/
theorem norm_first3_ofBox (hδ : 0 < δ) (X : Fin 3 → ℝ) :
    ‖first3 (ofBox δ X)‖ = shrink (4 / δ) (level X) ‖X‖ := by
  rw [ofBox, first3_snoc]
  exact norm_map_of_monotone (monotone_shrink (by positivity) _)
    (fun a => shrink_neg (level_nonneg X) a) X

/-- The inverse chart on the outer shell: it goes to the bottom facet. -/
theorem ofBox_outer (hδ : 0 < δ) {X : Fin 3 → ℝ} (h3 : 3 ≤ ‖X‖) (hX : ‖X‖ ≤ 4 - δ) :
    ‖first3 (ofBox δ X)‖ = 4 - ‖X‖ ∧ ofBox δ X 3 = -1 := by
  have hl : level X = 2 * ‖X‖ - 4 := by
    rw [level, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  constructor
  · rw [norm_first3_ofBox hδ, hl, shrink_of_le (by positivity) (by linarith)]
    · ring
    · have h1 : 4 ≤ 4 / δ * (4 - ‖X‖) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        nlinarith
      nlinarith
  · rw [ofBox, snoc_three, max_eq_right (by linarith), min_eq_left (by linarith)]
    ring

/-- The inverse chart lands in the punctured boundary and turns the level into the depth. -/
theorem ofBox_spec (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : Fin 3 → ℝ} (hX : ‖X‖ ≤ 4 - δ) :
    ofBox δ X ∈ punctured δ ∧ depth (ofBox δ X) = level X := by
  have h3 : ofBox δ X 3 = 1 - min 2 (max 0 (‖X‖ - 1)) := snoc_three _ _
  rcases le_total ‖X‖ 1 with h1 | h1
  · have hl : level X = 0 := by
      rw [level, max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    have hv : ‖first3 (ofBox δ X)‖ = ‖X‖ := by rw [norm_first3_ofBox hδ, hl, shrink_zero]
    have hy : ofBox δ X 3 = 1 := by
      rw [h3, max_eq_left (by linarith), min_eq_right (by norm_num)]
      ring
    refine ⟨⟨?_, Or.inr hy⟩, ?_⟩
    · rw [norm_eq_max, hv, hy, abs_one, max_eq_right h1]
    · rw [depth, hv, hy, hl, sub_self, min_eq_right (by linarith)]
      ring
  · rcases le_total ‖X‖ 3 with h2 | h2
    · have hl : level X = ‖X‖ - 1 := by
        rw [level, max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
      have hv : ‖first3 (ofBox δ X)‖ = 1 := by
        rw [norm_first3_ofBox hδ, hl, shrink_of_le (by positivity) (by linarith)]
        · ring
        · have : 4 ≤ 4 / δ := by
            rw [le_div_iff₀ hδ]
            linarith
          nlinarith
      have hy : ofBox δ X 3 = 2 - ‖X‖ := by
        rw [h3, max_eq_right (by linarith), min_eq_right (by linarith)]
        ring
      refine ⟨⟨?_, Or.inl (by linarith)⟩, ?_⟩
      · rw [norm_eq_max, hv, hy, max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)]
      · rw [depth, hv, hy, hl, sub_self, min_eq_left (by linarith)]
        ring
    · obtain ⟨hv, hy⟩ := ofBox_outer hδ h2 hX
      refine ⟨⟨?_, Or.inl (by linarith)⟩, ?_⟩
      · rw [norm_eq_max, hv, hy, abs_neg, abs_one, max_eq_right (by linarith)]
      · rw [depth, hv, hy, level, min_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring

/-- The chart lands in the box and turns the depth into the level. -/
theorem toBox_spec (hδ : 0 < δ) (hδ1 : δ ≤ 1) {y : Fin 4 → ℝ} (hy : y ∈ punctured δ) :
    0 ≤ depth y ∧ ‖toBox δ y‖ ≤ 4 - δ ∧ level (toBox δ y) = depth y ∧
      1 - min 2 (max 0 (‖toBox δ y‖ - 1)) = y 3 := by
  obtain ⟨h1, hor⟩ := hy
  rw [norm_eq_max] at h1
  have hv1 : ‖first3 y‖ ≤ 1 := h1 ▸ le_max_left _ _
  obtain ⟨h3l, h3u⟩ := abs_le.1 (h1 ▸ le_max_right _ _ : |y 3| ≤ 1)
  have hκ : 4 ≤ 4 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hR : 0 ≤ depth y → ‖toBox δ y‖ = stretch (4 / δ) (depth y) ‖first3 y‖ := fun hs =>
    norm_map_of_monotone (monotone_stretch (by positivity) _) (fun a => stretch_neg hs a) _
  rcases hv1.eq_or_lt with hv | hv
  · have hd : depth y = 1 - y 3 := by
      rw [depth, hv, sub_self, min_eq_left (by linarith), mul_zero, add_zero]
    have hs : 0 ≤ depth y := by linarith
    have hn : ‖toBox δ y‖ = 2 - y 3 := by
      rw [hR hs, hv, stretch_of_le hs (by linarith), hd]
      ring
    refine ⟨hs, by linarith, ?_, ?_⟩
    · rw [level, hn, hd, max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [hn, max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
  · have habs : |y 3| = 1 := by
      rcases max_choice ‖first3 y‖ |y 3| with e | e <;> rw [e] at h1
      · linarith
      · exact h1
    rcases (abs_eq (zero_le_one' ℝ)).1 habs with e | e
    · have hd : depth y = 0 := by
        rw [depth, e, sub_self, min_eq_right (by linarith)]
        ring
      have hn : ‖toBox δ y‖ = ‖first3 y‖ := by rw [hR hd.ge, hd, stretch_zero]
      refine ⟨hd.ge, by linarith, ?_, ?_⟩
      · rw [level, hn, hd, max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
      · rw [hn, max_eq_left (by linarith), min_eq_right (by norm_num), e, sub_zero]
    · have hvδ : δ ≤ ‖first3 y‖ := hor.resolve_right (by rw [e]; norm_num)
      have hd : depth y = 4 - 2 * ‖first3 y‖ := by
        rw [depth, e, min_eq_left (by linarith [norm_nonneg (first3 y)])]
        ring
      have hs : 0 ≤ depth y := by linarith
      have hκv : 4 ≤ 4 / δ * ‖first3 y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      have hn : ‖toBox δ y‖ = 4 - ‖first3 y‖ := by
        rw [hR hs, stretch_of_le hs (by linarith [norm_nonneg (first3 y)]), hd]
        ring
      refine ⟨hs, by linarith, ?_, ?_⟩
      · rw [level, hn, hd, max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [hn, max_eq_right (by linarith), min_eq_left (by linarith), e]
        norm_num

/-- The inverse chart undoes the chart on the punctured boundary. -/
theorem ofBox_toBox (hδ : 0 < δ) (hδ1 : δ ≤ 1) {y : Fin 4 → ℝ} (hy : y ∈ punctured δ) :
    ofBox δ (toBox δ y) = y := by
  obtain ⟨hs, -, hl, h3⟩ := toBox_spec hδ hδ1 hy
  refine eq_of_first3_eq ?_ (by rw [ofBox, snoc_three, h3])
  rw [ofBox, first3_snoc, hl]
  exact funext fun i => shrink_stretch (by positivity) hs _

/-- The chart undoes the inverse chart on the box. -/
theorem toBox_ofBox (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : Fin 3 → ℝ} (hX : ‖X‖ ≤ 4 - δ) :
    toBox δ (ofBox δ X) = X := by
  funext i
  rw [toBox, (ofBox_spec hδ hδ1 hX).2, ofBox, first3_snoc]
  exact stretch_shrink (by positivity) (level_nonneg X) _

/-- The chart is continuous. -/
theorem continuous_toBox (δ : ℝ) : Continuous (toBox δ) := by
  unfold toBox stretch clampTo depth first3
  fun_prop

/-- The inverse chart is continuous. -/
theorem continuous_ofBox (δ : ℝ) : Continuous (ofBox δ) := by
  unfold ofBox shrink clampTo level
  refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    fun_prop
  · simp only [Fin.snoc_castSucc]
    fun_prop

/-- The chart is a selection among affine maps. -/
theorem isAffineSelectionOn_toBox (δ : ℝ) : IsAffineSelectionOn (toBox δ) univ := by
  have hy : ∀ j : Fin 4, IsAffineSelectionOn (fun y : Fin 4 → ℝ => y j) univ := fun j =>
    PiecewiseLinear.isAffineSelectionOn_affine
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).toAffineMap univ
  have hc : ∀ c : ℝ, IsAffineSelectionOn (fun _ : Fin 4 → ℝ => c) univ := fun c =>
    PiecewiseLinear.isAffineSelectionOn_const c univ
  have hf : IsAffineSelectionOn first3 univ :=
    PiecewiseLinear.isAffineSelectionOn_pi fun i => hy i.castSucc
  have hd : IsAffineSelectionOn depth univ :=
    ((hc 1).sub (hy 3)).add
      (((((hc 1).sub hf.norm_pi_three).min ((hc 1).sub (hy 3))).const_smul 2).congr
        fun _ _ => rfl)
  exact PiecewiseLinear.isAffineSelectionOn_pi fun i => (hy i.castSucc).add
    (hd.neg.max (hd.min (((hy i.castSucc).const_smul (4 / δ)).congr fun _ _ => rfl)))

/-- The inverse chart is a selection among affine maps. -/
theorem isAffineSelectionOn_ofBox (δ : ℝ) : IsAffineSelectionOn (ofBox δ) univ := by
  have hx : ∀ j : Fin 3, IsAffineSelectionOn (fun X : Fin 3 → ℝ => X j) univ := fun j =>
    PiecewiseLinear.isAffineSelectionOn_affine
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).toAffineMap univ
  have hc : ∀ c : ℝ, IsAffineSelectionOn (fun _ : Fin 3 → ℝ => c) univ := fun c =>
    PiecewiseLinear.isAffineSelectionOn_const c univ
  have hn : IsAffineSelectionOn (fun X : Fin 3 → ℝ => ‖X‖) univ :=
    IsAffineSelectionOn.norm_pi_three (f := id)
      (PiecewiseLinear.isAffineSelectionOn_affine (AffineMap.id ℝ _) univ)
  have hm := (hc 0).max (hn.sub (hc 1))
  have hl : IsAffineSelectionOn level univ := hm.add ((hc 0).max (hn.sub (hc 3)))
  refine PiecewiseLinear.isAffineSelectionOn_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
  · exact ((hc 1).sub ((hc 2).min hm)).congr fun X _ => Fin.snoc_last _ _
  · exact ((hx j).sub (hl.neg.max (hl.min (((hx j).const_smul (4 / δ / (1 + 4 / δ))).congr
      fun _ _ => rfl)))).congr fun X _ => by simp [ofBox, shrink, clampTo]

/-- The punctured boundary of the cube is closed. -/
theorem isClosed_punctured (δ : ℝ) : IsClosed (punctured δ) :=
  (isClosed_eq continuous_norm continuous_const).inter
    ((isClosed_le continuous_const
      (show Continuous fun y : Fin 4 → ℝ => ‖fun i : Fin 3 => y i.castSucc‖ by fun_prop)).union
      (isClosed_eq (continuous_apply 3) continuous_const))

/-! ### The inverse chart extended to all of space -/

/-- The inverse chart, continued radially into the hole. -/
noncomputable def extend (δ : ℝ) (X : Fin 3 → ℝ) : Fin 4 → ℝ :=
  if ‖X‖ ≤ 4 - δ then ofBox δ X
  else Fin.snoc (((4 - δ) / ‖X‖) • first3 (ofBox δ (((4 - δ) / ‖X‖) • X))) (-1)

/-- The centre of the hole. -/
def holeCentre : Fin 4 → ℝ := Fin.snoc 0 (-1)

/-- On the box the extension is the inverse chart. -/
theorem extend_of_le {X : Fin 3 → ℝ} (hX : ‖X‖ ≤ 4 - δ) : extend δ X = ofBox δ X :=
  if_pos hX

/-- The extension outside the box: its height and the norm of its triple. -/
theorem extend_of_lt (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : Fin 3 → ℝ} (hX : 4 - δ < ‖X‖) :
    extend δ X = Fin.snoc (((4 - δ) / ‖X‖) • first3 (ofBox δ (((4 - δ) / ‖X‖) • X))) (-1) ∧
      ‖((4 - δ) / ‖X‖) • X‖ = 4 - δ ∧ ‖first3 (extend δ X)‖ = (4 - δ) / ‖X‖ * δ ∧
      extend δ X 3 = -1 := by
  have hr : 0 < 4 - δ := by linarith
  have hX0 : 0 < ‖X‖ := by linarith
  have hc : 0 ≤ (4 - δ) / ‖X‖ := by positivity
  have hn : ‖((4 - δ) / ‖X‖) • X‖ = 4 - δ := by
    rw [norm_smul, Real.norm_of_nonneg hc, div_mul_cancel₀ _ hX0.ne']
  have e : extend δ X =
      Fin.snoc (((4 - δ) / ‖X‖) • first3 (ofBox δ (((4 - δ) / ‖X‖) • X))) (-1) :=
    if_neg (not_le.2 hX)
  refine ⟨e, hn, ?_, by rw [e, snoc_three]⟩
  rw [e, first3_snoc, norm_smul, Real.norm_of_nonneg hc,
    (ofBox_outer hδ (by linarith) hn.le).1, hn]
  ring

/-- The extension is continuous. -/
theorem continuous_extend (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Continuous (extend δ) := by
  have hsm : ContinuousOn (fun X : Fin 3 → ℝ => (4 - δ) / ‖X‖) {X | 4 - δ ≤ ‖X‖} :=
    continuousOn_const.div continuous_norm.continuousOn fun X hX => by
      have : 4 - δ ≤ ‖X‖ := hX
      linarith
  refine continuous_if_le continuous_norm continuous_const (continuous_ofBox δ).continuousOn ?_
    fun X hX => ?_
  · have hf : Continuous first3 := by unfold first3; fun_prop
    have h1 : ContinuousOn (fun X : Fin 3 → ℝ =>
        ((4 - δ) / ‖X‖) • first3 (ofBox δ (((4 - δ) / ‖X‖) • X))) {X | 4 - δ ≤ ‖X‖} :=
      hsm.smul ((hf.comp (continuous_ofBox δ)).comp_continuousOn (hsm.smul continuousOn_id))
    refine continuousOn_pi.2 fun i => Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact continuousOn_const
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp_continuousOn h1
  · rw [hX, div_self (by linarith), one_smul, one_smul]
    exact eq_of_first3_eq (first3_snoc _ _).symm
      (by rw [snoc_three, (ofBox_outer hδ (by linarith) hX.le).2])

/-- The extension is injective. -/
theorem injective_extend (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Function.Injective (extend δ) := by
  have out : ∀ X : Fin 3 → ℝ, 4 - δ < ‖X‖ → extend δ X ∉ punctured δ := fun X hX h => by
    obtain ⟨-, -, hn, h3⟩ := extend_of_lt hδ hδ1 hX
    have h1 : (4 - δ) / ‖X‖ < 1 := (div_lt_one (by linarith)).2 hX
    rcases h.2 with h | h
    · rw [hn] at h
      nlinarith
    · rw [h3] at h
      norm_num at h
  intro X X' h
  rcases le_or_gt ‖X‖ (4 - δ) with hX | hX <;> rcases le_or_gt ‖X'‖ (4 - δ) with hX' | hX'
  · rw [extend_of_le hX, extend_of_le hX'] at h
    rw [← toBox_ofBox hδ hδ1 hX, h, toBox_ofBox hδ hδ1 hX']
  · exact (out X' hX' (h ▸ (extend_of_le hX).symm ▸ (ofBox_spec hδ hδ1 hX).1)).elim
  · exact (out X hX (h ▸ (extend_of_le hX').symm ▸ (ofBox_spec hδ hδ1 hX').1)).elim
  · obtain ⟨e, hn, hv, -⟩ := extend_of_lt hδ hδ1 hX
    obtain ⟨e', hn', hv', -⟩ := extend_of_lt hδ hδ1 hX'
    have hc0 : 0 < (4 - δ) / ‖X‖ := div_pos (by linarith) (by linarith)
    have hc : (4 - δ) / ‖X‖ = (4 - δ) / ‖X'‖ := by
      rw [h, hv'] at hv
      exact (mul_right_cancel₀ hδ.ne' hv).symm
    have hx : first3 (extend δ X) = first3 (extend δ X') := by rw [h]
    rw [e, e', first3_snoc, first3_snoc, ← hc] at hx
    rw [← hc] at hn'
    have hb : ofBox δ (((4 - δ) / ‖X‖) • X) = ofBox δ (((4 - δ) / ‖X‖) • X') :=
      eq_of_first3_eq (smul_right_injective _ hc0.ne' hx) (by
        rw [(ofBox_outer hδ (by linarith) hn.le).2, (ofBox_outer hδ (by linarith) hn'.le).2])
    have := congrArg (toBox δ) hb
    rw [toBox_ofBox hδ hδ1 hn.le, toBox_ofBox hδ hδ1 hn'.le] at this
    exact smul_right_injective _ hc0.ne' this

/-- The extension covers the boundary of the cube except the centre of the hole. -/
theorem range_extend (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    range (extend δ) = sphere (0 : Fin 4 → ℝ) 1 \ {holeCentre} := by
  ext y
  simp only [Set.mem_sdiff, mem_sphere_zero_iff_norm, mem_singleton_iff]
  constructor
  · rintro ⟨X, rfl⟩
    rcases le_or_gt ‖X‖ (4 - δ) with hX | hX
    · obtain ⟨h1, h2⟩ := (ofBox_spec hδ hδ1 hX).1
      rw [extend_of_le hX]
      refine ⟨h1, fun e => ?_⟩
      rw [e, holeCentre, first3_snoc, snoc_three, norm_zero] at h2
      rcases h2 with h | h <;> linarith
    · obtain ⟨-, -, hv, h3⟩ := extend_of_lt hδ hδ1 hX
      have h1 : 0 < (4 - δ) / ‖X‖ := div_pos (by linarith) (by linarith)
      have h2 : (4 - δ) / ‖X‖ < 1 := (div_lt_one (by linarith)).2 hX
      refine ⟨?_, fun e => ?_⟩
      · rw [norm_eq_max, hv, h3, abs_neg, abs_one, max_eq_right (by nlinarith)]
      · rw [e, holeCentre, first3_snoc, norm_zero] at hv
        nlinarith
  · rintro ⟨hy, hne⟩
    by_cases hp : y ∈ punctured δ
    · exact ⟨toBox δ y, by
        rw [extend_of_le (toBox_spec hδ hδ1 hp).2.1, ofBox_toBox hδ hδ1 hp]⟩
    · obtain ⟨hvl, h3ne⟩ := not_or.1 fun h => hp ⟨hy, h⟩
      rw [not_le] at hvl
      have h3 : y 3 = -1 := by
        rw [norm_eq_max] at hy
        rcases max_choice ‖first3 y‖ |y 3| with e | e <;> rw [e] at hy
        · linarith
        · exact ((abs_eq (zero_le_one' ℝ)).1 hy).resolve_left h3ne
      have hv : 0 < ‖first3 y‖ := norm_pos_iff.2 fun h0 => hne
        (eq_of_first3_eq (by rw [holeCentre, first3_snoc, h0])
          (by rw [holeCentre, snoc_three, h3]))
      set w : Fin 4 → ℝ := Fin.snoc ((δ / ‖first3 y‖) • first3 y) (-1) with hw
      have hwv : ‖first3 w‖ = δ := by
        rw [hw, first3_snoc, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hv.ne']
      have hwp : w ∈ punctured δ := by
        refine ⟨?_, Or.inl hwv.ge⟩
        rw [norm_eq_max, hwv, hw, snoc_three, abs_neg, abs_one, max_eq_right hδ1]
      have hn : ‖toBox δ w‖ = 4 - δ := by
        obtain ⟨-, hle, -, h3'⟩ := toBox_spec hδ hδ1 hwp
        have h4 : w 3 = -1 := by rw [hw, snoc_three]
        rw [h4] at h3'
        have h2le : 2 ≤ max 0 (‖toBox δ w‖ - 1) := by
          linarith [min_le_right (2 : ℝ) (max 0 (‖toBox δ w‖ - 1))]
        have h5 : 3 ≤ ‖toBox δ w‖ := by
          rcases le_max_iff.1 h2le with h | h <;> linarith
        have h6 := (ofBox_outer hδ h5 hle).1
        rw [ofBox_toBox hδ hδ1 hwp, hwv] at h6
        linarith
      refine ⟨(δ / ‖first3 y‖) • toBox δ w, ?_⟩
      have hR : ‖(δ / ‖first3 y‖) • toBox δ w‖ = δ / ‖first3 y‖ * (4 - δ) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hn]
      have hlt : 4 - δ < ‖(δ / ‖first3 y‖) • toBox δ w‖ := by
        rw [hR]
        exact lt_mul_of_one_lt_left (by linarith) ((one_lt_div hv).2 hvl)
      have hk : (4 - δ) / ‖(δ / ‖first3 y‖) • toBox δ w‖ = ‖first3 y‖ / δ := by
        rw [hR]
        have : (4 - δ) ≠ 0 := by linarith
        field_simp
      have hk' : ‖first3 y‖ / δ * (δ / ‖first3 y‖) = 1 := by field_simp
      rw [(extend_of_lt hδ hδ1 hlt).1, hk, smul_smul, hk', one_smul,
        ofBox_toBox hδ hδ1 hwp, hw, first3_snoc, smul_smul, hk', one_smul]
      exact eq_of_first3_eq (first3_snoc _ _) (by rw [snoc_three, h3])

/-- The extension tends to the centre of the hole at infinity. -/
theorem tendsto_extend (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (extend δ) (cocompact (Fin 3 → ℝ)) (𝓝 holeCentre) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) (g := fun X => (4 - δ) * δ / ‖X‖) ?_
    (tendsto_norm_cocompact_atTop.const_div_atTop ((4 - δ) * δ)))
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (4 - δ)] with X hX
  obtain ⟨-, -, hv, h3⟩ := extend_of_lt hδ hδ1 hX
  rw [norm_eq_max, Pi.sub_apply, holeCentre, snoc_three, h3, sub_self, abs_zero,
    max_eq_left (norm_nonneg _)]
  have e : first3 (extend δ X - Fin.snoc 0 (-1)) = first3 (extend δ X) := by
    funext i
    simp [first3]
  rw [e, hv, div_mul_eq_mul_div]

end Knot.BoxChart
