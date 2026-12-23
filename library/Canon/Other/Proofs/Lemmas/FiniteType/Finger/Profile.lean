import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The height along a finger

A finger is an arc that runs up, turns down in a cap, turns up again in a cup and leaves upwards.
Its height is affine between short windows: the first and last make it the parameter outside
`[0, 1]`, the two in the middle are those of the cap and the cup. A second profile shrinks the
middle of the unit interval linearly towards `1 / 2`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology
open Real (smoothTransition)

namespace Canon.BraidWord.Finger

/-- The smooth step from `0` at `a` to `1` at `b`. -/
def window (a b t : ℝ) : ℝ := smoothTransition ((t - a) / (b - a))

/-- The smooth plateau that vanishes outside `(a, 1 - a)` and is `1` on `[b, 1 - b]`. -/
def plateau (a b t : ℝ) : ℝ := window a b t * (1 - window (1 - b) (1 - a) t)

/-- The step along the cap. -/
def capWeight : ℝ → ℝ := window (7 / 24) (3 / 8)

/-- The step along the cup. -/
def cupWeight : ℝ → ℝ := window (5 / 8) (17 / 24)

/-- The height along a finger. -/
def height (t : ℝ) : ℝ :=
  t + window 0 (1 / 16) t * (3 / 2 * t) + capWeight t * (3 / 2 - 9 / 2 * t) +
    cupWeight t * (9 / 2 * t - 3) + window (15 / 16) 1 t * (3 / 2 - 3 / 2 * t)

/-- The map of the line that shrinks `[1 / 16, 15 / 16]` by `k` about `1 / 2`. -/
def shrink (k z : ℝ) : ℝ := z + (k - 1) * ((z - 1 / 2) * plateau 0 (1 / 16) z)

/-- A function that is negative before the middle and positive after it, linear near it. -/
def lift (t : ℝ) : ℝ := (t - 1 / 2) * plateau (1 / 16) (1 / 8) t

variable {a b t : ℝ}

lemma window_mem (a b t : ℝ) : window a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma window_of_le (hab : a < b) (h : t ≤ a) : window a b t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma window_of_ge (hab : a < b) (h : b ≤ t) : window a b t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

lemma window_mem_Ioo (hab : a < b) (h : t ∈ Ioo a b) : window a b t ∈ Ioo (0 : ℝ) 1 :=
  ⟨smoothTransition.pos_of_pos (div_pos (by linarith [h.1]) (by linarith)),
    smoothTransition.lt_one_of_lt_one ((div_lt_one (by linarith)).2 (by linarith [h.2]))⟩

lemma window_strictMonoOn (hab : a < b) : StrictMonoOn (window a b) (Icc a b) := by
  intro x hx y hy hxy
  have hd : (0 : ℝ) < b - a := by linarith
  refine smoothTransition_strictMonoOn ⟨div_nonneg (by linarith [hx.1]) hd.le, ?_⟩
    ⟨div_nonneg (by linarith [hy.1]) hd.le, ?_⟩ ((div_lt_div_iff_of_pos_right hd).2 (by linarith))
  · exact (div_le_one hd).2 (by linarith [hx.2])
  · exact (div_le_one hd).2 (by linarith [hy.2])

lemma contDiff_window (a b : ℝ) : ContDiff ℝ ∞ (window a b) :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma hasDerivAt_window (a b t : ℝ) :
    HasDerivAt (window a b) (deriv (window a b) t) t :=
  ((contDiff_window a b).differentiable (by simp) t).hasDerivAt

lemma deriv_window_eq (a b t : ℝ) :
    deriv (window a b) t = deriv smoothTransition ((t - a) / (b - a)) / (b - a) := by
  have h := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((t - a) / (b - a))).hasDerivAt.comp t (((hasDerivAt_id' t).sub_const a).div_const (b - a))
  exact h.deriv.trans (by ring)

lemma deriv_window_nonneg (hab : a < b) (t : ℝ) : 0 ≤ deriv (window a b) t := by
  rw [deriv_window_eq]
  exact div_nonneg smoothTransition.monotone.deriv_nonneg (by linarith)

lemma deriv_window_pos (hab : a < b) (h : t ∈ Ioo a b) : 0 < deriv (window a b) t := by
  rw [deriv_window_eq]
  exact div_pos (deriv_smoothTransition_pos (div_pos (by linarith [h.1]) (by linarith))
    ((div_lt_one (by linarith)).2 (by linarith [h.2]))) (by linarith)

lemma deriv_window_of_notMem (hab : a < b) (h : t ∉ Ioo a b) : deriv (window a b) t = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rw [deriv_window_eq, deriv_smoothTransition_eq_zero, zero_div]
  rcases h with h | h
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · exact Or.inr ((one_le_div (by linarith)).2 (by linarith))

lemma contDiff_plateau (a b : ℝ) : ContDiff ℝ ∞ (plateau a b) :=
  (contDiff_window a b).mul (contDiff_const.sub (contDiff_window _ _))

lemma plateau_mem (a b t : ℝ) : plateau a b t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := window_mem a b t
  obtain ⟨h₃, h₄⟩ := window_mem (1 - b) (1 - a) t
  exact ⟨mul_nonneg h₁ (by linarith), mul_le_one₀ h₂ (by linarith) (by linarith)⟩

lemma plateau_of_mem (hab : a < b) (h : t ∈ Icc b (1 - b)) : plateau a b t = 1 := by
  simp [plateau, window_of_ge hab h.1, window_of_le (by linarith : 1 - b < 1 - a) h.2]

lemma plateau_of_notMem (hab : a < b) (h : t ∉ Ioo a (1 - a)) : plateau a b t = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h
  · simp [plateau, window_of_le hab h]
  · simp [plateau, window_of_ge (by linarith : 1 - b < 1 - a) h]

lemma plateau_pos (hab : a < b) (h : t ∈ Ioo a (1 - a)) :
    0 < plateau a b t := by
  refine mul_pos ?_ (sub_pos.2 ?_)
  · exact smoothTransition.pos_of_pos (div_pos (by linarith [h.1]) (by linarith))
  · exact smoothTransition.lt_one_of_lt_one
      ((div_lt_one (by linarith)).2 (by linarith [h.2]))

/-! ### The height -/

lemma contDiff_capWeight : ContDiff ℝ ∞ capWeight := contDiff_window _ _

lemma contDiff_cupWeight : ContDiff ℝ ∞ cupWeight := contDiff_window _ _

lemma contDiff_height : ContDiff ℝ ∞ height :=
  ((((contDiff_id.add ((contDiff_window _ _).mul (by fun_prop))).add
    (contDiff_capWeight.mul (by fun_prop))).add
    (contDiff_cupWeight.mul (by fun_prop))).add ((contDiff_window _ _).mul (by fun_prop)))

lemma height_first (h : t ≤ 7 / 24) :
    height t = t + window 0 (1 / 16) t * (3 / 2 * t) := by
  simp only [height, capWeight, cupWeight,
    window_of_le (by norm_num : (7 / 24 : ℝ) < 3 / 8) h,
    window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) (h.trans (by norm_num)),
    window_of_le (by norm_num : (15 / 16 : ℝ) < 1) (h.trans (by norm_num))]
  ring

lemma height_cap (h : t ∈ Icc (7 / 24 : ℝ) (5 / 8)) :
    height t = 5 / 2 * t + capWeight t * (3 / 2 - 9 / 2 * t) := by
  simp only [height, cupWeight, window_of_ge (by norm_num : (0 : ℝ) < 1 / 16) ((by norm_num :
      (1 / 16 : ℝ) ≤ 7 / 24).trans h.1),
    window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) h.2,
    window_of_le (by norm_num : (15 / 16 : ℝ) < 1) (h.2.trans (by norm_num))]
  ring

lemma height_cup (h : t ∈ Icc (3 / 8 : ℝ) (15 / 16)) :
    height t = 3 / 2 - 2 * t + cupWeight t * (9 / 2 * t - 3) := by
  simp only [height, capWeight, window_of_ge (by norm_num : (0 : ℝ) < 1 / 16) ((by norm_num :
      (1 / 16 : ℝ) ≤ 3 / 8).trans h.1),
    window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) h.1,
    window_of_le (by norm_num : (15 / 16 : ℝ) < 1) h.2]
  ring

lemma height_last (h : 17 / 24 ≤ t) :
    height t = 5 / 2 * t - 3 / 2 + window (15 / 16) 1 t * (3 / 2 - 3 / 2 * t) := by
  simp only [height, capWeight, cupWeight,
    window_of_ge (by norm_num : (0 : ℝ) < 1 / 16) (by linarith : (1 / 16 : ℝ) ≤ t),
    window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) (by linarith : (3 / 8 : ℝ) ≤ t),
    window_of_ge (by norm_num : (5 / 8 : ℝ) < 17 / 24) h]
  ring

lemma height_middle (h : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) : height t = 3 / 2 - 2 * t := by
  rw [height_cup ⟨h.1, h.2.trans (by norm_num)⟩, cupWeight,
    window_of_le (by norm_num) h.2, zero_mul, add_zero]

lemma height_of_notMem (h : t ∉ Ioo (0 : ℝ) 1) : height t = t := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h
  · rw [height_first (h.trans (by norm_num)), window_of_le (by norm_num) h, zero_mul, add_zero]
  · rw [height_last (le_trans (by norm_num) h), window_of_ge (by norm_num) h]
    ring

/-- Away from the two turns the height has nonzero slope, positive before and after them. -/
lemma deriv_height (t : ℝ) : (t ≤ 7 / 24 → 1 ≤ deriv height t) ∧
    (t ∈ Icc (3 / 8 : ℝ) (5 / 8) → deriv height t = -2) ∧
    (17 / 24 ≤ t → 1 ≤ deriv height t) := by
  have hw : ∀ a b c d : ℝ, HasDerivAt (fun t => window a b t * (c + d * t))
      (deriv (window a b) t * (c + d * t) + window a b t * d) t := fun a b c d =>
    (hasDerivAt_window a b t).mul (((hasDerivAt_id' t).const_mul d).const_add c |>.congr_deriv
      (by ring))
  have hd : HasDerivAt height (1 +
      (deriv (window 0 (1 / 16)) t * (0 + 3 / 2 * t) + window 0 (1 / 16) t * (3 / 2)) +
      (deriv capWeight t * (3 / 2 + -9 / 2 * t) + capWeight t * (-9 / 2)) +
      (deriv cupWeight t * (-3 + 9 / 2 * t) + cupWeight t * (9 / 2)) +
      (deriv (window (15 / 16) 1) t * (3 / 2 + -3 / 2 * t) + window (15 / 16) 1 t * (-3 / 2)))
      t := by
    have e : height = fun t => t + window 0 (1 / 16) t * (0 + 3 / 2 * t) +
        capWeight t * (3 / 2 + -9 / 2 * t) + cupWeight t * (-3 + 9 / 2 * t) +
        window (15 / 16) 1 t * (3 / 2 + -3 / 2 * t) := by
      funext t; simp only [height]; ring
    rw [e]
    exact ((((hasDerivAt_id' t).add (hw _ _ _ _)).add (hw _ _ _ _)).add (hw _ _ _ _)).add
      (hw _ _ _ _)
  have h₀ := deriv_window_nonneg (by norm_num : (0 : ℝ) < 1 / 16) t
  have h₃ := deriv_window_nonneg (by norm_num : (15 / 16 : ℝ) < 1) t
  rw [hd.deriv]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e₀ : 0 ≤ deriv (window 0 (1 / 16)) t * (3 / 2 * t) := by
      rcases le_or_gt t 0 with ht | ht
      · rw [deriv_window_of_notMem (t := t) (by norm_num) fun hm => not_lt.2 ht hm.1, zero_mul]
      · exact mul_nonneg h₀ (by linarith)
    simp only [capWeight, cupWeight, deriv_window_of_notMem (t := t)
        (by norm_num : (7 / 24 : ℝ) < 3 / 8)
      (fun hm => not_lt.2 h hm.1), window_of_le (by norm_num : (7 / 24 : ℝ) < 3 / 8) h,
      deriv_window_of_notMem (t := t) (by norm_num : (5 / 8 : ℝ) < 17 / 24)
          (fun hm => by linarith [hm.1]),
      window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) (h.trans (by norm_num)),
      deriv_window_of_notMem (t := t) (by norm_num : (15 / 16 : ℝ) < 1)
          (fun hm => by linarith [hm.1]),
      window_of_le (by norm_num : (15 / 16 : ℝ) < 1) (h.trans (by norm_num))]
    nlinarith [(window_mem 0 (1 / 16) t).1]
  · simp only [capWeight, cupWeight,
      deriv_window_of_notMem (t := t) (by norm_num : (0 : ℝ) < 1 / 16)
          (fun hm => by linarith [hm.2, h.1]),
      window_of_ge (by norm_num : (0 : ℝ) < 1 / 16) (by linarith [h.1] : (1 / 16 : ℝ) ≤ t),
      deriv_window_of_notMem (t := t) (by norm_num : (7 / 24 : ℝ) < 3 / 8)
          (fun hm => not_lt.2 h.1 hm.2),
      window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) h.1,
      deriv_window_of_notMem (t := t) (by norm_num : (5 / 8 : ℝ) < 17 / 24)
          (fun hm => not_lt.2 h.2 hm.1),
      window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) h.2,
      deriv_window_of_notMem (t := t) (by norm_num : (15 / 16 : ℝ) < 1)
          (fun hm => by linarith [hm.1, h.2]),
      window_of_le (by norm_num : (15 / 16 : ℝ) < 1) (h.2.trans (by norm_num))]
    norm_num
  · have e₃ : 0 ≤ deriv (window (15 / 16) 1) t * (3 / 2 + -3 / 2 * t) := by
      rcases le_or_gt 1 t with ht | ht
      · rw [deriv_window_of_notMem (t := t) (by norm_num) fun hm => not_lt.2 ht hm.2, zero_mul]
      · exact mul_nonneg h₃ (by linarith)
    simp only [capWeight, cupWeight,
      deriv_window_of_notMem (t := t) (by norm_num : (0 : ℝ) < 1 / 16)
          (fun hm => by linarith [hm.2]),
      window_of_ge (by norm_num : (0 : ℝ) < 1 / 16) (by linarith : (1 / 16 : ℝ) ≤ t),
      deriv_window_of_notMem (t := t) (by norm_num : (7 / 24 : ℝ) < 3 / 8)
          (fun hm => by linarith [hm.2]),
      window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) (by linarith : (3 / 8 : ℝ) ≤ t),
      deriv_window_of_notMem (t := t) (by norm_num : (5 / 8 : ℝ) < 17 / 24)
          (fun hm => not_lt.2 h hm.2),
      window_of_ge (by norm_num : (5 / 8 : ℝ) < 17 / 24) h]
    nlinarith [(window_mem (15 / 16) 1 t).2]

lemma strictMonoOn_height_first : StrictMonoOn height (Iic (7 / 24)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_height.continuous.continuousOn fun x hx => by
    rw [interior_Iic] at hx
    linarith [(deriv_height x).1 (le_of_lt hx)]

lemma strictMonoOn_height_last : StrictMonoOn height (Ici (17 / 24)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_height.continuous.continuousOn fun x hx => by
    rw [interior_Ici] at hx
    linarith [(deriv_height x).2.2 (le_of_lt hx)]

lemma height_ends : height (7 / 24) = 35 / 48 ∧ height (17 / 24) = 13 / 48 := by
  constructor
  · rw [height_first le_rfl, window_of_ge (by norm_num) (by norm_num)]
    norm_num
  · rw [height_last le_rfl, window_of_le (by norm_num) (by norm_num)]
    norm_num

/-- Before the cap the height is at most `35 / 48`. -/
lemma height_first_le (h : t ≤ 7 / 24) : height t ≤ 35 / 48 :=
  height_ends.1 ▸ strictMonoOn_height_first.monotoneOn h (mem_Iic.2 le_rfl) h

/-- After the cup the height is at least `13 / 48`. -/
lemma height_last_ge (h : 17 / 24 ≤ t) : 13 / 48 ≤ height t :=
  height_ends.2 ▸ strictMonoOn_height_last.monotoneOn (mem_Ici.2 le_rfl) h h

/-- The cap lies above `35 / 48`. -/
lemma height_cap_mem (h : t ∈ Icc (7 / 24 : ℝ) (3 / 8)) :
    height t ∈ Icc (35 / 48 : ℝ) (15 / 16) := by
  obtain ⟨w₀, w₁⟩ := window_mem (7 / 24) (3 / 8) t
  rw [height_cap ⟨h.1, h.2.trans (by norm_num)⟩]
  constructor <;> simp only [capWeight] <;> nlinarith [h.1, h.2]

/-- The cup lies below `13 / 48`. -/
lemma height_cup_mem (h : t ∈ Icc (5 / 8 : ℝ) (17 / 24)) :
    height t ∈ Icc (1 / 16 : ℝ) (13 / 48) := by
  obtain ⟨w₀, w₁⟩ := window_mem (5 / 8) (17 / 24) t
  rw [height_cup ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩]
  constructor <;> simp only [cupWeight] <;> nlinarith [h.1, h.2]

/-- Between the turns the height stays in `[1 / 16, 15 / 16]`. -/
lemma height_mem_band (h : t ∈ Icc (7 / 24 : ℝ) (17 / 24)) :
    height t ∈ Icc (1 / 16 : ℝ) (15 / 16) := by
  rcases le_or_gt t (3 / 8) with h₁ | h₁
  · exact ⟨le_trans (by norm_num) (height_cap_mem ⟨h.1, h₁⟩).1, (height_cap_mem ⟨h.1, h₁⟩).2⟩
  rcases le_or_gt (5 / 8) t with h₂ | h₂
  · exact ⟨(height_cup_mem ⟨h₂, h.2⟩).1, le_trans (height_cup_mem ⟨h₂, h.2⟩).2 (by norm_num)⟩
  · rw [height_middle ⟨h₁.le, h₂.le⟩]
    constructor <;> linarith

/-- The height maps the unit interval into itself. -/
lemma height_mem (h : t ∈ Icc (0 : ℝ) 1) : height t ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt t (7 / 24) with h₁ | h₁
  · refine ⟨?_, (height_first_le h₁).trans (by norm_num)⟩
    rw [height_first h₁]
    nlinarith [(window_mem 0 (1 / 16) t).1, h.1]
  rcases le_or_gt (17 / 24) t with h₂ | h₂
  · refine ⟨le_trans (by norm_num) (height_last_ge h₂), ?_⟩
    rw [height_last h₂]
    nlinarith [(window_mem (15 / 16) 1 t).2, h.2]
  · have := height_mem_band ⟨h₁.le, h₂.le⟩
    exact ⟨le_trans (by norm_num) this.1, this.2.trans (by norm_num)⟩

/-! ### Shrinking -/

lemma shrink_one (z : ℝ) : shrink 1 z = z := by simp [shrink]

lemma shrink_of_notMem (k : ℝ) {z : ℝ} (h : z ∉ Ioo (0 : ℝ) 1) : shrink k z = z := by
  rw [shrink, plateau_of_notMem (by norm_num) (by simpa using h)]
  ring

lemma shrink_of_mem (k : ℝ) {z : ℝ} (h : z ∈ Icc (1 / 16 : ℝ) (15 / 16)) :
    shrink k z = 1 / 2 + k * (z - 1 / 2) := by
  rw [shrink, plateau_of_mem (by norm_num) ⟨h.1, h.2.trans (by norm_num)⟩]
  ring

lemma contDiff_shrink : ContDiff ℝ ∞ fun q : ℝ × ℝ => shrink q.1 q.2 :=
  contDiff_snd.add ((contDiff_fst.sub contDiff_const).mul
    ((contDiff_snd.sub contDiff_const).mul ((contDiff_plateau _ _).comp contDiff_snd)))

/-- Shrinking by a positive factor keeps the slope positive. -/
lemma deriv_shrink_pos {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (z : ℝ) : 0 < deriv (shrink k) z := by
  have hw := hasDerivAt_window 0 (1 / 16) z
  have hv := hasDerivAt_window (1 - 1 / 16) (1 - 0) z
  set p := plateau 0 (1 / 16) z with hp
  set p' := deriv (window 0 (1 / 16)) z * (1 - window (1 - 1 / 16) (1 - 0) z) +
    window 0 (1 / 16) z * -deriv (window (1 - 1 / 16) (1 - 0)) z with hp'
  have hd : HasDerivAt (shrink k) (1 + (k - 1) * (1 * p + (z - 1 / 2) * p')) z :=
    (hasDerivAt_id' z).add ((((hasDerivAt_id' z).sub_const (1 / 2)).mul
      (hw.mul (hv.const_sub 1))).const_mul (k - 1))
  rw [hd.deriv]
  have hsign : (z - 1 / 2) * p' ≤ 0 := by
    have h₀ := deriv_window_nonneg (by norm_num : (0 : ℝ) < 1 / 16) z
    have h₁ := deriv_window_nonneg (by norm_num : (1 - 1 / 16 : ℝ) < 1 - 0) z
    rcases le_or_gt z (1 / 2) with hz | hz
    · rw [hp', deriv_window_of_notMem (t := z) (by norm_num : (1 - 1 / 16 : ℝ) < 1 - 0)
        (fun hm => by linarith [hm.1])]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by
        nlinarith [(window_mem (1 - 1 / 16) (1 - 0) z).2])
    · rw [hp', deriv_window_of_notMem (t := z) (by norm_num : (0 : ℝ) < 1 / 16)
        (fun hm => by linarith [hm.2])]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by
        nlinarith [(window_mem 0 (1 / 16) z).1])
  nlinarith [(plateau_mem 0 (1 / 16) z).1, (plateau_mem 0 (1 / 16) z).2]

lemma shrink_strictMono {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) : StrictMono (shrink k) :=
  strictMono_of_deriv_pos (deriv_shrink_pos hk hk1)

lemma shrink_mem {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) {z : ℝ} (h : z ∈ Icc (0 : ℝ) 1) :
    shrink k z ∈ Icc (0 : ℝ) 1 := by
  have h₀ : shrink k 0 = 0 := shrink_of_notMem k (by simp)
  have h₁ : shrink k 1 = 1 := shrink_of_notMem k (by simp)
  exact ⟨h₀ ▸ (shrink_strictMono hk hk1).monotone h.1, h₁ ▸ (shrink_strictMono hk hk1).monotone h.2⟩

/-! ### The lift -/

lemma contDiff_lift : ContDiff ℝ ∞ lift :=
  (contDiff_id.sub contDiff_const).mul (contDiff_plateau _ _)

lemma lift_abs_le (t : ℝ) : |lift t| ≤ 1 / 2 := by
  obtain ⟨h₀, h₁⟩ := plateau_mem (1 / 16) (1 / 8) t
  by_cases ht : t ∈ Ioo (1 / 16 : ℝ) (1 - 1 / 16)
  · rw [lift, abs_mul, abs_of_nonneg h₀]
    have : |t - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    nlinarith [abs_nonneg (t - 1 / 2)]
  · rw [lift, plateau_of_notMem (by norm_num) ht, mul_zero, abs_zero]
    norm_num

lemma lift_middle (h : t ∈ Icc (1 / 8 : ℝ) (7 / 8)) : lift t = t - 1 / 2 := by
  rw [lift, plateau_of_mem (by norm_num) ⟨h.1, h.2.trans (by norm_num)⟩, mul_one]

lemma lift_of_notMem (h : t ∉ Ioo (1 / 16 : ℝ) (15 / 16)) : lift t = 0 := by
  rw [lift, plateau_of_notMem (by norm_num)
    (fun hm => h ⟨hm.1, lt_of_lt_of_eq hm.2 (by norm_num)⟩), mul_zero]

lemma lift_nonpos (h : t ≤ 1 / 2) : lift t ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by linarith) (plateau_mem _ _ _).1

lemma lift_nonneg (h : 1 / 2 ≤ t) : 0 ≤ lift t :=
  mul_nonneg (by linarith) (plateau_mem _ _ _).1

lemma lift_eq_zero (h : lift t = 0) : t ∉ Ioo (1 / 16 : ℝ) (15 / 16) ∨ t = 1 / 2 := by
  rcases mul_eq_zero.1 h with h₁ | h₁
  · exact Or.inr (by linarith)
  · refine Or.inl fun hm => (plateau_pos (by norm_num)
      ⟨hm.1, lt_of_lt_of_eq hm.2 (by norm_num)⟩).ne' h₁

end Canon.BraidWord.Finger
