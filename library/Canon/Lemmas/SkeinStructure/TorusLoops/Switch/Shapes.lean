/-
The motions of a pair which show a crossing or its smoothing in a window.
-/
import Canon.Lemmas.SkeinStructure.CrossingWindow.Chart
import Canon.Lemmas.SkeinStructure.TorusLoops.Switch.PairPath

/-!
# The pictures of a crossing and of its smoothing as motions of a pair

In the middle of the unit of depth of a letter the two points follow the picture of a crossing or
of its smoothing, scaled into a small window.  The loops so obtained are homotopic to those of
the word with the letter, or without it.

## Main definitions

* `SkeinStructure.TorusLoops.Switch.crossDir`, `SkeinStructure.TorusLoops.Switch.crossHeight`:
  the crossing.
* `SkeinStructure.TorusLoops.Switch.smoothDir`, `SkeinStructure.TorusLoops.Switch.smoothHeight`:
  the smoothing.

## Main results

* `SkeinStructure.TorusLoops.Switch.confHomotopic_cross`,
  `SkeinStructure.TorusLoops.Switch.confHomotopic_smooth`: the two homotopies.
-/

open Braid Set Skein
open SkeinStructure.CrossingWindow (radius six_le_radius)
open scoped ContDiff

noncomputable section

namespace SkeinStructure.TorusLoops.Switch

variable {n : ℕ} {i : Fin (n - 1)}

/-- The depth taken by a unit of the coordinate of the window. -/
def windowScale : ℝ :=
  1 / (6 * (radius + 1))

/-- The scale is positive and small. -/
theorem windowScale_pos : 0 < windowScale ∧ windowScale ≤ 1 / 42 := by
  have := six_le_radius
  unfold windowScale
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

/-- The coordinate in the window at the depth `s`. -/
def windowTime (s : ℝ) : ℝ :=
  (s - 1 / 2) / windowScale

/-- The function which cuts the picture off: `1` on `[1/8, 7/8]`, `0` outside `(0, 1)`. -/
def windowBump (s : ℝ) : ℝ :=
  Real.smoothTransition (8 * s) * Real.smoothTransition (8 - 8 * s)

/-- The direction in a crossing. -/
def crossDir (a s : ℝ) : ℝ :=
  a * windowTime s * windowBump s

/-- The height in a crossing: from that of the slots down to the exchanged one, over a hill of
sign `ζ` in the window. -/
def crossHeight (i : Fin (n - 1)) (ζ s : ℝ) : ℝ :=
  halfGap i * (Real.smoothTransition (2 - 8 * s) - Real.smoothTransition (8 * s - 6)) +
    ζ * (halfGap i / 3) * hill (windowTime s)

/-- The direction in the smoothing. -/
def smoothDir (a s : ℝ) : ℝ :=
  -(a * smoothAbs (windowTime s)) * windowBump s

/-- The height in the smoothing. -/
def smoothHeight (i : Fin (n - 1)) (s : ℝ) : ℝ :=
  halfGap i * (Real.smoothTransition (2 - 8 * s) + Real.smoothTransition (8 * s - 6))

/-- An auxiliary height, which changes sign on the side of the window given by `ζ`. -/
def auxHeight (i : Fin (n - 1)) (ζ s : ℝ) : ℝ :=
  halfGap i * (1 - 2 * Real.smoothTransition (8 * s - (7 + 3 * ζ) / 2))

/-- An auxiliary direction of sign `ζ`. -/
def auxDir (n : ℕ) (ζ s : ℝ) : ℝ :=
  ζ / n * (Real.smoothTransition s * Real.smoothTransition (1 - s))

/-- The cut-off takes values in `[0, 1]`. -/
theorem windowBump_mem (s : ℝ) : windowBump s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The cut-off vanishes outside the unit of depth. -/
theorem windowBump_eq_zero {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) : windowBump s = 0 := by
  rcases hs with h | h
  · rw [windowBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [windowBump, Real.smoothTransition.zero_of_nonpos (x := 8 - 8 * s) (by linarith), mul_zero]

/-- The cut-off is positive inside. -/
theorem windowBump_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) : 0 < windowBump s :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))

/-- The cut-off is `1` around the window. -/
theorem windowBump_eq_one {s : ℝ} (hs : 1 / 8 ≤ s) (hs' : s ≤ 7 / 8) : windowBump s = 1 := by
  rw [windowBump, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The coordinate of the window is bounded on the unit of depth. -/
theorem abs_windowTime_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    |windowTime s| ≤ 3 * (radius + 1) := by
  have := six_le_radius
  rw [windowTime, windowScale, abs_div, abs_of_pos (show (0 : ℝ) < 1 / (6 * (radius + 1)) by
    positivity), div_le_iff₀ (by positivity)]
  have h : |s - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-- The hill is over at the depths at which the height moves. -/
theorem hill_windowTime_eq_zero {s : ℝ} (hs : s ≤ 1 / 3 ∨ 2 / 3 ≤ s) :
    hill (windowTime s) = 0 := by
  obtain ⟨h0, h1⟩ := windowScale_pos
  refine hill_of_one_le ?_
  rw [windowTime, abs_div, abs_of_pos h0, one_le_div h0, le_abs]
  rcases hs with h | h
  · right; linarith
  · left; linarith

/-- The box of the heights of a crossing. -/
theorem abs_crossHeight_le (hi : 0 < i.val) {ζ : ℝ} (hζ : |ζ| = 1) (s : ℝ) :
    |crossHeight i ζ s| ≤ halfGap i := by
  have hd := (halfGap_pos hi).le
  by_cases hs : s ≤ 1 / 3 ∨ 2 / 3 ≤ s
  · rw [crossHeight, hill_windowTime_eq_zero hs, mul_zero, add_zero, abs_mul, abs_of_nonneg hd]
    refine mul_le_of_le_one_right hd (abs_le.2 ⟨?_, ?_⟩)
    · linarith [Real.smoothTransition.nonneg (2 - 8 * s),
        Real.smoothTransition.le_one (8 * s - 6)]
    · linarith [Real.smoothTransition.le_one (2 - 8 * s),
        Real.smoothTransition.nonneg (8 * s - 6)]
  · obtain ⟨h1, h2⟩ := not_or.1 hs
    rw [crossHeight, Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h1]),
      Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h2]), sub_zero, mul_zero,
      zero_add, abs_mul, abs_mul, hζ, one_mul, abs_div, abs_of_nonneg hd,
      abs_of_nonneg (hill_nonneg _), abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    nlinarith [hill_le_one (windowTime s), hill_nonneg (windowTime s)]

/-- The box of the heights of the smoothing. -/
theorem abs_smoothHeight_le (hi : 0 < i.val) (s : ℝ) : |smoothHeight i s| ≤ halfGap i := by
  have hd := (halfGap_pos hi).le
  rw [smoothHeight, abs_mul, abs_of_nonneg hd]
  refine mul_le_of_le_one_right hd ?_
  rw [abs_of_nonneg (add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  rcases le_total s (1 / 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := 8 * s - 6) (by linarith), add_zero]
    exact Real.smoothTransition.le_one _
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - 8 * s) (by linarith), zero_add]
    exact Real.smoothTransition.le_one _

/-- The box of the auxiliary height. -/
theorem abs_auxHeight_le (hi : 0 < i.val) (ζ s : ℝ) : |auxHeight i ζ s| ≤ halfGap i := by
  rw [auxHeight, abs_mul, abs_of_nonneg (halfGap_pos hi).le]
  exact mul_le_of_le_one_right (halfGap_pos hi).le (abs_le.2
    ⟨by linarith [Real.smoothTransition.le_one (8 * s - (7 + 3 * ζ) / 2)],
      by linarith [Real.smoothTransition.nonneg (8 * s - (7 + 3 * ζ) / 2)]⟩)

/-- The box of the auxiliary direction. -/
theorem abs_auxDir_le (n : ℕ) {ζ : ℝ} (hζ : |ζ| = 1) (s : ℝ) : |auxDir n ζ s| ≤ 1 / n := by
  rw [auxDir, abs_mul, abs_div, hζ, Nat.abs_cast,
    abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _))

/-- The box of the directions of the pictures, for a small enough scale. -/
theorem abs_dir_le {a : ℝ} (ha : 0 ≤ a) (ha' : a * (3 * radius + 4) ≤ 1 / n) (s : ℝ) :
    |crossDir a s| ≤ 1 / n ∧ |smoothDir a s| ≤ 1 / n := by
  have hb := windowBump_mem s
  by_cases hs : s ≤ 0 ∨ 1 ≤ s
  · simp [crossDir, smoothDir, windowBump_eq_zero hs]
  obtain ⟨h0, h1⟩ := not_or.1 hs
  have ht := abs_windowTime_le (not_le.1 h0).le (not_le.1 h1).le
  have hR := six_le_radius
  constructor
  · rw [crossDir, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb.1]
    refine (mul_le_of_le_one_right (by positivity) hb.2).trans (le_trans ?_ ha')
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  · rw [smoothDir, abs_mul, abs_neg, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb.1,
      abs_of_pos (smoothAbs_pos _)]
    refine (mul_le_of_le_one_right (mul_nonneg ha (smoothAbs_pos _).le) hb.2).trans
      (le_trans ?_ ha')
    exact mul_le_mul_of_nonneg_left (by linarith [smoothAbs_le (windowTime s)]) ha

variable {a ζ : ℝ}

/-- The crossing is a pair path which exchanges the slots. -/
theorem isPairShape_cross (hi : 0 < i.val) (ha : 0 ≤ a) (ha' : a * (3 * radius + 4) ≤ 1 / n)
    (hζ : |ζ| = 1) : IsPairShape i (crossDir a) (crossHeight i ζ) (-1) where
  contDiff_dir := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    unfold crossDir windowTime windowBump
    fun_prop
  contDiff_height := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    have := contDiff_hill
    unfold crossHeight windowTime
    fun_prop
  dir_of_nonpos s hs := by simp [crossDir, windowBump_eq_zero (Or.inl hs)]
  dir_of_one_le s hs := by simp [crossDir, windowBump_eq_zero (Or.inr hs)]
  height_of_nonpos s hs := by
    rw [crossHeight, hill_windowTime_eq_zero (Or.inl (by linarith)),
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  height_of_one_le s hs := by
    rw [crossHeight, hill_windowTime_eq_zero (Or.inr (by linarith)),
      Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  inBox s := ⟨(abs_dir_le ha ha' s).1, abs_crossHeight_le hi hζ s⟩

/-- The smoothing is a pair path which returns to the slots. -/
theorem isPairShape_smooth (hi : 0 < i.val) (ha : 0 ≤ a) (ha' : a * (3 * radius + 4) ≤ 1 / n) :
    IsPairShape i (smoothDir a) (smoothHeight i) 1 where
  contDiff_dir := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    have := contDiff_smoothAbs
    unfold smoothDir windowTime windowBump
    fun_prop
  contDiff_height := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    unfold smoothHeight
    fun_prop
  dir_of_nonpos s hs := by simp [smoothDir, windowBump_eq_zero (Or.inl hs)]
  dir_of_one_le s hs := by simp [smoothDir, windowBump_eq_zero (Or.inr hs)]
  height_of_nonpos s hs := by
    rw [smoothHeight, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  height_of_one_le s hs := by
    rw [smoothHeight, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  inBox s := ⟨(abs_dir_le ha ha' s).2, abs_smoothHeight_le hi s⟩

/-- The sign `ζ` is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one (hζ : |ζ| = 1) : ζ = 1 ∨ ζ = -1 :=
  abs_eq zero_le_one |>.1 hζ

/-- A pair path with an auxiliary height exchanges the slots. -/
theorem isPairShape_auxHeight (hi : 0 < i.val) (hζ : |ζ| = 1) {X : ℝ → ℝ}
    (hX : ContDiff ℝ ∞ X) (h0 : ∀ s, s ≤ 0 → X s = 0) (h1 : ∀ s, 1 ≤ s → X s = 0)
    (hb : ∀ s, |X s| ≤ 1 / n) : IsPairShape i X (auxHeight i ζ) (-1) where
  contDiff_dir := hX
  contDiff_height := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    unfold auxHeight
    fun_prop
  dir_of_nonpos := h0
  dir_of_one_le := h1
  height_of_nonpos s hs := by
    rw [auxHeight, Real.smoothTransition.zero_of_nonpos (by
      rcases eq_one_or_eq_neg_one hζ with rfl | rfl <;> linarith)]
    ring
  height_of_one_le s hs := by
    rw [auxHeight, Real.smoothTransition.one_of_one_le (by
      rcases eq_one_or_eq_neg_one hζ with rfl | rfl <;> linarith)]
    ring
  inBox s := ⟨hb s, abs_auxHeight_le hi ζ s⟩

/-- The auxiliary direction is smooth. -/
theorem contDiff_auxDir (n : ℕ) (ζ : ℝ) : ContDiff ℝ ∞ (auxDir n ζ) := by
  have := Real.smoothTransition.contDiff (n := ⊤)
  unfold auxDir
  fun_prop

/-- The auxiliary direction vanishes outside the unit of depth. -/
theorem auxDir_eq_zero (n : ℕ) (ζ : ℝ) {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) : auxDir n ζ s = 0 := by
  rcases hs with h | h
  · rw [auxDir, Real.smoothTransition.zero_of_nonpos h, zero_mul, mul_zero]
  · rw [auxDir, Real.smoothTransition.zero_of_nonpos (x := 1 - s) (by linarith), mul_zero,
      mul_zero]

/-- The auxiliary direction has the sign `ζ` inside. -/
theorem mul_auxDir_pos (hn : 0 < n) (hζ : |ζ| = 1) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    0 < ζ * auxDir n ζ s := by
  have h2 : ζ * ζ = 1 := by rw [← abs_mul_abs_self, hζ, one_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [auxDir, ← mul_assoc, ← mul_div_assoc, h2]
  exact mul_pos (by positivity) (mul_pos (Real.smoothTransition.pos_of_pos hs)
    (Real.smoothTransition.pos_of_pos (by linarith)))

/-- A pair path with a resting height returns to the slots. -/
theorem isPairShape_rest (hi : 0 < i.val) {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (h0 : ∀ s, s ≤ 0 → X s = 0) (h1 : ∀ s, 1 ≤ s → X s = 0) (hb : ∀ s, |X s| ≤ 1 / n) :
    IsPairShape i X (fun _ => halfGap i) 1 where
  contDiff_dir := hX
  contDiff_height := contDiff_const
  dir_of_nonpos := h0
  dir_of_one_le := h1
  height_of_nonpos _ _ := rfl
  height_of_one_le _ _ := (one_mul _).symm
  inBox s := ⟨hb s, (abs_of_pos (halfGap_pos hi)).le⟩

/-- The first comparison of a crossing: the heights are smoothed out. -/
theorem cross_compare (hi : 0 < i.val) (ha : 0 < a) (hζ : |ζ| = 1) {s : ℝ} (hs : 0 < s) :
    0 < crossDir a s * crossDir a s ∨ 0 < crossHeight i ζ s * auxHeight i ζ s := by
  have hd := halfGap_pos hi
  rcases lt_or_ge s 1 with hs' | hs'
  · rcases eq_or_ne s (1 / 2) with rfl | hne
    · right
      rw [crossHeight, show windowTime (1 / 2) = 0 by simp [windowTime], hill_zero,
        Real.smoothTransition.zero_of_nonpos (by norm_num),
        Real.smoothTransition.zero_of_nonpos (by norm_num), auxHeight]
      rcases eq_one_or_eq_neg_one hζ with rfl | rfl
      · rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
        nlinarith
      · rw [Real.smoothTransition.one_of_one_le (by norm_num)]
        nlinarith
    · left
      refine mul_self_pos.2 (mul_ne_zero (mul_ne_zero ha.ne' ?_) (windowBump_pos hs hs').ne')
      exact div_ne_zero (sub_ne_zero.2 hne) windowScale_pos.1.ne'
  · right
    rw [(isPairShape_cross (a := 0) hi le_rfl (by simp) hζ).height_of_one_le s hs',
      (isPairShape_auxHeight (X := fun _ => 0) hi hζ contDiff_const (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ => by simp)).height_of_one_le s hs']
    nlinarith

/-- The second comparison of a crossing: the direction is straightened. -/
theorem aux_compare (hi : 0 < i.val) (ha : 0 < a) (hζ : |ζ| = 1) {s : ℝ} (hs : 0 < s) :
    0 < crossDir a s * auxDir n ζ s ∨ 0 < auxHeight i ζ s * auxHeight i ζ s := by
  rcases eq_or_ne (auxHeight i ζ s) 0 with h | h
  · left
    have hn : 0 < n := by omega
    have hst : Real.smoothTransition (8 * s - (7 + 3 * ζ) / 2) = 1 / 2 := by
      rw [auxHeight, mul_eq_zero] at h
      linarith [h.resolve_left (halfGap_pos hi).ne']
    have h0 : 0 < 8 * s - (7 + 3 * ζ) / 2 := by
      by_contra hle
      rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hle)] at hst
      norm_num at hst
    have h1 : 8 * s - (7 + 3 * ζ) / 2 < 1 := by
      by_contra hle
      rw [Real.smoothTransition.one_of_one_le (not_lt.1 hle)] at hst
      norm_num at hst
    have hs' : s < 1 := by rcases eq_one_or_eq_neg_one hζ with rfl | rfl <;> linarith
    have hb := windowBump_pos hs hs'
    have hw := windowScale_pos.1
    have haux := mul_auxDir_pos hn hζ hs hs'
    have hc : 0 < ζ * crossDir a s := by
      have ht : 0 < ζ * windowTime s := by
        rw [windowTime, ← mul_div_assoc]
        refine div_pos ?_ hw
        rcases eq_one_or_eq_neg_one hζ with rfl | rfl <;> linarith
      have := mul_pos (mul_pos ha ht) hb
      rw [crossDir]
      linarith
    have h2 : ζ * ζ = 1 := by rw [← abs_mul_abs_self, hζ, one_mul]
    calc (0 : ℝ) < (ζ * crossDir a s) * (ζ * auxDir n ζ s) := mul_pos hc haux
      _ = ζ * ζ * (crossDir a s * auxDir n ζ s) := by ring
      _ = crossDir a s * auxDir n ζ s := by rw [h2, one_mul]
  · exact Or.inr (mul_self_pos.2 h)

variable {v : List (Fin (n - 1) × Bool)}

/-- The permutation of a word followed by a crossing. -/
theorem pairPath_adjSwap (hi : 0 < i.val) {X V : ℝ → ℝ} (h : IsPairShape i X V (-1)) (k : Fin n)
    (s : ℝ) (hs : 1 ≤ s) : pairPath i X V k s = ((BraidGroup.adjSwap n i k).val : ℂ) :=
  pairPath_of_eq_neg hi (h.dir_of_one_le s hs) (by rw [h.height_of_one_le s hs, neg_one_mul]) k

/-- A word followed by a crossing gives paths of the word with the letter. -/
theorem isBraidPath_cross (hi : 0 < i.val) (b : Bool) {X V : ℝ → ℝ}
    (h : IsPairShape i X V (-1)) :
    IsBraidPath (strandPerm (v ++ [(i, b)])) (wordPath v i X V) (v.length + 1) := by
  rw [strandPerm_append_singleton]
  exact isBraidPath_wordPath hi h (pairPath_adjSwap hi h)

/-- A word followed by a smoothing gives paths of the word. -/
theorem isBraidPath_smooth (hi : 0 < i.val) {X V : ℝ → ℝ} (h : IsPairShape i X V 1) :
    IsBraidPath (strandPerm v) (wordPath v i X V) (v.length + 1) := by
  have := isBraidPath_wordPath (v := v) hi h (ρ := 1) fun k s hs =>
    pairPath_of_eq hi (h.dir_of_one_le s hs) (by rw [h.height_of_one_le s hs, one_mul]) k
  rwa [one_mul] at this

/-- The sign of a letter is a sign. -/
theorem abs_letterSign (b : Bool) : |letterSign b| = 1 := by
  cases b <;> simp [letterSign]

/-- The loop of a word with a letter at the end is homotopic to the loop which shows the crossing
in a window. -/
theorem confHomotopic_cross (v : List (Fin (n - 1) × Bool)) (hi : 0 < i.val) (b : Bool)
    (ha : 0 < a) (ha' : a * (3 * radius + 4) ≤ 1 / n) :
    ConfHomotopic (strandPerm (v ++ [(i, b)]))
      (fun k θ => (ClosedBraid.strandPos (v ++ [(i, b)]) k θ).1)
      (fun k θ => (ClosedBraid.strandPos (v ++ [(i, b)]) k θ).2)
      (pathLoopR (strandPerm (v ++ [(i, b)]))
        (wordPath v i (crossDir a) (crossHeight i (letterSign b))) (v.length + 1))
      (pathLoopZ (strandPerm (v ++ [(i, b)]))
        (wordPath v i (crossDir a) (crossHeight i (letterSign b))) (v.length + 1)) := by
  set ζ := letterSign b with hζdef
  have hζ : |ζ| = 1 := abs_letterSign b
  have hn : 0 < n := by omega
  have hlen : ((v ++ [(i, b)]).length : ℝ) ≤ v.length + 1 := by simp
  have s1 := isPairShape_cross hi ha.le ha' hζ
  have s2 := isPairShape_auxHeight hi hζ s1.contDiff_dir s1.dir_of_nonpos s1.dir_of_one_le
    fun s => (s1.inBox s).1
  have s3 := isPairShape_auxHeight hi hζ (contDiff_auxDir n ζ)
    (fun s hs => auxDir_eq_zero n ζ (Or.inl hs)) (fun s hs => auxDir_eq_zero n ζ (Or.inr hs))
    (abs_auxDir_le n hζ)
  have h3 : ∀ s, 0 < s → 0 < auxHeight i ζ s * Real.cos (Real.pi * Real.smoothTransition s) ∨
      0 < auxDir n ζ s * (letterSign b * crossBump s) := fun s hs => by
    rcases lt_or_ge s 1 with hs' | hs'
    · right
      rw [← hζdef, ← mul_assoc, mul_comm (auxDir n ζ s) ζ]
      exact mul_pos (mul_auxDir_pos hn hζ hs hs') (crossBump_pos hs hs')
    · left
      rw [s3.height_of_one_le s hs', Real.smoothTransition.one_of_one_le hs', mul_one, Real.cos_pi]
      linarith [halfGap_pos hi]
  exact (confHomotopic_strandPos_pathLoop _ hlen (by positivity)).trans
    ((confHomotopic_pathLoop (isBraidPath_strand _ hlen) (isBraidPath_cross hi b s3)
      (sameOrderPattern_strand_wordPath hi b s3 h3)).trans
    ((confHomotopic_pathLoop (isBraidPath_cross hi b s3) (isBraidPath_cross hi b s2)
      fun t => (sameOrderPattern_wordPath hi s2 s3
          (fun _ hs => aux_compare hi ha hζ hs) t).symm).trans
    (confHomotopic_pathLoop (isBraidPath_cross hi b s2) (isBraidPath_cross hi b s1)
      fun t => (sameOrderPattern_wordPath hi s1 s2
          (fun _ hs => cross_compare hi ha hζ hs) t).symm)))

/-- The loop of a word is homotopic to the loop which shows the smoothing in a window at its
end. -/
theorem confHomotopic_smooth (v : List (Fin (n - 1) × Bool)) (hi : 0 < i.val) (ha : 0 < a)
    (ha' : a * (3 * radius + 4) ≤ 1 / n) :
    ConfHomotopic (strandPerm v) (fun k θ => (ClosedBraid.strandPos v k θ).1)
      (fun k θ => (ClosedBraid.strandPos v k θ).2)
      (pathLoopR (strandPerm v) (wordPath v i (smoothDir a) (smoothHeight i)) (v.length + 1))
      (pathLoopZ (strandPerm v) (wordPath v i (smoothDir a) (smoothHeight i)) (v.length + 1)) := by
  have hn : 0 < n := by omega
  have hd := halfGap_pos hi
  have hlen : (v.length : ℝ) ≤ v.length + 1 := by simp
  have h1' : |(-1 : ℝ)| = 1 := by simp
  have s1 := isPairShape_smooth hi ha.le ha'
  have s2 := isPairShape_rest hi (contDiff_auxDir n (-1))
    (fun s hs => auxDir_eq_zero n _ (Or.inl hs)) (fun s hs => auxDir_eq_zero n _ (Or.inr hs))
    (abs_auxDir_le n h1')
  have s3 := isPairShape_rest hi (X := fun _ => 0) contDiff_const (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => by simp)
  have h1 : ∀ s, 0 < s → 0 < smoothDir a s * auxDir n (-1) s ∨
      0 < smoothHeight i s * halfGap i := fun s hs => by
    rcases lt_or_ge s 1 with hs' | hs'
    · left
      have := mul_auxDir_pos hn h1' hs hs'
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
        (neg_neg_of_pos (mul_pos ha (smoothAbs_pos _))) (windowBump_pos hs hs')) (by linarith)
    · right
      rw [s1.height_of_one_le s hs']
      nlinarith
  have h := confHomotopic_pathLoop (isBraidPath_smooth (v := v) hi s3)
    (isBraidPath_smooth hi s2) fun t => (sameOrderPattern_wordPath hi s2 s3
      (fun _ _ => Or.inr (mul_self_pos.2 hd.ne')) t).symm
  rw [wordPath_const hi] at h
  exact (confHomotopic_strandPos_pathLoop _ hlen (by positivity)).trans (h.trans
    (confHomotopic_pathLoop (isBraidPath_smooth hi s2) (isBraidPath_smooth hi s1)
      fun t => (sameOrderPattern_wordPath hi s1 s2 h1 t).symm))

/-! ### The pictures in the window -/

/-- The depth at the coordinate `θ` of the window. -/
theorem windowTime_depth (θ : ℝ) : windowTime (1 / 2 + windowScale * θ) = θ := by
  rw [windowTime, add_sub_cancel_left, mul_div_cancel_left₀ _ windowScale_pos.1.ne']

/-- The depths of a window are in the middle of the unit. -/
theorem depth_mem {θ : ℝ} (hθ : |θ| ≤ radius + 1) :
    1 / 2 + windowScale * θ ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  have := six_le_radius
  have h : |windowScale * θ| ≤ 1 / 6 := by
    rw [abs_mul, abs_of_pos windowScale_pos.1, windowScale]
    calc 1 / (6 * (radius + 1)) * |θ| ≤ 1 / (6 * (radius + 1)) * (radius + 1) :=
          mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = 1 / 6 := by field_simp
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨by linarith, by linarith⟩

/-- The pictures in the window. -/
theorem shapes_window (i : Fin (n - 1)) (a ζ : ℝ) {θ : ℝ} (hθ : |θ| ≤ radius + 1) :
    crossDir a (1 / 2 + windowScale * θ) = a * θ ∧
      crossHeight i ζ (1 / 2 + windowScale * θ) = ζ * (halfGap i / 3) * hill θ ∧
      smoothDir a (1 / 2 + windowScale * θ) = -(a * smoothAbs θ) ∧
      smoothHeight i (1 / 2 + windowScale * θ) = 0 := by
  obtain ⟨h1, h2⟩ := depth_mem hθ
  simp only [crossDir, crossHeight, smoothDir, smoothHeight, windowTime_depth,
    windowBump_eq_one (show 1 / 8 ≤ 1 / 2 + windowScale * θ by linarith)
      (show 1 / 2 + windowScale * θ ≤ 7 / 8 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 2 - 8 * (1 / 2 + windowScale * θ) ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 8 * (1 / 2 + windowScale * θ) - 6 ≤ 0 by linarith)]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Before the window the crossing and the smoothing agree. -/
theorem shapes_before (i : Fin (n - 1)) (a ζ : ℝ) {s : ℝ} (hs : windowTime s ≤ -(3 / 2)) :
    crossDir a s = smoothDir a s ∧ crossHeight i ζ s = smoothHeight i s := by
  have h : |windowTime s| = -windowTime s := abs_of_nonpos (by linarith)
  have hs' : s ≤ 1 / 2 := by
    rw [windowTime, div_le_iff₀ windowScale_pos.1] at hs
    linarith [windowScale_pos.1]
  rw [crossDir, smoothDir, smoothAbs_eq_abs_of_le (by rw [h]; linarith), h, crossHeight,
    smoothHeight, hill_of_one_le (by rw [h]; linarith),
    Real.smoothTransition.zero_of_nonpos (x := 8 * s - 6) (by linarith)]
  constructor <;> ring

/-- After the window the crossing is the smoothing with the two points exchanged. -/
theorem shapes_after (i : Fin (n - 1)) (a ζ : ℝ) {s : ℝ} (hs : 3 / 2 ≤ windowTime s) :
    crossDir a s = -smoothDir a s ∧ crossHeight i ζ s = -smoothHeight i s := by
  have h : |windowTime s| = windowTime s := abs_of_nonneg (by linarith)
  have hs' : 1 / 2 ≤ s := by
    rw [windowTime, le_div_iff₀ windowScale_pos.1] at hs
    linarith [windowScale_pos.1]
  rw [crossDir, smoothDir, smoothAbs_eq_abs_of_le (by rw [h]; linarith), h, crossHeight,
    smoothHeight, hill_of_one_le (by rw [h]; linarith),
    Real.smoothTransition.zero_of_nonpos (x := 2 - 8 * s) (by linarith)]
  constructor <;> ring

/-- Where a crossing has the height `0` its direction is at least the scale. -/
theorem le_abs_crossDir (hi : 0 < i.val) (ha : 0 ≤ a) (hζ : |ζ| = 1) {s : ℝ}
    (h : crossHeight i ζ s = 0) : a ≤ |crossDir a s| := by
  have hd := halfGap_pos hi
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  have h14 : 1 / 4 ≤ s := by
    by_contra hlt
    rw [crossHeight, hill_windowTime_eq_zero (Or.inl (by linarith)), mul_zero, add_zero,
      Real.smoothTransition.zero_of_nonpos (x := 8 * s - 6) (by linarith), sub_zero] at h
    exact (mul_pos hd (Real.smoothTransition.pos_of_pos (by linarith))).ne' h
  have h34 : s ≤ 3 / 4 := by
    by_contra hlt
    rw [crossHeight, hill_windowTime_eq_zero (Or.inr (by linarith)), mul_zero, add_zero,
      Real.smoothTransition.zero_of_nonpos (x := 2 - 8 * s) (by linarith), zero_sub, mul_neg,
      neg_eq_zero] at h
    exact (mul_pos hd (Real.smoothTransition.pos_of_pos (by linarith))).ne' h
  rw [crossHeight, Real.smoothTransition.zero_of_nonpos (x := 2 - 8 * s) (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := 8 * s - 6) (by linarith), sub_zero, mul_zero,
    zero_add] at h
  have hh : hill (windowTime s) = 0 :=
    (mul_eq_zero.1 h).resolve_left (mul_ne_zero hζ0 (by positivity))
  rw [crossDir, windowBump_eq_one (by linarith) (by linarith), mul_one, abs_mul,
    abs_of_nonneg ha]
  exact le_mul_of_one_le_right ha (hill_eq_zero_iff.1 hh)

/-- Where the smoothing has the height `0` its direction is at least the scale. -/
theorem le_abs_smoothDir (hi : 0 < i.val) (ha : 0 ≤ a) {s : ℝ} (h : smoothHeight i s = 0) :
    a ≤ |smoothDir a s| := by
  have hd := halfGap_pos hi
  have h' := (mul_eq_zero.1 h).resolve_left hd.ne'
  have h14 : 1 / 4 ≤ s := by
    by_contra hlt
    linarith [Real.smoothTransition.pos_of_pos (show 0 < 2 - 8 * s by linarith),
      Real.smoothTransition.nonneg (8 * s - 6)]
  have h34 : s ≤ 3 / 4 := by
    by_contra hlt
    linarith [Real.smoothTransition.pos_of_pos (show 0 < 8 * s - 6 by linarith),
      Real.smoothTransition.nonneg (2 - 8 * s)]
  rw [smoothDir, windowBump_eq_one (by linarith) (by linarith), mul_one, abs_neg, abs_mul,
    abs_of_nonneg ha, abs_of_pos (smoothAbs_pos _)]
  exact le_mul_of_one_le_right ha (one_le_smoothAbs _)

end SkeinStructure.TorusLoops.Switch
