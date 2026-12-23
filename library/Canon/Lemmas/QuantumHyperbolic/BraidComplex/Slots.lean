/-
The closed braid in the suspension coordinates of the 3-sphere.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Edges
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Suspension
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Lemmas.Braid.StrandCrossing
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Stereographic

/-!
# The closed braid over the diagram

In the coordinates `suspensionPoint` of the 3-sphere the closed braid of a word lies over the
graphs of one function of the angle for each slot, at heights whose signs are those of the ends of
the edges of the diagram.  Two neighbouring graphs meet at the crossings of their slots only.

## Main definitions

* `QuantumHyperbolic.BraidComplex.colat`, `elevation`: the coordinates of a point of `ℝ³`.
* `QuantumHyperbolic.BraidComplex.slotColat`, `slotElevation`: the graphs of the slots.
* `QuantumHyperbolic.BraidComplex.edgePoint`: an edge as a curve in the 3-sphere.

## Main results

* `QuantumHyperbolic.BraidComplex.slotColat_succ_lt`: the slots are in order.
* `QuantumHyperbolic.BraidComplex.carrier_toSphere_eq`: the closed braid is the union of the
  edges.
-/

noncomputable section

open Metric Set Real
open scoped Manifold

namespace QuantumHyperbolic.BraidComplex

/-- The coordinate `c` of a point of radius `r` and height `z` in `ℝ³`. -/
def colat (r z : ℝ) : ℝ := (r ^ 2 + z ^ 2 - 1) / √((r ^ 2 + z ^ 2 + 1) ^ 2 - 4 * z ^ 2)

/-- The coordinate `h` of a point of radius `r` and height `z` in `ℝ³`. -/
def elevation (r z : ℝ) : ℝ := 2 * z / (r ^ 2 + z ^ 2 + 1)

/-- The number under the root of `colat` is positive off the unit circle of the height axis. -/
theorem colat_den_pos {r : ℝ} (hr : 0 < r) (z : ℝ) : 0 < (r ^ 2 + z ^ 2 + 1) ^ 2 - 4 * z ^ 2 := by
  nlinarith [pow_pos hr 2, sq_nonneg (r ^ 2 + z ^ 2 - 1)]

/-- The coordinate `h` is less than one in absolute value. -/
theorem abs_elevation_lt_one {r : ℝ} (hr : 0 < r) (z : ℝ) : |elevation r z| < 1 := by
  have h := pow_pos hr 2
  rw [elevation, abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith [sq_nonneg (z - 1), sq_nonneg (z + 1)]

/-- The coordinate `c` is less than one in absolute value. -/
theorem abs_colat_lt_one {r : ℝ} (hr : 0 < r) (z : ℝ) : |colat r z| < 1 := by
  have hD := colat_den_pos hr z
  rw [colat, abs_div, abs_of_pos (sqrt_pos.2 hD), div_lt_one (sqrt_pos.2 hD),
    ← sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [pow_pos hr 2])

/-- The coordinate `c` is even in the height. -/
theorem colat_neg (r z : ℝ) : colat r (-z) = colat r z := by simp [colat]

/-- The coordinate `h` is odd in the height. -/
theorem elevation_neg (r z : ℝ) : elevation r (-z) = -elevation r z := by
  simp [elevation, neg_div]

/-- A point of space off the axis in suspension coordinates. -/
theorem stereoInv_cyl {r : ℝ} (hr : 0 < r) (z θ : ℝ) :
    Knot.stereoInv (Braid.ClosedBraid.cyl (r, z) θ) =
      suspensionPoint θ (colat r z) (elevation r z) := by
  have hD := colat_den_pos hr z
  have hS : (0 : ℝ) < r ^ 2 + z ^ 2 + 1 := by positivity
  have hn : ‖Braid.ClosedBraid.cyl (r, z) θ‖ ^ 2 = r ^ 2 + z ^ 2 := by
    rw [Knot.norm_sq_eq_sum_three]
    simp [Braid.ClosedBraid.cyl]
    linear_combination r ^ 2 * cos_sq_add_sin_sq θ
  have h1 : √(1 - elevation r z ^ 2) =
      √((r ^ 2 + z ^ 2 + 1) ^ 2 - 4 * z ^ 2) / (r ^ 2 + z ^ 2 + 1) := by
    rw [show 1 - elevation r z ^ 2 = ((r ^ 2 + z ^ 2 + 1) ^ 2 - 4 * z ^ 2) /
      (r ^ 2 + z ^ 2 + 1) ^ 2 by rw [elevation]; field_simp; ring, sqrt_div hD.le,
      sqrt_sq hS.le]
  have h2 : √(1 - colat r z ^ 2) = 2 * r / √((r ^ 2 + z ^ 2 + 1) ^ 2 - 4 * z ^ 2) := by
    rw [show 1 - colat r z ^ 2 = (2 * r) ^ 2 / ((r ^ 2 + z ^ 2 + 1) ^ 2 - 4 * z ^ 2) by
      rw [colat, div_pow, sq_sqrt hD.le, one_sub_div hD.ne']; congr 1; ring, sqrt_div (sq_nonneg _),
      sqrt_sq (by linarith)]
  have hc : max (-1) (min (colat r z) 1) = colat r z := by
    have := abs_lt.1 (abs_colat_lt_one hr z)
    rw [min_eq_left this.2.le, max_eq_right this.1.le]
  have he : max (-1) (min (elevation r z) 1) = elevation r z := by
    have := abs_lt.1 (abs_elevation_lt_one hr z)
    rw [min_eq_left this.2.le, max_eq_right this.1.le]
  refine Subtype.ext ?_
  rw [Knot.stereoInv_apply, hn]
  simp only [suspensionPoint, suspensionVec, hc, he, h1, h2]
  have hsq := (sqrt_pos.2 hD).ne'
  set D := √((r ^ 2 + z ^ 2 + 1) ^ 2 - 4 * z ^ 2) with hDdef
  ext i
  fin_cases i <;> simp [Braid.ClosedBraid.cyl, colat, elevation, ← hDdef] <;> field_simp

/-- The coordinate `c` grows with `(r² + z² - 1) / r`. -/
theorem colat_lt_colat {r z r' z' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : (r ^ 2 + z ^ 2 - 1) * r' < (r' ^ 2 + z' ^ 2 - 1) * r) : colat r z < colat r' z' := by
  have hD := colat_den_pos hr z
  have hD' := colat_den_pos hr' z'
  rw [colat, colat, div_lt_div_iff₀ (sqrt_pos.2 hD) (sqrt_pos.2 hD')]
  set a := r ^ 2 + z ^ 2 - 1
  set b := r' ^ 2 + z' ^ 2 - 1
  have key : ∀ x y : ℝ, (x ^ 2 + y ^ 2 + 1) ^ 2 - 4 * y ^ 2 =
      (x ^ 2 + y ^ 2 - 1) ^ 2 + 4 * x ^ 2 := fun x y => by ring
  rw [key, key]
  set S := √(a ^ 2 + 4 * r ^ 2)
  set S' := √(b ^ 2 + 4 * r' ^ 2)
  have hS : S ^ 2 = a ^ 2 + 4 * r ^ 2 := sq_sqrt (by positivity)
  have hS' : S' ^ 2 = b ^ 2 + 4 * r' ^ 2 := sq_sqrt (by positivity)
  have hS0 : 0 < S := sqrt_pos.2 (by positivity)
  have hS0' : 0 < S' := sqrt_pos.2 (by positivity)
  by_contra hle
  rw [not_lt] at hle
  rcases le_or_gt 0 b with hb | hb
  · have h2 : (b * S) ^ 2 ≤ (a * S') ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
    have ha : 0 ≤ a := by
      by_contra ha
      nlinarith [mul_nonneg hb hS0.le, mul_neg_of_neg_of_pos (not_le.1 ha) hS0']
    have h3 : (a * r') ^ 2 < (b * r) ^ 2 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, hS, hS'] at h2
    nlinarith [h2, h3]
  · have ha : a < 0 := by
      by_contra ha
      nlinarith [mul_nonneg (not_lt.1 ha) hr'.le, mul_neg_of_neg_of_pos hb hr]
    have h2 : (-a * S') ^ 2 ≤ (-b * S) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hS0'.le) (by linarith) 2
    have h3 : (-b * r) ^ 2 < (-a * r') ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (mul_nonneg (by linarith) hr.le) two_ne_zero
    rw [mul_pow, mul_pow, hS, hS'] at h2
    nlinarith [h2, h3]

/-- Half the distance in the picture of the two points of a letter. -/
def halfGap (s : ℝ) : ℝ := |cos (π * smoothTransition s)| / 2

/-- The depth of the two points of a letter behind or in front of the picture. -/
def swing (s : ℝ) : ℝ := |sin (π * smoothTransition s)| / 2

/-- Outside the letter the points are at their slots. -/
theorem halfGap_of_not_mem {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) : halfGap s = 1 / 2 := by
  rcases hs with hs | hs
  · simp [halfGap, smoothTransition.zero_of_nonpos hs]
  · simp [halfGap, smoothTransition.one_of_one_le hs]

/-- Outside the letter the points are in the picture. -/
theorem swing_of_not_mem {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) : swing s = 0 := by
  rcases hs with hs | hs
  · simp [swing, smoothTransition.zero_of_nonpos hs]
  · simp [swing, smoothTransition.one_of_one_le hs]

/-- The half gap is between `0` and `1 / 2`. -/
theorem halfGap_mem (s : ℝ) : 0 ≤ halfGap s ∧ halfGap s ≤ 1 / 2 :=
  ⟨by unfold halfGap; positivity, by
    have := abs_cos_le_one (π * smoothTransition s)
    unfold halfGap; linarith⟩

/-- The gap and the depth are those of a half circle. -/
theorem halfGap_sq_add_swing_sq (s : ℝ) : halfGap s ^ 2 + swing s ^ 2 = 1 / 4 := by
  simp only [halfGap, swing, div_pow, sq_abs]
  linear_combination (1 / 4) * cos_sq_add_sin_sq (π * smoothTransition s)

/-- The gap is closed half way through a letter only. -/
theorem halfGap_eq_zero {s : ℝ} (hs : halfGap s = 0) : s = 1 / 2 := by
  rw [halfGap, div_eq_zero_iff, abs_eq_zero] at hs
  have hc := hs.resolve_right two_ne_zero
  refine smoothTransition_eq_half_iff.1 ?_
  rcases lt_trichotomy (smoothTransition s) (1 / 2) with h | h | h
  · refine absurd hc (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · nlinarith [pi_pos, smoothTransition.nonneg s]
    · nlinarith [pi_pos]
  · exact h
  · refine absurd hc (cos_neg_of_pi_div_two_lt_of_lt ?_ ?_).ne
    · nlinarith [pi_pos]
    · nlinarith [pi_pos, smoothTransition.le_one s]

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The move of a slot away from its integral place during a letter. -/
def gapShift (c : Fin w.length) (m : ℕ) (s : ℝ) : ℝ :=
  if gen w c = m then halfGap s - 1 / 2 else if gen w c + 1 = m then 1 / 2 - halfGap s else 0

/-- The depth of a slot during a letter. -/
def depthShift (c : Fin w.length) (m : ℕ) (s : ℝ) : ℝ :=
  if gen w c = m ∨ gen w c + 1 = m then swing s else 0

/-- The level in `[0, L)` of a time. -/
def level (τ : ℝ) : ℝ := w.length * Int.fract (τ / w.length)

/-- The radius of the point in the slot `m` at the time `τ`. -/
def slotRadius (m : ℕ) (τ : ℝ) : ℝ := (n : ℝ) - m + ∑ c, gapShift w c m (level w τ - c.val)

/-- The distance from the picture of the point in the slot `m` at the time `τ`. -/
def slotDepth (m : ℕ) (τ : ℝ) : ℝ := ∑ c, depthShift w c m (level w τ - c.val)

/-- The coordinate `c` of the point in the slot `m`. -/
def slotColat (m : ℕ) (τ : ℝ) : ℝ := colat (slotRadius w m τ) (slotDepth w m τ)

/-- The absolute value of the coordinate `h` of the point in the slot `m`. -/
def slotElevation (m : ℕ) (τ : ℝ) : ℝ := elevation (slotRadius w m τ) (slotDepth w m τ)

/-- The sign of an end: `1` over, `-1` under. -/
def endSign (h : End w) : ℝ := if isOver w h then 1 else -1

/-- The time of the middle of the crossing where an edge starts. -/
def startTime (e : Edge w) : ℝ := e.1.val + 1 / 2

/-- The height along an edge. -/
def edgeElevation (e : Edge w) (τ : ℝ) : ℝ :=
  (if τ ≤ e.1.val + 1 then endSign w (source w e) else endSign w (target w e)) *
    slotElevation w (slot w (source w e)) τ

/-- The angle of a time. -/
def timeAngle (τ : ℝ) : ℝ := 2 * π * τ / w.length

/-- An edge as a curve in the 3-sphere, with the parameter in `[0, 1]`. -/
def edgePoint (e : Edge w) (s : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  let τ := startTime w e + s * offset w e
  suspensionPoint (timeAngle w τ) (slotColat w (slot w (source w e)) τ) (edgeElevation w e τ)

variable {w}

/-- The level is the time modulo the length. -/
theorem level_eq (hw : 0 < w.length) {τ : ℝ} (k : ℤ) (h0 : 0 ≤ τ - k * w.length)
    (h1 : τ - k * w.length < w.length) : level w τ = τ - k * w.length := by
  have hl : (0 : ℝ) < w.length := by exact_mod_cast hw
  have hf : Int.fract (τ / w.length) = τ / w.length - k := by
    rw [Int.fract_eq_iff]
    refine ⟨?_, ?_, k, by ring⟩
    · rw [sub_nonneg, le_div_iff₀ hl]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hl]; linarith
  rw [level, hf, mul_sub, mul_div_cancel₀ _ hl.ne', mul_comm]

/-- A sum over the letters of shifts sees, during a letter, that letter only. -/
theorem sum_shift (F : Fin w.length → ℝ → ℝ) (hF : ∀ c s, s ≤ 0 ∨ 1 ≤ s → F c s = 0)
    (c : Fin w.length) (k : ℤ) {τ : ℝ} (h0 : (c.val : ℝ) ≤ τ - k * w.length)
    (h1 : τ - k * w.length ≤ c.val + 1) :
    ∑ c', F c' (level w τ - c'.val) = F c (τ - k * w.length - c.val) := by
  have hlast : (c.val : ℝ) + 1 ≤ w.length := by exact_mod_cast c.isLt
  rcases lt_or_ge (τ - k * w.length) w.length with hlt | hge
  · rw [level_eq c.pos k (by linarith [(Nat.cast_nonneg c.val : (0 : ℝ) ≤ c.val)]) hlt]
    refine Finset.sum_eq_single c (fun c' _ hne => hF c' _ ?_) (fun h => absurd (Finset.mem_univ c) h)
    rcases Nat.lt_or_lt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact Or.inr (by have : (c'.val : ℝ) + 1 ≤ c.val := by exact_mod_cast h
                       linarith)
    · exact Or.inl (by have : (c.val : ℝ) + 1 ≤ c'.val := by exact_mod_cast h
                       linarith)
  · rw [level_eq c.pos (k + 1) (by push_cast; linarith) (by push_cast; linarith),
      hF c _ (Or.inr (by linarith))]
    refine Finset.sum_eq_zero fun c' _ => hF c' _ (Or.inl ?_)
    push_cast
    linarith [(Nat.cast_nonneg c'.val : (0 : ℝ) ≤ c'.val)]

/-- A gap shift vanishes outside its letter. -/
theorem gapShift_of_not_mem (c : Fin w.length) (m : ℕ) {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) :
    gapShift w c m s = 0 := by
  simp [gapShift, halfGap_of_not_mem hs]

/-- A depth shift vanishes outside its letter. -/
theorem depthShift_of_not_mem (c : Fin w.length) (m : ℕ) {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) :
    depthShift w c m s = 0 := by
  simp [depthShift, swing_of_not_mem hs]

/-- The radius in a slot during a letter. -/
theorem slotRadius_eq (m : ℕ) (c : Fin w.length) (k : ℤ) {τ : ℝ}
    (h0 : (c.val : ℝ) ≤ τ - k * w.length) (h1 : τ - k * w.length ≤ c.val + 1) :
    slotRadius w m τ = (n : ℝ) - m + gapShift w c m (τ - k * w.length - c.val) :=
  congrArg _ (sum_shift (fun c' => gapShift w c' m) (fun c' _ h => gapShift_of_not_mem c' m h) c k
    h0 h1)

/-- The depth in a slot during a letter. -/
theorem slotDepth_eq (m : ℕ) (c : Fin w.length) (k : ℤ) {τ : ℝ}
    (h0 : (c.val : ℝ) ≤ τ - k * w.length) (h1 : τ - k * w.length ≤ c.val + 1) :
    slotDepth w m τ = depthShift w c m (τ - k * w.length - c.val) :=
  sum_shift (fun c' => depthShift w c' m) (fun c' _ h => depthShift_of_not_mem c' m h) c k h0 h1

/-- Every time is in a letter. -/
theorem exists_letter (hw : 0 < w.length) (τ : ℝ) : ∃ (c : Fin w.length) (k : ℤ),
    (c.val : ℝ) ≤ τ - k * w.length ∧ τ - k * w.length < c.val + 1 := by
  have hl : (0 : ℝ) < w.length := by exact_mod_cast hw
  set k := ⌊τ / w.length⌋
  have hk0 : 0 ≤ τ - k * w.length := by
    have := Int.floor_le (τ / w.length)
    rw [le_div_iff₀ hl] at this
    linarith
  have hk1 : τ - k * w.length < w.length := by
    have := Int.lt_floor_add_one (τ / w.length)
    rw [div_lt_iff₀ hl] at this
    linarith
  exact ⟨⟨⌊τ - k * w.length⌋₊, (Nat.floor_lt hk0).2 hk1⟩, k, Nat.floor_le hk0,
    Nat.lt_floor_add_one _⟩

/-- The functions of a slot have period the length. -/
theorem level_add_length (τ : ℝ) (k : ℤ) : level w (τ + k * w.length) = level w τ := by
  rcases w.length.eq_zero_or_pos with h | h
  · simp [level, h]
  · have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [level, level, add_div, mul_div_cancel_right₀ _ hl, Int.fract_add_intCast]

/-- A sum of shifts is continuous. -/
theorem continuous_sum_shift (F : Fin w.length → ℝ → ℝ) (hc : ∀ c, Continuous (F c))
    (hF : ∀ c s, s ≤ 0 ∨ 1 ≤ s → F c s = 0) :
    Continuous fun τ : ℝ => ∑ c, F c (level w τ - c.val) := by
  have h : Continuous ((fun x : ℝ => ∑ c, F c (w.length * x - c.val)) ∘ Int.fract) := by
    refine ContinuousOn.comp_fract'' (Continuous.continuousOn ?_) ?_
    · exact continuous_finsetSum _ fun c _ => (hc c).comp (by fun_prop)
    · refine Finset.sum_congr rfl fun c _ => ?_
      have : (c.val : ℝ) + 1 ≤ w.length := by exact_mod_cast c.isLt
      rw [hF c _ (Or.inl (by simp)), hF c _ (Or.inr (by simp; linarith))]
  exact h.comp (continuous_id.div_const _)

/-- The gap shifts are continuous. -/
theorem continuous_gapShift (c : Fin w.length) (m : ℕ) : Continuous (gapShift w c m) := by
  unfold gapShift halfGap
  have := smoothTransition.continuous
  split_ifs <;> fun_prop

/-- The depth shifts are continuous. -/
theorem continuous_depthShift (c : Fin w.length) (m : ℕ) : Continuous (depthShift w c m) := by
  unfold depthShift swing
  have := smoothTransition.continuous
  split_ifs <;> fun_prop

/-- The radius in a slot is positive. -/
theorem slotRadius_pos {m : ℕ} (hm : m < n) (τ : ℝ) : 1 / 2 ≤ slotRadius w m τ := by
  have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  rcases w.length.eq_zero_or_pos with hw | hw
  · have : IsEmpty (Fin w.length) := by rw [hw]; exact Fin.isEmpty'
    rw [slotRadius, Finset.univ_eq_empty, Finset.sum_empty]
    linarith
  · obtain ⟨c, k, h0, h1⟩ := exists_letter hw τ
    have hg := halfGap_mem (τ - k * w.length - c.val)
    rw [slotRadius_eq m c k h0 h1.le, gapShift]
    split_ifs <;> linarith

/-- The radius in a slot is continuous. -/
theorem continuous_slotRadius (m : ℕ) : Continuous (slotRadius w m) :=
  continuous_const.add (continuous_sum_shift _ (fun c => continuous_gapShift c m)
    fun c _ h => gapShift_of_not_mem c m h)

/-- The depth in a slot is continuous. -/
theorem continuous_slotDepth (m : ℕ) : Continuous (slotDepth w m) :=
  continuous_sum_shift _ (fun c => continuous_depthShift c m)
    fun c _ h => depthShift_of_not_mem c m h

/-- The graph of a slot is continuous. -/
theorem continuous_slotColat {m : ℕ} (hm : m < n) : Continuous (slotColat w m) := by
  have hr := continuous_slotRadius (w := w) m
  have hz := continuous_slotDepth (w := w) m
  refine Continuous.div (by fun_prop) (by fun_prop) fun τ => ?_
  exact (sqrt_pos.2 (colat_den_pos (by linarith [slotRadius_pos (w := w) hm τ]) _)).ne'

/-- The elevation in a slot is continuous. -/
theorem continuous_slotElevation (m : ℕ) : Continuous (slotElevation w m) := by
  have hr := continuous_slotRadius (w := w) m
  have hz := continuous_slotDepth (w := w) m
  exact Continuous.div (by fun_prop) (by fun_prop) fun τ => by positivity

/-- **The slots are in order.** A graph lies under the one outside it, and meets it only half way
through a letter of the two slots. -/
theorem slotColat_succ_lt {m : ℕ} (hm : m + 1 < n) {τ : ℝ}
    (h : ∀ c : Fin w.length, gen w c = m → ∀ k : ℤ, τ - k * w.length ≠ c.val + 1 / 2) :
    slotColat w (m + 1) τ < slotColat w m τ := by
  have hm' : (m : ℝ) + 2 ≤ n := by exact_mod_cast hm
  refine colat_lt_colat (by linarith [slotRadius_pos (w := w) hm τ])
    (by linarith [slotRadius_pos (w := w) (by omega : m < n) τ]) ?_
  rcases w.length.eq_zero_or_pos with hw | hw
  · have : IsEmpty (Fin w.length) := by rw [hw]; exact Fin.isEmpty'
    simp only [slotRadius, slotDepth, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    push_cast
    nlinarith
  · obtain ⟨c, k, h0, h1⟩ := exists_letter hw τ
    rw [slotRadius_eq m c k h0 h1.le, slotRadius_eq (m + 1) c k h0 h1.le,
      slotDepth_eq m c k h0 h1.le, slotDepth_eq (m + 1) c k h0 h1.le]
    set s := τ - k * w.length - c.val with hs
    obtain ⟨g0, g1⟩ := halfGap_mem s
    have hsq := halfGap_sq_add_swing_sq s
    have hg : gen w c = m → 0 < halfGap s := fun e =>
      lt_of_le_of_ne g0 fun e0 => h c e k (by linarith [halfGap_eq_zero e0.symm])
    simp only [gapShift, depthShift]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> push_cast <;>
      first
        | omega
        | nlinarith
        | (have := hg (by omega); nlinarith)

/-- At a crossing its two slots are at one place. -/
theorem slotColat_crossing (c : Fin w.length) (k : ℤ) :
    slotColat w (gen w c + 1) (c.val + 1 / 2 + k * w.length) =
      slotColat w (gen w c) (c.val + 1 / 2 + k * w.length) := by
  have h0 : (c.val : ℝ) ≤ c.val + 1 / 2 + k * w.length - k * w.length := by linarith
  have h1 : (c.val : ℝ) + 1 / 2 + k * w.length - k * w.length ≤ c.val + 1 := by linarith
  have hs : (c.val : ℝ) + 1 / 2 + k * w.length - k * w.length - c.val = 1 / 2 := by ring
  have hg : halfGap (1 / 2) = 0 := by
    rw [halfGap, smoothTransition_half, mul_one_div, cos_pi_div_two, abs_zero, zero_div]
  simp only [slotColat]
  rw [slotRadius_eq _ c k h0 h1, slotRadius_eq _ c k h0 h1, slotDepth_eq _ c k h0 h1,
    slotDepth_eq _ c k h0 h1, hs]
  simp only [gapShift, depthShift, hg]
  rw [if_neg (by omega), if_pos trivial, if_pos (Or.inr trivial), if_pos trivial,
    if_pos (Or.inl trivial)]
  push_cast
  ring_nf

/-- A number of steps after a letter is the later letter, up to turns. -/
theorem later_time (c : Fin w.length) (k : ℕ) :
    ∃ j : ℤ, ((later w c k).val : ℝ) = c.val + k - j * w.length := by
  refine ⟨((c.val + k) / w.length : ℕ), ?_⟩
  have := Nat.mod_add_div (c.val + k) w.length
  have h : (((c.val + k) % w.length : ℕ) : ℝ) + w.length * ((c.val + k) / w.length : ℕ) =
      c.val + k := by exact_mod_cast this
  rw [Int.cast_natCast]
  show (((c.val + k) % w.length : ℕ) : ℝ) = _
  linarith

/-- The angles of two times that differ by turns give one point. -/
theorem suspensionPoint_timeAngle_add (τ c h : ℝ) (j : ℤ) :
    suspensionPoint (timeAngle w (τ + j * w.length)) c h =
      suspensionPoint (timeAngle w τ) c h := by
  rcases w.length.eq_zero_or_pos with h0 | h0
  · simp [timeAngle, h0]
  · have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    have : timeAngle w (τ + j * w.length) = timeAngle w τ + j * (2 * π) := by
      unfold timeAngle; field_simp
    refine Subtype.ext ?_
    simp [suspensionPoint, suspensionVec, this, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The graphs have period the length. -/
theorem slotColat_add_length (m : ℕ) (τ : ℝ) (j : ℤ) :
    slotColat w m (τ + j * w.length) = slotColat w m τ := by
  simp [slotColat, slotRadius, slotDepth, level_add_length]

/-- The elevations have period the length. -/
theorem slotElevation_add_length (m : ℕ) (τ : ℝ) (j : ℤ) :
    slotElevation w m (τ + j * w.length) = slotElevation w m τ := by
  simp [slotElevation, slotRadius, slotDepth, level_add_length]

/-- The half width and depth from the half turn before and after its middle. -/
theorem halfGap_eq (s : ℝ) :
    halfGap s = (if 1 / 2 < s then -1 else 1) * cos (π * smoothTransition s) / 2 ∧
      swing s = sin (π * smoothTransition s) / 2 := by
  have hn := smoothTransition.nonneg s
  have hl := smoothTransition.le_one s
  constructor
  · rw [halfGap]
    split_ifs with h
    · rw [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le ?_ ?_), neg_one_mul]
      · have := smoothTransition_half ▸ smoothTransition.monotone h.le
        nlinarith [pi_pos]
      · nlinarith [pi_pos]
    · rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩), one_mul]
      · nlinarith [pi_pos]
      · have := smoothTransition_half ▸ smoothTransition.monotone (not_lt.1 h)
        nlinarith [pi_pos]
  · rw [swing, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [pi_pos]))]

/-- **An end in its half of a letter** is where the half turn of the letter has the point. -/
theorem stereoInv_halfTurn_end (h : End w) {k : Fin n}
    (hk : k.val = gen w h.1 + (xor h.2.1 h.2.2).toNat) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hs : if h.2.1 then 1 / 2 ≤ s else s ≤ 1 / 2) (θ : ℝ) (j : ℤ) :
    Knot.stereoInv (Braid.ClosedBraid.cyl
      (Braid.ClosedBraid.pagePos n (Braid.halfTurn (w.get h.1) k s)) θ) =
    suspensionPoint θ (slotColat w (slot w h) (h.1.val + s + j * w.length))
      (endSign w h * slotElevation w (slot w h) (h.1.val + s + j * w.length)) := by
  rw [slotColat_add_length, slotElevation_add_length]
  have e0 : (h.1.val : ℝ) + s - ((0 : ℤ) : ℝ) * w.length - h.1.val = s := by simp
  have hb0 : (h.1.val : ℝ) ≤ h.1.val + s - ((0 : ℤ) : ℝ) * w.length := by simp [h0]
  have hb1 : (h.1.val : ℝ) + s - ((0 : ℤ) : ℝ) * w.length ≤ h.1.val + 1 := by simp [h1]
  have hr := slotRadius_eq (w := w) (slot w h) h.1 0 hb0 hb1
  have hz := slotDepth_eq (w := w) (slot w h) h.1 0 hb0 hb1
  rw [e0] at hr hz
  have hpos : 0 < slotRadius w (slot w h) (h.1.val + s) := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (slotRadius_pos ?_ _)
    have := gen_succ_lt h.1
    rcases h with ⟨c, o, i⟩
    cases i <;> simp [slot] at * <;> omega
  obtain ⟨hgap, hsw⟩ := halfGap_eq s
  rcases h with ⟨c, o, i⟩
  have key : Braid.ClosedBraid.pagePos n (Braid.halfTurn (w.get c) k s) =
      (slotRadius w (slot w (c, o, i)) (c.val + s),
        endSign w (c, o, i) * slotDepth w (slot w (c, o, i)) (c.val + s)) := by
    rw [hr, hz, Braid.ClosedBraid.pagePos]
    rcases eq_or_ne s (1 / 2) with rfl | hne
    · have hc : cos (π * smoothTransition (1 / 2)) = 0 := by
        rw [smoothTransition_half, mul_one_div, cos_pi_div_two]
      have hn : sin (π * smoothTransition (1 / 2)) = 1 := by
        rw [smoothTransition_half, mul_one_div, sin_pi_div_two]
      cases o <;> cases i <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, Bool.toNat_true,
          Bool.toNat_false, add_zero] at hk <;>
        first
          | rw [Braid.halfTurn_left_re_eq _ hk, Braid.halfTurn_left_im _ hk]
          | rw [Braid.halfTurn_right_re_eq _ hk, Braid.halfTurn_right_im _ hk]
      all_goals
        simp only [gapShift, depthShift, halfGap, swing, Braid.crossBump, hc, hn]
        simp [slot, endSign, isOver, gen, sgn]
        rcases (w.get c).2 with _ | _ <;> simp <;> ring
    cases o <;> cases i <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, Bool.toNat_true,
        Bool.toNat_false, add_zero, Bool.false_eq_true, if_false, if_true] at hk hs <;>
      first
        | rw [Braid.halfTurn_left_re_eq _ hk, Braid.halfTurn_left_im _ hk]
        | rw [Braid.halfTurn_right_re_eq _ hk, Braid.halfTurn_right_im _ hk]
    all_goals
      first
        | rw [if_pos (lt_of_le_of_ne hs (Ne.symm hne))] at hgap
        | rw [if_neg (not_lt.2 hs)] at hgap
      simp [slot, gapShift, depthShift, Braid.crossBump, endSign, isOver, gen, sgn, hgap, hsw]
      rcases (w.get c).2 with _ | _ <;> simp <;> ring
  rw [key, stereoInv_cyl hpos]
  simp only [endSign, slotColat, slotElevation]
  split_ifs <;> simp [colat_neg, elevation_neg]

/-- **A slot away from a letter** has its point in the picture. -/
theorem stereoInv_halfTurn_stay (c : Fin w.length) {k : Fin n} (hk : ¬ MeetsSlot w c k) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (θ : ℝ) :
    Knot.stereoInv (Braid.ClosedBraid.cyl
      (Braid.ClosedBraid.pagePos n (Braid.halfTurn (w.get c) k s)) θ) =
      suspensionPoint θ (slotColat w k (c.val + s)) 0 ∧ slotElevation w k (c.val + s) = 0 := by
  obtain ⟨hk0, hk1⟩ := not_or.1 hk
  have hb0 : (c.val : ℝ) ≤ c.val + s - ((0 : ℤ) : ℝ) * w.length := by simp [h0]
  have hb1 : (c.val : ℝ) + s - ((0 : ℤ) : ℝ) * w.length ≤ c.val + 1 := by simp [h1]
  have hr : slotRadius w k (c.val + s) = (n : ℝ) - k.val := by
    rw [slotRadius_eq _ c 0 hb0 hb1, gapShift, if_neg hk0, if_neg hk1, add_zero]
  have hz : slotDepth w k (c.val + s) = 0 := by
    rw [slotDepth_eq _ c 0 hb0 hb1, depthShift, if_neg (not_or.2 ⟨hk0, hk1⟩)]
  have he : slotElevation w k (c.val + s) = 0 := by simp [slotElevation, hz, elevation]
  refine ⟨?_, he⟩
  have hp : (0 : ℝ) < (n : ℝ) - k.val := by
    have : (k.val : ℝ) < n := by exact_mod_cast k.isLt
    linarith
  rw [Braid.halfTurn_other _ (fun h => hk0 h.symm) (fun h => hk1 h.symm),
    Braid.ClosedBraid.pagePos_natCast, stereoInv_cyl hp]
  simp [slotColat, hr, hz, elevation]

/-- The sign of an edge is that of its last end at the times of that end. -/
theorem edgeElevation_of_ge (e : Edge w) {τ : ℝ} (h : (e.1.val : ℝ) + offset w e ≤ τ) :
    edgeElevation w e τ = endSign w (target w e) * slotElevation w (slot w (source w e)) τ := by
  unfold edgeElevation
  split_ifs with h'
  · have hd : (1 : ℝ) ≤ offset w e := by exact_mod_cast one_le_offset w e
    obtain rfl : τ = e.1.val + 1 := le_antisymm h' (by linarith)
    have : slotDepth w (slot w (source w e)) (e.1.val + 1) = 0 := by
      rw [slotDepth_eq _ e.1 0 (by simp) (by simp),
        depthShift_of_not_mem _ _ (Or.inr (by simp))]
    simp [slotElevation, this, elevation]
  · rfl

/-- An edge is in the open band around the sphere of the diagram. -/
theorem abs_edgeElevation_lt_one (e : Edge w) (τ : ℝ) : |edgeElevation w e τ| < 1 := by
  have hm : slot w (source w e) < n := by
    have := gen_succ_lt e.1
    rcases e with ⟨c, i⟩
    cases i <;> simp [slot, source] at * <;> omega
  have h := abs_elevation_lt_one (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (slotRadius_pos (w := w) hm τ)) (slotDepth w (slot w (source w e)) τ)
  rw [edgeElevation, abs_mul]
  split_ifs <;> simp only [endSign] <;> split_ifs <;> simpa [slotElevation] using h

/-- The height along an edge is continuous: it is zero where the sign changes. -/
theorem continuous_edgeElevation (e : Edge w) : Continuous (edgeElevation w e) := by
  have hc := continuous_slotElevation (w := w) (slot w (source w e))
  have h0 : slotElevation w (slot w (source w e)) (e.1.val + 1) = 0 := by
    rw [slotElevation, slotDepth_eq _ e.1 0 (by simp) (by simp),
      depthShift_of_not_mem _ _ (Or.inr (by simp))]
    simp [elevation]
  have : edgeElevation w e = fun τ : ℝ => if τ ≤ e.1.val + 1
      then endSign w (source w e) * slotElevation w (slot w (source w e)) τ
      else endSign w (target w e) * slotElevation w (slot w (source w e)) τ := by
    funext τ
    unfold edgeElevation
    split_ifs <;> rfl
  rw [this]
  exact continuous_if_le continuous_id continuous_const (continuous_const.mul hc).continuousOn
    (continuous_const.mul hc).continuousOn fun τ hτ => by simp [show τ = _ from hτ, h0]

/-- **The edge over a time.** -/
theorem exists_edge_time {m : ℕ} (hm : ∃ c, MeetsSlot w c m) (τ : ℝ) :
    ∃ e : Edge w, slot w (source w e) = m ∧
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ j : ℤ, startTime w e + s * offset w e = τ + j * w.length := by
  obtain ⟨c, k, h0, h1⟩ := exists_letter (hm.choose.pos) (τ - 1 / 2)
  obtain ⟨e, ⟨hem, i, hi, hile, hic⟩, -⟩ := existsUnique_passing w (later w c 1) hm
  obtain ⟨j₁, hj₁⟩ := later_time (w := w) c 1
  obtain ⟨j₂, hj₂⟩ := later_time (w := w) e.1 i
  rw [hic, hj₁] at hj₂
  have hd : (0 : ℝ) < offset w e := by exact_mod_cast one_le_offset w e
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi2 : (i : ℝ) ≤ offset w e := by exact_mod_cast hile
  refine ⟨e, hem, ((i : ℝ) - 1 + (τ - 1 / 2 - k * w.length - c.val)) / offset w e,
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, j₂ - j₁ - k, ?_⟩
  rw [div_mul_cancel₀ _ hd.ne', startTime]
  push_cast at hj₂ ⊢
  linarith

/-- The point of an edge at one of its times, read at any time that differs by turns. -/
theorem edgePoint_eq (e : Edge w) {s τ : ℝ} (j : ℤ)
    (h : startTime w e + s * offset w e = τ + j * w.length) :
    edgePoint w e s = suspensionPoint (timeAngle w τ) (slotColat w (slot w (source w e)) τ)
      (edgeElevation w e (startTime w e + s * offset w e)) := by
  simp only [edgePoint, h, suspensionPoint_timeAngle_add, slotColat_add_length]

/-- **The closed braid is the union of the edges.** -/
theorem carrier_toSphere_eq (hmet : ∀ m : Fin n, ∃ c, MeetsSlot w c m.val) {μ : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) μ} (hK : Braid.IsClosedBraid w K) :
    K.toSphere.carrier = ⋃ e : Edge w, edgePoint w e '' Icc 0 1 := by
  obtain ⟨f, hf, hL⟩ := hK
  rw [Knot.Link.carrier_toSphere, Braid.ClosedBraid.carrier_eq_of_strands _ _
    (fun k θ => Braid.ClosedBraid.strandPos_add_two_pi w k θ) hf K hL]
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨_, ⟨k₀, θ, rfl⟩, rfl⟩
    have hw : 0 < w.length := (hmet k₀).choose.pos
    have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    have hpi := two_pi_pos.ne'
    obtain ⟨c, i, h0, h1⟩ := exists_letter hw (w.length * (θ / (2 * π)))
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = w.length * (θ / (2 * π)) - i * w.length - c.val := ⟨_, rfl⟩
    have hlev := level_eq hw i (τ := w.length * (θ / (2 * π)))
      (by linarith [(Nat.cast_nonneg c.val : (0 : ℝ) ≤ c.val)])
      (by linarith [show (c.val : ℝ) + 1 ≤ w.length by exact_mod_cast c.isLt])
    rw [level, mul_div_cancel_left₀ _ hl] at hlev
    have hθ : θ = timeAngle w (c.val + s + i * w.length) := by
      rw [hs, timeAngle]; field_simp; ring
    have hfr : (w.length : ℝ) * Int.fract (θ / (2 * π)) = c.val + s := by rw [hlev, hs]; ring
    rw [Braid.ClosedBraid.strandPos, hfr, Braid.strand_eq_halfTurn w _ c (by linarith) (by linarith),
      add_sub_cancel_left]
    set k := Braid.strandPerm (w.take c) _
    have e1 : ∀ y z, suspensionPoint θ y z = suspensionPoint (timeAngle w (c.val + s)) y z :=
      fun y z => by rw [hθ, suspensionPoint_timeAngle_add]
    by_cases hmk : MeetsSlot w c k
    · obtain ⟨b, hb⟩ : ∃ b : Bool, k.val = gen w c + b.toNat := by
        rcases hmk with e | e
        · exact ⟨false, by simp [e]⟩
        · exact ⟨true, by simp [e]⟩
      rcases le_or_gt s (1 / 2) with hs2 | hs2
      · obtain ⟨e, he, -⟩ := existsUnique_target_eq w (c, false, b) rfl
        obtain ⟨j, hj⟩ := later_time (w := w) e.1 (offset w e)
        have hc : ((later w e.1 (offset w e)).val : ℝ) = c.val := by rw [← target_fst, he]
        have hd : (1 : ℝ) ≤ offset w e := by exact_mod_cast one_le_offset w e
        rw [stereoInv_halfTurn_end (c, false, b) (by simpa using hb) (by linarith) (by linarith)
          (by simpa using hs2) θ 0, e1]
        refine ⟨e, (offset w e - 1 / 2 + s) / offset w e,
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
        have ht : startTime w e + (offset w e - 1 / 2 + s) / offset w e * offset w e =
            c.val + s + j * w.length := by
          rw [div_mul_cancel₀ _ (by linarith), startTime, ← hc, hj]; ring
        rw [edgePoint_eq e j ht, edgeElevation_of_ge e (by rw [ht, ← hc, hj]; linarith), ht,
          slotElevation_add_length, ← slot_target, he]
        simp
      · rw [stereoInv_halfTurn_end (c, true, !b) (by simpa using hb) (by linarith) (by linarith)
          (by simpa using hs2.le) θ 0, e1]
        have hd : (1 : ℝ) ≤ offset w (c, !b) := by exact_mod_cast one_le_offset w (c, !b)
        refine ⟨(c, !b), (s - 1 / 2) / offset w (c, !b),
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
        have ht : startTime w (c, !b) + (s - 1 / 2) / offset w (c, !b) * offset w (c, !b) =
            c.val + s + ((0 : ℤ) : ℝ) * w.length := by
          rw [div_mul_cancel₀ _ (by linarith), startTime]; simp
        rw [edgePoint_eq _ 0 ht, edgeElevation, if_pos (by rw [ht]; simp; linarith), ht,
          slotElevation_add_length]
        simp [source]
    · obtain ⟨hp, he0⟩ := stereoInv_halfTurn_stay c hmk (s := s) (by linarith) (by linarith) θ
      obtain ⟨e, hem, t, ht, j, hj⟩ := exists_edge_time (hmet k) (c.val + s)
      refine ⟨e, t, ht, ?_⟩
      rw [hp, e1, edgePoint_eq e j hj, edgeElevation, hem, hj, slotElevation_add_length, he0,
        mul_zero]
  · rintro ⟨e, t, ⟨ht0, ht1⟩, rfl⟩
    have key : ∀ (c : Fin w.length) (k : Fin n) (s : ℝ), 0 ≤ s → s ≤ 1 → ∃ a,
        (∃ k₀ θ, a = Braid.ClosedBraid.cyl (Braid.ClosedBraid.strandPos w k₀ θ) θ) ∧
        Knot.stereoInv a = Knot.stereoInv (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n
          (Braid.halfTurn (w.get c) k s)) (timeAngle w (c.val + s))) := fun c k s h0 h1 => by
      refine ⟨_, ⟨(Braid.strandPerm (w.take c)).symm k, timeAngle w (c.val + s), rfl⟩, ?_⟩
      congr 2
      have hl : (w.length : ℝ) ≠ 0 := by exact_mod_cast c.pos.ne'
      have hc : (c.val : ℝ) + 1 ≤ w.length := by exact_mod_cast c.isLt
      rcases (show (c.val : ℝ) + s ≤ w.length by linarith).eq_or_lt with heq | hlt
      · have e2 : timeAngle w (c.val + s) = 0 + 2 * π := by
          rw [timeAngle, heq]; field_simp; ring
        have e3 : c.val + 1 = w.length := by
          have : (c.val : ℝ) + 1 = w.length := by linarith
          exact_mod_cast this
        rw [e2, Braid.ClosedBraid.strandPos_add_two_pi, Braid.ClosedBraid.strandPos_zero,
          show s = 1 by linarith, Braid.halfTurn_of_one_le _ _ le_rfl,
          Braid.ClosedBraid.pagePos_natCast]
        have e4 := Braid.strandPerm_take_succ w c ((Braid.strandPerm (w.take c)).symm k)
        rw [Equiv.apply_symm_apply, e3, List.take_length] at e4
        rw [e4]
      · rw [Braid.ClosedBraid.strandPos_of_mem_Ico _ _ (by unfold timeAngle; positivity)
          (by rw [timeAngle, div_lt_iff₀ (lt_of_le_of_lt (by positivity) hlt)]
              nlinarith [pi_pos]),
          show (w.length : ℝ) * (timeAngle w (c.val + s) / (2 * π)) = c.val + s by
            unfold timeAngle; field_simp,
          Braid.strand_eq_halfTurn w _ c (by linarith) (by linarith), Equiv.apply_symm_apply,
          add_sub_cancel_left]
    have hd : (1 : ℝ) ≤ offset w e := by exact_mod_cast one_le_offset w e
    have hlt : slot w (source w e) < n := by
      have := gen_succ_lt e.1
      rcases e with ⟨c, i⟩
      cases i <;> simp [slot, source] at * <;> omega
    set τ := startTime w e + t * offset w e with hτ
    have hτ0 : (e.1.val : ℝ) + 1 / 2 ≤ τ := by
      rw [hτ, startTime]; nlinarith
    have hτ1 : τ ≤ e.1.val + 1 / 2 + offset w e := by
      rw [hτ, startTime]; nlinarith
    rcases le_or_gt τ (e.1.val + 1) with hA | hA
    · have hb : gen w e.1 + (xor true e.2).toNat < n := by
        have := gen_succ_lt e.1
        cases e.2 <;> simp <;> omega
      obtain ⟨a, ha, hax⟩ := key e.1 ⟨_, hb⟩ (τ - e.1.val) (by linarith) (by linarith)
      refine ⟨a, ha, ?_⟩
      have hend := fun θ => stereoInv_halfTurn_end (source w e) (k := ⟨_, hb⟩) rfl
        (s := τ - e.1.val) (by linarith) (by linarith) (by simp [source]; linarith) θ 0
      simp only [source] at hend
      rw [hax, hend, edgePoint_eq e 0 (τ := τ) (by simp [hτ]), ← hτ,
        edgeElevation, if_pos hA]
      simp [source]
    rcases le_or_gt ((e.1.val : ℝ) + offset w e) τ with hB | hB
    · obtain ⟨j, hj⟩ := later_time (w := w) e.1 (offset w e)
      rw [← target_fst] at hj
      have hb : gen w (target w e).1 + (xor false (target w e).2.2).toNat < n := by
        have := gen_succ_lt (target w e).1
        cases (target w e).2.2 <;> simp <;> omega
      obtain ⟨a, ha, hax⟩ := key (target w e).1 ⟨_, hb⟩ (τ - e.1.val - offset w e) (by linarith)
        (by linarith)
      refine ⟨a, ha, ?_⟩
      rw [hax, stereoInv_halfTurn_end (target w e) (by simp) (by linarith) (by linarith)
        (by simp; linarith) _ 0, slot_target,
        edgePoint_eq e j (τ := τ - j * w.length) (by rw [← hτ]; ring), ← hτ,
        edgeElevation_of_ge e hB, ← slotElevation_add_length _ τ (-j)]
      rw [show ((target w e).1.val : ℝ) + (τ - e.1.val - offset w e) = τ - j * w.length by
        rw [hj]; ring]
      simp [sub_eq_add_neg]
    · obtain ⟨c, i, h0, h1⟩ := exists_letter e.1.pos τ
      set d : ℕ := ⌊τ - e.1.val⌋₊ with hddef
      have hd0 : 1 ≤ d := Nat.le_floor (by push_cast; linarith)
      have hd1 : d < offset w e := (Nat.floor_lt (by linarith)).2 (by linarith)
      obtain ⟨j, hj⟩ := later_time (w := w) e.1 d
      have hf0 : (d : ℝ) ≤ τ - e.1.val := Nat.floor_le (by linarith)
      have hf1 : τ - e.1.val < d + 1 := Nat.lt_floor_add_one _
      obtain ⟨a, ha, hax⟩ := key (later w e.1 d) ⟨_, hlt⟩ (τ - e.1.val - d) (by linarith)
        (by linarith)
      refine ⟨a, ha, ?_⟩
      obtain ⟨hp, he0⟩ := stereoInv_halfTurn_stay (later w e.1 d) (k := ⟨_, hlt⟩)
        (not_meetsSlot_of_lt w e hd0 hd1) (s := τ - e.1.val - d) (by linarith) (by linarith)
        (timeAngle w ((later w e.1 d).val + (τ - e.1.val - d)))
      have ht : (later w e.1 d).val + (τ - e.1.val - d) = τ + ((-j : ℤ) : ℝ) * w.length := by
        rw [hj]; push_cast; ring
      rw [hax, hp, edgePoint_eq e 0 (τ := τ) (by simp [hτ]), ← hτ, edgeElevation]
      rw [ht, slotElevation_add_length] at he0
      simp only [ht, suspensionPoint_timeAngle_add, slotColat_add_length, he0, mul_zero]

end QuantumHyperbolic.BraidComplex

end
