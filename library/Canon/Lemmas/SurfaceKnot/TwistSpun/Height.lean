/-
The turned long trefoil seen along a direction orthogonal to its axis.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Curve
import Canon.Lemmas.SurfaceKnot.TwistSpun.Decker

/-!
# The points below others in the turned trefoil

After the turn by `φ` the long trefoil is seen along one direction orthogonal to its axis:
`turnedY` is the coordinate that is seen and `turnedZ` the height.  Two points are seen as one
only if they lie in a plane orthogonal to the axis, and then the chord angle says which is lower.

## Main results

* `SurfaceKnot.TwistSpun.isBelow_iff`: the points below others;
* `SurfaceKnot.TwistSpun.mem_lowerSet_iff`: with the branch points they make up `lowerSet`.
-/

noncomputable section

open Real Set

namespace SurfaceKnot.TwistSpun

/-- The seen coordinate of the point at `t` after the turn by `φ`. -/
def turnedY (φ t : ℝ) : ℝ := cos φ * trefoilY t + sin φ * trefoilZ t

/-- The height of the point at `t` after the turn by `φ`. -/
def turnedZ (φ t : ℝ) : ℝ := -sin φ * trefoilY t + cos φ * trefoilZ t

/-- The point at `t` lies below the point at `w` after the turn by `φ`. -/
def IsBelow (φ t w : ℝ) : Prop :=
  trefoilX t = trefoilX w ∧ turnedY φ t = turnedY φ w ∧ turnedZ φ t < turnedZ φ w

theorem quad_third {t u : ℝ} (h : t ∈ Icc (-2) 2) (hu : u = thirdLeft t ∨ u = thirdRight t) :
    t ^ 2 + t * u + u ^ 2 = 3 := by
  have h1 := thirdLeft_add_thirdRight t
  have h2 := third_mul t h
  rcases hu with rfl | rfl
  · rw [eq_sub_of_add_eq' h1] at h2
    linear_combination -1 * h2
  · rw [eq_sub_of_add_eq h1] at h2
    linear_combination -1 * h2

theorem turned_sub {φ s t : ℝ} (hs : |s| ≤ 2) (ht : |t| ≤ 2) (h : s ^ 2 + s * t + t ^ 2 = 3) :
    turnedY φ t - turnedY φ s =
        -((t - s) * (√(chordNormSq (-t - s)) * sin (φ - chordAngle (-t - s)))) ∧
      turnedZ φ t - turnedZ φ s =
        -((t - s) * (√(chordNormSq (-t - s)) * cos (φ - chordAngle (-t - s)))) := by
  have h1 := trefoilY_sub (s := s) (t := t) (by linarith) (by linarith) h
  have h2 := trefoilZ_sub (s := s) (t := t) (by linarith) (by linarith) h
  rw [chord_mul_sin_sub, chord_mul_cos_sub]
  simp only [turnedY, turnedZ]
  constructor
  · linear_combination cos φ * h1 + sin φ * h2
  · linear_combination -sin φ * h1 + cos φ * h2

theorem abs_third_le {t : ℝ} (h : t ∈ Icc (-2) 2) :
    |thirdLeft t| ≤ 2 ∧ |thirdRight t| ≤ 2 :=
  ⟨abs_le.2 ⟨(thirdLeft_mem h).1, by linarith [(thirdLeft_mem h).2]⟩,
    abs_le.2 ⟨by linarith [(thirdRight_mem h).1], (thirdRight_mem h).2⟩⟩

theorem turned_third {φ t : ℝ} (h : t ∈ Icc (-2) 2) :
    (turnedY φ t = turnedY φ (thirdRight t) ∧ turnedZ φ t < turnedZ φ (thirdRight t) ↔
        sin (φ - chordAngle (thirdLeft t)) = 0 ∧
          0 < (t - thirdRight t) * cos (φ - chordAngle (thirdLeft t))) ∧
      (turnedY φ t = turnedY φ (thirdLeft t) ∧ turnedZ φ t < turnedZ φ (thirdLeft t) ↔
        sin (φ - chordAngle (thirdRight t)) = 0 ∧
          0 < (t - thirdLeft t) * cos (φ - chordAngle (thirdRight t))) := by
  have ha : |t| ≤ 2 := abs_le.2 h
  have hadd := thirdLeft_add_thirdRight t
  have key : ∀ w u, |w| ≤ 2 → t ^ 2 + t * w + w ^ 2 = 3 → u = -t - w →
      (turnedY φ t = turnedY φ w ∧ turnedZ φ t < turnedZ φ w ↔
        sin (φ - chordAngle u) = 0 ∧ 0 < (t - w) * cos (φ - chordAngle u)) := by
    intro w u hw hq hu
    obtain ⟨hy, hz⟩ := turned_sub (φ := φ) hw ha (by linarith)
    rw [← hu] at hy hz
    have hR := sqrt_pos.2 (chordNormSq_pos u)
    constructor
    · rintro ⟨ey, ez⟩
      rw [ey, sub_self, eq_comm, neg_eq_zero, mul_eq_zero, mul_eq_zero] at hy
      have hlt : 0 < (t - w) * (√(chordNormSq u) * cos (φ - chordAngle u)) := by linarith
      have hne : t - w ≠ 0 := fun e => by rw [e, zero_mul] at hlt; exact lt_irrefl _ hlt
      exact ⟨(hy.resolve_left hne).resolve_left hR.ne', pos_of_mul_pos_right
        (by linarith [show √(chordNormSq u) * ((t - w) * cos (φ - chordAngle u)) =
          (t - w) * (√(chordNormSq u) * cos (φ - chordAngle u)) by ring]) hR.le⟩
    · rintro ⟨es, ec⟩
      rw [es, mul_zero, mul_zero, neg_zero, sub_eq_zero] at hy
      refine ⟨hy, ?_⟩
      have : 0 < (t - w) * (√(chordNormSq u) * cos (φ - chordAngle u)) := by
        rw [mul_left_comm]; exact mul_pos hR ec
      linarith
  exact ⟨key _ _ (abs_third_le h).2 (quad_third h (Or.inr rfl)) (by linarith),
    key _ _ (abs_third_le h).1 (quad_third h (Or.inl rfl)) (by linarith)⟩

/-- The points below others. -/
theorem isBelow_iff {φ t w : ℝ} :
    IsBelow φ t w ↔ t ∈ Icc (-2) 2 ∧
      (w = thirdRight t ∧ sin (φ - chordAngle (thirdLeft t)) = 0 ∧
          0 < (t - thirdRight t) * cos (φ - chordAngle (thirdLeft t)) ∨
        w = thirdLeft t ∧ sin (φ - chordAngle (thirdRight t)) = 0 ∧
          0 < (t - thirdLeft t) * cos (φ - chordAngle (thirdRight t))) := by
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hne : t ≠ w := fun e => by rw [e] at hz; exact lt_irrefl _ hz
    obtain ⟨-, -, hc⟩ := (eq_or_of_trefoilX_eq hx).resolve_left hne
    obtain ⟨ht, rfl | rfl⟩ := eq_third (Ne.symm hne) hc.symm
    · exact ⟨ht, Or.inr ⟨rfl, (turned_third ht).2.1 ⟨hy, hz⟩⟩⟩
    · exact ⟨ht, Or.inl ⟨rfl, (turned_third ht).1.1 ⟨hy, hz⟩⟩⟩
  · rintro ⟨ht, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · have := (turned_third ht).1.2 h
      refine ⟨?_, this⟩
      rw [trefoilX_eq (by linarith [abs_le.2 ht] : |t| ≤ 9 / 4),
        trefoilX_eq (by linarith [(abs_third_le ht).2] : |thirdRight t| ≤ 9 / 4),
        cubic_thirdRight ht]
    · have := (turned_third ht).2.2 h
      refine ⟨?_, this⟩
      rw [trefoilX_eq (by linarith [abs_le.2 ht] : |t| ≤ 9 / 4),
        trefoilX_eq (by linarith [(abs_third_le ht).1] : |thirdLeft t| ≤ 9 / 4),
        cubic_thirdLeft ht]

/-- The closed lower decker set consists of the points below others and the four branch points. -/
theorem mem_lowerSet_iff {φ t : ℝ} :
    (φ, t) ∈ lowerSet ↔ (∃ w, IsBelow φ t w) ∨
      t = 1 ∧ sin (φ - chordAngle (thirdLeft t)) = 0 ∨
      t = -1 ∧ sin (φ - chordAngle (thirdRight t)) = 0 := by
  have hcos : ∀ x, sin x = 0 → cos x ≠ 0 := fun x hs hc => by
    have := sin_sq_add_cos_sq x
    rw [hs, hc] at this
    norm_num at this
  constructor
  · rintro ⟨ht, ⟨hs, hp⟩ | ⟨hs, hp⟩⟩
    · by_cases h1 : t = 1
      · exact Or.inr (Or.inl ⟨h1, hs⟩)
      · have hne : t - thirdRight t ≠ 0 := by
          rcases lt_or_gt_of_ne h1 with h | h
          · exact (sub_neg.2 (lt_thirdRight ⟨ht.1, h⟩)).ne
          · exact (sub_pos.2 (thirdRight_lt ⟨h, ht.2⟩)).ne'
        exact Or.inl ⟨_, isBelow_iff.2 ⟨ht, Or.inl ⟨rfl, hs,
          lt_of_le_of_ne hp (mul_ne_zero hne (hcos _ hs)).symm⟩⟩⟩
    · by_cases h1 : t = -1
      · exact Or.inr (Or.inr ⟨h1, hs⟩)
      · have hne : t - thirdLeft t ≠ 0 := by
          rcases lt_or_gt_of_ne h1 with h | h
          · exact (sub_neg.2 (lt_thirdLeft ⟨ht.1, h⟩)).ne
          · exact (sub_pos.2 (thirdLeft_lt ⟨h, ht.2⟩)).ne'
        exact Or.inl ⟨_, isBelow_iff.2 ⟨ht, Or.inr ⟨rfl, hs,
          lt_of_le_of_ne hp (mul_ne_zero hne (hcos _ hs)).symm⟩⟩⟩
  · rintro (⟨w, hw⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩)
    · obtain ⟨ht, ⟨-, hs, hp⟩ | ⟨-, hs, hp⟩⟩ := isBelow_iff.1 hw
      · exact ⟨ht, Or.inl ⟨hs, hp.le⟩⟩
      · exact ⟨ht, Or.inr ⟨hs, hp.le⟩⟩
    · have h := (thirdLeft_eq (a := 1) (b := -2) (c := 1) (by norm_num) (by norm_num)
        (by norm_num)).2
      exact ⟨by norm_num, Or.inl ⟨hs, by rw [h]; simp⟩⟩
    · have h := (thirdLeft_eq (a := -1) (b := -1) (c := 2) (by norm_num) (by norm_num)
        (by norm_num)).1
      exact ⟨by norm_num, Or.inr ⟨hs, by rw [h]; simp⟩⟩

end SurfaceKnot.TwistSpun
