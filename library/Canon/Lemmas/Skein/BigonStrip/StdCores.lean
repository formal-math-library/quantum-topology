/-
The cores of the standard pictures of a skein triple.
-/
import Canon.Lemmas.Skein.BigonRules.Picture
import Canon.Lemmas.Skein.BigonStrip.AffineChart
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The cores of the standard pictures of a skein triple

* `Skein.Bigon.stdCore k`: the cores of the ribbons of the standard crossing (`k = 0`), of its
  `A`-smoothing (`k = 1`) and of its `B`-smoothing (`k = 2`), in the coordinates of the cube.
* `Skein.Bigon.IsExactPictureOn.isPictureOn`: an exact picture is a picture.
* `Skein.Bigon.boxRot_image_stdCore`: the standard cores in the coordinates of a picture chart
  are the cores of the pictures at the scale `1` with the profile `Skein.smoothAbs`.
* `Skein.Bigon.stdCore_iff_off`: the three standard cores agree off the square of half side `2`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The cores of the standard pictures of a skein triple: crossing, `A`-smoothing,
`B`-smoothing. -/
def stdCore : Fin 3 → Set (ℝ × ℝ × ℝ) :=
  ![FramedTangleB.crossingCore, FramedTangleB.aSmoothingCore, FramedTangleB.bSmoothingCore]

/-- An exact picture is a picture: the vectors `(0, l g'(θ), 0)` are positive multiples of
`(0, -1, 0)`, since `g` is decreasing. -/
theorem IsExactPictureOn.isPictureOn {f g : ℝ → ℝ} {Z₀ κ l : ℝ} {P : Set (ℝ × ℝ × ℝ)} {a c : ℕ}
    {B : FramedTangleB a c} (h : IsExactPictureOn f g Z₀ κ l P B) (hl : 0 < l)
    (hg : ∀ x, deriv g x < 0) : IsPictureOn f g Z₀ κ (5 / 2) P B := by
  have hv : ∀ θ : ℝ, ((0 : ℝ), l * deriv g θ, (0 : ℝ)) =
      (-(l * deriv g θ)) • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
    intro θ
    simp
  have hpos : ∀ θ : ℝ, 0 < -(l * deriv g θ) := fun θ => by
    have := mul_neg_of_pos_of_neg hl (hg θ)
    linarith
  refine ⟨fun q hq h1 h2 => ⟨-(l * deriv g q.2.1), hpos _, ?_⟩, fun x hx hcol => ?_⟩
  · rw [← hv]
    exact (h _ ⟨q.1, q.2.2, h1, h2, rfl, rfl⟩).2 ⟨q, hq, h1, h2, rfl⟩
  · obtain ⟨q, hq, -, -, rfl⟩ := (h x hcol).1 hx
    exact ⟨q, hq, rfl, -(l * deriv g q.2.1), hpos _, hv _⟩

/-- The image of a set under the change of coordinates of a picture chart, through the inverse
`(ξ, θ, ζ) ↦ ((ζ - ξ) / 2, (ζ + ξ) / 2, θ)`. -/
theorem boxRot_image (S : Set (ℝ × ℝ × ℝ)) :
    boxRot '' S = {q | ((q.2.2 - q.1) / 2, (q.2.2 + q.1) / 2, q.2.1) ∈ S} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : ((x.1 + x.2.1 - (x.2.1 - x.1)) / 2, (x.1 + x.2.1 + (x.2.1 - x.1)) / 2, x.2.2) = x := by
      ext <;> simp <;> ring
    simpa [boxRot, this] using hx
  · intro hq
    refine ⟨_, hq, ?_⟩
    ext <;> simp [boxRot] <;> ring

/-- The standard cores in the coordinates of a picture chart: the crossing, the two smoothings
at the scale `1` with the profile `Skein.smoothAbs` at depth `0`, and the circle of radius
`3 / √2`. -/
theorem boxRot_image_stdCore :
    boxRot '' stdCore 0 = crossCore ∧
    boxRot '' stdCore 1 = throughCore smoothAbs 1 (fun _ => 0) ∧
    boxRot '' stdCore 2 = turnCore smoothAbs 1 (fun _ => 0) ∧
    boxRot '' FramedTangleB.loopCore = ringCore (3 / Real.sqrt 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [boxRot_image]
    ext q
    change (((q.2.2 + q.1) / 2 = 0 ∧ q.2.1 = hill ((q.2.2 - q.1) / 2)) ∨
      ((q.2.2 - q.1) / 2 = 0 ∧ q.2.1 = -hill ((q.2.2 + q.1) / 2))) ↔
      ((q.1 = -q.2.2 ∧ q.2.1 = hill q.2.2) ∨ (q.1 = q.2.2 ∧ q.2.1 = -hill q.2.2))
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h : q.1 = -q.2.2 := by linarith
        refine Or.inl ⟨h, ?_⟩
        rw [h2, h]
        congr 1
        ring
      · have h : q.1 = q.2.2 := by linarith
        refine Or.inr ⟨h, ?_⟩
        rw [h2, h]
        congr 2
        ring
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine Or.inl ⟨by rw [h1]; ring, ?_⟩
        rw [h2, h1]
        congr 1
        ring
      · refine Or.inr ⟨by rw [h1]; ring, ?_⟩
        rw [h2, h1]
        congr 2
        ring
  · rw [boxRot_image]
    ext q
    change (q.2.1 = 0 ∧ |(q.2.2 + q.1) / 2 - (q.2.2 - q.1) / 2| =
        smoothAbs ((q.2.2 - q.1) / 2 + (q.2.2 + q.1) / 2)) ↔
      (|q.1| = 1 * smoothAbs (q.2.2 / 1) ∧ q.2.1 = 0)
    rw [show (q.2.2 + q.1) / 2 - (q.2.2 - q.1) / 2 = q.1 by ring,
      show (q.2.2 - q.1) / 2 + (q.2.2 + q.1) / 2 = q.2.2 by ring, one_mul, div_one, and_comm]
  · rw [boxRot_image]
    ext q
    change (q.2.1 = 0 ∧ |(q.2.2 - q.1) / 2 + (q.2.2 + q.1) / 2| =
        smoothAbs ((q.2.2 + q.1) / 2 - (q.2.2 - q.1) / 2)) ↔
      (|q.2.2| = 1 * smoothAbs (q.1 / 1) ∧ q.2.1 = 0)
    rw [show (q.2.2 + q.1) / 2 - (q.2.2 - q.1) / 2 = q.1 by ring,
      show (q.2.2 - q.1) / 2 + (q.2.2 + q.1) / 2 = q.2.2 by ring, one_mul, div_one, and_comm]
  · rw [boxRot_image]
    ext q
    change (q.2.1 = 0 ∧ (q.2.2 - q.1) / 2 * ((q.2.2 - q.1) / 2) +
        (q.2.2 + q.1) / 2 * ((q.2.2 + q.1) / 2) = 9 / 4) ↔
      (q.1 ^ 2 + q.2.2 ^ 2 = (3 / Real.sqrt 2) ^ 2 ∧ q.2.1 = 0)
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), and_comm]
    refine and_congr_left fun _ => ?_
    constructor <;> intro h <;> nlinarith

/-- A point of the core of the crossing off the square of half side `2` is on one of the two
axes of the cube, at depth `0`, and the two coordinates of the chart have the same absolute
value. -/
theorem stdCore_zero_iff_off {x : ℝ × ℝ × ℝ}
    (hx : ¬ (|x.2.1 - x.1| ≤ 2 ∧ |x.1 + x.2.1| ≤ 2)) :
    x ∈ stdCore 0 ↔ x.2.2 = 0 ∧ |x.2.1 - x.1| = |x.1 + x.2.1| := by
  change ((x.2.1 = 0 ∧ x.2.2 = hill x.1) ∨ (x.1 = 0 ∧ x.2.2 = -hill x.2.1)) ↔ _
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, zero_sub, add_zero, abs_neg] at hx ⊢
      have h3 : 1 ≤ |x.1| := by
        by_contra h
        exact hx ⟨by linarith, by linarith⟩
      exact ⟨by rw [h2, hill_of_one_le h3], rfl⟩
    · rw [h1, sub_zero, zero_add] at hx ⊢
      have h3 : 1 ≤ |x.2.1| := by
        by_contra h
        exact hx ⟨by linarith, by linarith⟩
      exact ⟨by rw [h2, hill_of_one_le h3, neg_zero], rfl⟩
  · rintro ⟨h1, h2⟩
    have h3 : 2 < |x.1 + x.2.1| := by
      by_contra h
      exact hx ⟨by linarith, by linarith⟩
    rcases abs_eq_abs.1 h2 with h | h
    · have h0 : x.1 = 0 := by linarith
      rw [h0, zero_add] at h3
      exact Or.inr ⟨h0, by rw [h1, hill_of_one_le (by linarith), neg_zero]⟩
    · have h0 : x.2.1 = 0 := by linarith
      rw [h0, add_zero] at h3
      exact Or.inl ⟨h0, by rw [h1, hill_of_one_le (by linarith)]⟩

/-- Off the square of half side `2`, the rounded absolute value of one coordinate of the chart is
the absolute value of the other exactly when the two absolute values agree. -/
theorem abs_eq_smoothAbs_iff_off {u v : ℝ} (h : ¬ (|u| ≤ 2 ∧ |v| ≤ 2)) :
    |u| = smoothAbs v ↔ |u| = |v| := by
  have key : 2 ≤ v * v → (|u| = smoothAbs v ↔ |u| = |v|) := fun hv => by
    rw [smoothAbs_eq_abs hv]
  by_cases hv : 2 < |v|
  · exact key (by rw [← abs_mul_abs_self]; nlinarith)
  · have hu : 2 < |u| := by
      by_contra hu
      exact h ⟨by linarith, by linarith⟩
    constructor
    · intro h1
      have h2 := smoothAbs_mul_self v
      have h3 := Real.smoothTransition.le_one (2 - v * v)
      rw [← h1] at h2
      exact (key (by nlinarith)).1 h1
    · intro h1
      exact (key (by rw [← abs_mul_abs_self, ← h1]; nlinarith)).2 h1

/-- The standard cores agree off the square of half side `2`: there `Skein.hill` vanishes and
`Skein.smoothAbs` is the absolute value. -/
theorem stdCore_iff_off (k : Fin 3) {x : ℝ × ℝ × ℝ}
    (hx : ¬ (|x.2.1 - x.1| ≤ 2 ∧ |x.1 + x.2.1| ≤ 2)) :
    x ∈ stdCore 0 ↔ x ∈ stdCore k := by
  fin_cases k
  · exact Iff.rfl
  · rw [stdCore_zero_iff_off hx]
    change _ ↔ (x.2.2 = 0 ∧ |x.2.1 - x.1| = smoothAbs (x.1 + x.2.1))
    rw [abs_eq_smoothAbs_iff_off hx]
  · rw [stdCore_zero_iff_off hx]
    change _ ↔ (x.2.2 = 0 ∧ |x.1 + x.2.1| = smoothAbs (x.2.1 - x.1))
    rw [abs_eq_smoothAbs_iff_off (fun h => hx ⟨h.2, h.1⟩), eq_comm (a := |x.2.1 - x.1|)]

end Bigon

end Skein
