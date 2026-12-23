/-
A cup: a band in the cylinder whose two ends lie on the top line.
-/
import Canon.Lemmas.Skein.RelKauffman.StackBandSlant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A cup in the cylinder

In the cylinder `D² × I`, the set of points `p` of `ℝ³` with `p 0 ^ 2 + p 1 ^ 2 ≤ 1` and
`0 ≤ p 2 ≤ 1`, a *cup* is a band both of whose ends lie on the top line `x = 0`, `y = 1`: it
joins the interval of half-length `w` about a height `c₁` to the interval about another height
`c₂`, more than `2 w` away.  Its centre line lies over the loop
`q ↦ q (sin (π τ(q)), -cos (π τ(q)))`, `-1 ≤ q ≤ 1`, of the unit disc, where the smooth step
`τ(q) = Real.smoothTransition (2 q / 3 + 1 / 2)` is `0` for `q ≤ -3 / 4` and `1` for
`q ≥ 3 / 4`: the loop leaves the point `(0, 1)` along the chord, turns once through the centre
of the disc and comes back to `(0, 1)` along the chord, while the height goes from `c₂` to `c₁`.
The cup has two upper ends and no lower end, so the number of its framed points on the top line
differs from the number on the bottom line.

## Main definitions and results

* `Skein.StackCup.cupBand r c₁ c₂ w`: the rectangle of the cup, shrunk by the factor `r` towards
  the point `(0, 1)` of the top line; `r = 1` is the cup and `r = 1 / 2` its upper half-size copy.
* `Skein.StackCup.isRelLinkParam_cupBand`: it is a relative framed link of the cylinder.
* `Skein.StackCup.isStraightLink_cupSet`: the cup is straight near its ends.
* `Skein.StackCup.isDirectedRelLink_stackUp_image_cupSet`: the upper half-size copy of the cup is a
  relative framed link of the cylinder with the same framed points.
* `Skein.StackCup.stackUp_image_cupSet_inter`: the copy does not meet the middle plane.
* `Skein.StackCup.endPoints_apply`, `Skein.StackCup.endPoints_injective`: the two framed points
  of the cup.
* `Skein.arcSet_append`, `Skein.IsRelLinkParam.append_arcs`, `Skein.IsStraight.append`: two
  relative framed links without closed components whose rectangles are disjoint, side by side.
* `Skein.StackCup.isStraightLink_cupSet_union_band`,
  `Skein.StackCup.isDirectedRelLink_stackUp_image_cupSet_union_band`: the cup beside a flat band
  above it, a tangle with three upper ends and one lower end, and its stack on the flat band.
* `Skein.StackCup.appendPoints_apply`, `Skein.StackCup.appendPoints_injective`,
  `Skein.StackCup.exists_points_eq_of_lower`, `Skein.StackCup.exists_appendPoints_eq_of_upper`:
  the four framed points of the cup beside the band, and how they match those of the band.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

/-! ## Two tangles side by side -/

/-- The rectangles of two families sweep out the union of the sets swept out by each. -/
theorem arcSet_append {W : Type*} {m₁ m₂ : ℕ} (a₁ : Fin m₁ → ℝ × ℝ → W)
    (a₂ : Fin m₂ → ℝ × ℝ → W) :
    arcSet (Fin.append a₁ a₂) = arcSet a₁ ∪ arcSet a₂ := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    induction j using Fin.addCases with
    | left j => exact Or.inl ⟨j, s, t, hs0, hs1, ht, by rw [Fin.append_left]⟩
    | right j => exact Or.inr ⟨j, s, t, hs0, hs1, ht, by rw [Fin.append_right]⟩
  · rintro (⟨j, s, t, hs0, hs1, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · exact ⟨Fin.castAdd m₂ j, s, t, hs0, hs1, ht, by rw [Fin.append_left]⟩
    · exact ⟨Fin.natAdd m₁ j, s, t, hs0, hs1, ht, by rw [Fin.append_right]⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W}

/-- Two relative framed links without closed components whose rectangles are disjoint form a
relative framed link: its framed points are those of the first followed by those of the second,
and its rectangles those of the first followed by those of the second. -/
theorem IsRelLinkParam.append_arcs {k₁ k₂ m₁ m₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → W}
    {ξ₂ : Fin k₂ → ℝ → W} {a₁ : Fin m₁ → ℝ × ℝ → W} {a₂ : Fin m₂ → ℝ × ℝ → W}
    (h₁ : IsRelLinkParam I N ξ₁ (fun i : Fin 0 => i.elim0) a₁)
    (h₂ : IsRelLinkParam I N ξ₂ (fun i : Fin 0 => i.elim0) a₂)
    (hd : ∀ j j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a₁ j p ≠ a₂ j' p') :
    IsRelLinkParam I N (Fin.append ξ₁ ξ₂) (fun i : Fin 0 => i.elim0) (Fin.append a₁ a₂) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := h₁
  obtain ⟨-, -, g3, g4, g5, -, g7, g8, g9⟩ := h₂
  refine ⟨h1, h2, fun j => ?_, fun j => ?_, fun j j' p hp p' hp' heq => ?_, fun i => i.elim0,
    fun j => ?_, fun j => ?_, fun i => ?_⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h3 j
    | right j => rw [Fin.append_right]; exact g3 j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h4 j
    | right j => rw [Fin.append_right]; exact g4 j
  · induction j using Fin.addCases with
    | left j =>
      induction j' using Fin.addCases with
      | left j' =>
        rw [Fin.append_left, Fin.append_left] at heq
        obtain ⟨rfl, hpp⟩ := h5 j j' p hp p' hp' heq
        exact ⟨rfl, hpp⟩
      | right j' =>
        rw [Fin.append_left, Fin.append_right] at heq
        exact absurd heq (hd j j' p hp p' hp')
    | right j =>
      induction j' using Fin.addCases with
      | left j' =>
        rw [Fin.append_right, Fin.append_left] at heq
        exact absurd heq.symm (hd j' j p' hp' p hp)
      | right j' =>
        rw [Fin.append_right, Fin.append_right] at heq
        obtain ⟨rfl, hpp⟩ := g5 j j' p hp p' hp' heq
        exact ⟨rfl, hpp⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h7 j
    | right j => rw [Fin.append_right]; exact g7 j
  · induction j using Fin.addCases with
    | left j =>
      obtain ⟨i, i', hi⟩ := h8 j
      refine ⟨Fin.castAdd k₂ i, Fin.castAdd k₂ i', fun t ht => ?_⟩
      rw [Fin.append_left, Fin.append_left, Fin.append_left]
      exact hi t ht
    | right j =>
      obtain ⟨i, i', hi⟩ := g8 j
      refine ⟨Fin.natAdd k₁ i, Fin.natAdd k₁ i', fun t ht => ?_⟩
      rw [Fin.append_right, Fin.append_right, Fin.append_right]
      exact hi t ht
  · induction i using Fin.addCases with
    | left i =>
      obtain ⟨j, hj⟩ := h9 i
      refine ⟨Fin.castAdd m₂ j, ?_⟩
      rw [Fin.append_left, Fin.append_left]
      exact hj
    | right i =>
      obtain ⟨j, hj⟩ := g9 i
      refine ⟨Fin.natAdd m₁ j, ?_⟩
      rw [Fin.append_right, Fin.append_right]
      exact hj

end General

/-- Rectangles that run along the chords over their ends, put side by side, do so. -/
theorem IsStraight.append {d : ℝ} {m₁ m₂ : ℕ} {a₁ : Fin m₁ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {a₂ : Fin m₂ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : IsStraight d a₁)
    (h₂ : IsStraight d a₂) : IsStraight d (Fin.append a₁ a₂) := by
  intro j s hs t ht
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact h₁ j s hs t ht
  | right j =>
    rw [Fin.append_right]
    exact h₂ j s hs t ht

namespace StackCup

open StackBand

/-! ## The step -/

/-- The smooth step `τ(q) = Real.smoothTransition (2 q / 3 + 1 / 2)`, which is `0` for
`q ≤ -3 / 4` and `1` for `q ≥ 3 / 4`. -/
def step (q : ℝ) : ℝ :=
  Real.smoothTransition (2 * q / 3 + 1 / 2)

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The step is `1` from `3 / 4` on. -/
theorem step_of_ge {q : ℝ} (hq : 3 / 4 ≤ q) : step q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step vanishes up to `-3 / 4`. -/
theorem step_of_le {q : ℝ} (hq : q ≤ -3 / 4) : step q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step takes values between `0` and `1`. -/
theorem step_mem_Icc (q : ℝ) : step q ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Where the sine of `π τ` vanishes, `τ` is `0` or `1`. -/
theorem step_eq_of_sin_eq_zero {q : ℝ} (h : Real.sin (Real.pi * step q) = 0) :
    step q = 0 ∨ step q = 1 := by
  obtain ⟨h0, h1⟩ := step_mem_Icc q
  by_contra hcon
  rw [not_or] at hcon
  have hpos : 0 < step q := lt_of_le_of_ne h0 (Ne.symm hcon.1)
  have hlt : step q < 1 := lt_of_le_of_ne h1 hcon.2
  have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos)
    (by nlinarith [Real.pi_pos] : Real.pi * step q < Real.pi)
  linarith

/-! ## The rectangle of the cup -/

/-- The rectangle of the cup between the heights `c₁` and `c₂` on the top line, shrunk by the
factor `r` towards the point `(0, 1)`: the lengthwise variable `s` runs from the end at the
height `c₁` to the end at the height `c₂` and the second variable `t` across the band, downwards.
For `r = 1` the centre line lies over the loop `q ↦ q (sin (π τ(q)), -cos (π τ(q)))`. -/
def cupBand (r c₁ c₂ w : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * (profile p.1 * Real.sin (Real.pi * step (profile p.1))),
    1 - r * (1 + profile p.1 * Real.cos (Real.pi * step (profile p.1))),
    c₂ + (c₁ - c₂) * step (profile p.1) - w * p.2]

@[simp]
theorem cupBand_apply_zero (r c₁ c₂ w : ℝ) (p : ℝ × ℝ) :
    cupBand r c₁ c₂ w p 0 = r * (profile p.1 * Real.sin (Real.pi * step (profile p.1))) := by
  simp [cupBand]

@[simp]
theorem cupBand_apply_one (r c₁ c₂ w : ℝ) (p : ℝ × ℝ) :
    cupBand r c₁ c₂ w p 1 =
      1 - r * (1 + profile p.1 * Real.cos (Real.pi * step (profile p.1))) := by
  simp [cupBand]

@[simp]
theorem cupBand_apply_two (r c₁ c₂ w : ℝ) (p : ℝ × ℝ) :
    cupBand r c₁ c₂ w p 2 = c₂ + (c₁ - c₂) * step (profile p.1) - w * p.2 := by
  simp [cupBand]

/-- The cup near its first end, where it runs along the chord from the height `c₁`. -/
theorem cupBand_of_le (r c₁ c₂ w : ℝ) {s : ℝ} (hs : s ≤ 1 / 4) (t : ℝ) :
    cupBand r c₁ c₂ w (s, t) = !₂[0, 1 - r * s, c₁ - w * t] := by
  have h1 : step (1 - s) = 1 := step_of_ge (by linarith)
  ext l
  fin_cases l
  · simp [profile_of_le hs, h1]
  · simp [profile_of_le hs, h1]
  · simp [profile_of_le hs, h1]

/-- The cup near its second end, where it runs along the chord to the height `c₂`. -/
theorem cupBand_of_ge (r c₁ c₂ w : ℝ) {s : ℝ} (hs : 3 / 4 ≤ s) (t : ℝ) :
    cupBand r c₁ c₂ w (s, t) = !₂[0, 1 - r * (1 - s), c₂ - w * t] := by
  have h1 : step (-s) = 0 := step_of_le (by linarith)
  ext l
  fin_cases l
  · simp [profile_of_ge hs, h1]
  · simp [profile_of_ge hs, h1, sub_eq_add_neg]
  · simp [profile_of_ge hs, h1]

/-- The cup is a smooth map. -/
theorem contDiff_cupBand (r c₁ c₂ w : ℝ) : ContDiff ℝ ∞ (cupBand r c₁ c₂ w) := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => profile p.1 := contDiff_profile.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => step (profile p.1) := contDiff_step.comp hp
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.pi * step (profile p.1) := contDiff_const.mul hs
  rw [contDiff_piLp]
  intro l
  fin_cases l
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => cupBand r c₁ c₂ w p 0
    simp only [cupBand_apply_zero]
    exact contDiff_const.mul (hp.mul ha.sin)
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => cupBand r c₁ c₂ w p 1
    simp only [cupBand_apply_one]
    exact contDiff_const.sub
      (contDiff_const.mul (contDiff_const.add (hp.mul ha.cos)))
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => cupBand r c₁ c₂ w p 2
    simp only [cupBand_apply_two]
    exact (contDiff_const.add (contDiff_const.mul hs)).sub (contDiff_const.mul contDiff_snd)

/-- The loop `q ↦ q (sin (π τ(q)), -cos (π τ(q)))` passes a point of the disc twice only at
parameters where the step `τ` takes the two values `0` and `1`. -/
theorem eq_or_abs_step_sub_step_eq_one {q q' : ℝ}
    (es : q * Real.sin (Real.pi * step q) = q' * Real.sin (Real.pi * step q'))
    (ec : q * Real.cos (Real.pi * step q) = q' * Real.cos (Real.pi * step q')) :
    q = q' ∨ |step q - step q'| = 1 := by
  have hsq : q ^ 2 = q' ^ 2 := by
    calc q ^ 2 = (q * Real.sin (Real.pi * step q)) ^ 2 +
          (q * Real.cos (Real.pi * step q)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
      _ = (q' * Real.sin (Real.pi * step q')) ^ 2 +
          (q' * Real.cos (Real.pi * step q')) ^ 2 := by rw [es, ec]
      _ = q' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  by_cases hne : q = q'
  · exact Or.inl hne
  right
  have hneg : q = -q' := by
    have hmul : (q - q') * (q + q') = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 hmul with h' | h'
    · exact absurd (sub_eq_zero.1 h') hne
    · linarith
  have hq'0 : q' ≠ 0 := fun h0 => hne (by rw [hneg, h0, neg_zero])
  have hs0 : Real.sin (Real.pi * step q) + Real.sin (Real.pi * step q') = 0 := by
    have h' : q' * (Real.sin (Real.pi * step q) + Real.sin (Real.pi * step q')) = 0 := by
      linear_combination (-1 : ℝ) * es + Real.sin (Real.pi * step q) * hneg
    exact (mul_eq_zero.1 h').resolve_left hq'0
  have hc0 : Real.cos (Real.pi * step q) + Real.cos (Real.pi * step q') = 0 := by
    have h' : q' * (Real.cos (Real.pi * step q) + Real.cos (Real.pi * step q')) = 0 := by
      linear_combination (-1 : ℝ) * ec + Real.cos (Real.pi * step q) * hneg
    exact (mul_eq_zero.1 h').resolve_left hq'0
  have hnn : ∀ u : ℝ, 0 ≤ Real.sin (Real.pi * step u) := fun u =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (step_mem_Icc u).1)
      (by nlinarith [Real.pi_pos, (step_mem_Icc u).2])
  have hs1 : Real.sin (Real.pi * step q) = 0 := by linarith [hnn q, hnn q']
  have hs2 : Real.sin (Real.pi * step q') = 0 := by linarith [hnn q, hnn q']
  rcases step_eq_of_sin_eq_zero hs1 with a | a <;> rcases step_eq_of_sin_eq_zero hs2 with b | b
  · rw [a, b] at hc0
    norm_num at hc0
  · rw [a, b]
    norm_num
  · rw [a, b]
    norm_num
  · rw [a, b] at hc0
    norm_num at hc0

/-- The cup is injective on the rectangle, when the two heights are more than `2 w` apart: the
centre line passes over a point of the disc twice only at its two ends, at the two different
heights. -/
theorem cupBand_injOn {r c₁ c₂ w : ℝ} (hr : r ≠ 0) (hw : 0 < w) (hc : 2 * w < |c₁ - c₂|)
    {p p' : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : cupBand r c₁ c₂ w p = cupBand r c₁ c₂ w p') : p = p' := by
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [cupBand_apply_zero, cupBand_apply_one, cupBand_apply_two] at e0 e1 e2
  have es := mul_left_cancel₀ hr e0
  have ec : profile p.1 * Real.cos (Real.pi * step (profile p.1)) =
      profile p'.1 * Real.cos (Real.pi * step (profile p'.1)) := by
    have h' : r * (1 + profile p.1 * Real.cos (Real.pi * step (profile p.1))) =
        r * (1 + profile p'.1 * Real.cos (Real.pi * step (profile p'.1))) := by linarith
    linarith [mul_left_cancel₀ hr h']
  rcases eq_or_abs_step_sub_step_eq_one es ec with hqq | hdiff
  · have h2 : w * p.2 = w * p'.2 := by
      rw [hqq] at e2
      linarith
    exact Prod.ext (strictAnti_profile.injective hqq) (mul_left_cancel₀ hw.ne' h2)
  · exfalso
    have h3 : (c₁ - c₂) * (step (profile p.1) - step (profile p'.1)) = w * (p.2 - p'.2) := by
      linear_combination e2
    have habs : |c₁ - c₂| = w * |p.2 - p'.2| := by
      have h4 := congrArg abs h3
      rwa [abs_mul, hdiff, mul_one, abs_mul, abs_of_pos hw] at h4
    have hle : |p.2 - p'.2| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2]
    nlinarith

/-- The differential of the cup is injective at every point of the rectangle: near the point
with the angle `θ₀ = π τ(q₀)` the cup is a graph over the coordinate
`x sin θ₀ - y cos θ₀` of the disc and the height. -/
theorem injective_mfderivWithin_cupBand {r : ℝ} (hr : r ≠ 0) (c₁ c₂ : ℝ) {w : ℝ} (hw : w ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (cupBand r c₁ c₂ w) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = Real.pi * step (profile p.1) := ⟨_, rfl⟩
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  -- the coordinates `(x sin θ₀ - y cos θ₀, z)`
  have hKs : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      (v 0 * Real.sin θ₀ - v 1 * Real.cos θ₀, v 2) :=
    (((hproj 0).mul contDiff_const).sub ((hproj 1).mul contDiff_const)).prodMk (hproj 2)
  have hbd : DifferentiableAt ℝ (cupBand r c₁ c₂ w) p :=
    (contDiff_cupBand r c₁ c₂ w).differentiable (by simp) p
  have hKd : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (v 0 * Real.sin θ₀ - v 1 * Real.cos θ₀, v 2)) (cupBand r c₁ c₂ w p) :=
    hKs.differentiable (by simp) _
  -- in these coordinates the cup is `(s, t) ↦ (g₁ s, g₂ s - w t)`
  have hcomp : (fun v : EuclideanSpace ℝ (Fin 3) =>
      (v 0 * Real.sin θ₀ - v 1 * Real.cos θ₀, v 2)) ∘ cupBand r c₁ c₂ w = fun q : ℝ × ℝ =>
        (r * (profile q.1 * Real.cos (Real.pi * step (profile q.1) - θ₀)) -
          (1 - r) * Real.cos θ₀, c₂ + (c₁ - c₂) * step (profile q.1) - w * q.2) := by
    funext q
    simp only [Function.comp, cupBand_apply_zero, cupBand_apply_one, cupBand_apply_two,
      Real.cos_sub, Prod.mk.injEq, and_true]
    ring
  have hprof : HasDerivAt profile (deriv profile p.1) p.1 :=
    (contDiff_profile.differentiable (by simp)).differentiableAt.hasDerivAt
  have hang : HasDerivAt (fun s : ℝ => Real.pi * step (profile s) - θ₀)
      (deriv (fun s : ℝ => Real.pi * step (profile s) - θ₀) p.1) p.1 :=
    (((contDiff_const.mul (contDiff_step.comp contDiff_profile)).sub contDiff_const).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => r * (profile s *
      Real.cos (Real.pi * step (profile s) - θ₀)) - (1 - r) * Real.cos θ₀)
      (r * deriv profile p.1) p.1 := by
    have h' : HasDerivAt (fun s : ℝ => r * (profile s *
        Real.cos (Real.pi * step (profile s) - θ₀)) - (1 - r) * Real.cos θ₀)
        (r * (deriv profile p.1 * Real.cos (Real.pi * step (profile p.1) - θ₀) +
          profile p.1 * (-Real.sin (Real.pi * step (profile p.1) - θ₀) *
            deriv (fun s : ℝ => Real.pi * step (profile s) - θ₀) p.1))) p.1 :=
      ((hprof.mul hang.cos).const_mul r).sub_const ((1 - r) * Real.cos θ₀)
    refine h'.congr_deriv ?_
    rw [← hθ₀]
    simp
  have h2 : HasDerivAt (fun s : ℝ => c₂ + (c₁ - c₂) * step (profile s))
      (deriv (fun s : ℝ => c₂ + (c₁ - c₂) * step (profile s)) p.1) p.1 :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_step.comp contDiff_profile))).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have hF : HasFDerivAt (fun q : ℝ × ℝ =>
      (r * (profile q.1 * Real.cos (Real.pi * step (profile q.1) - θ₀)) -
        (1 - r) * Real.cos θ₀, c₂ + (c₁ - c₂) * step (profile q.1) - w * q.2))
      (((r * deriv profile p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (fun s : ℝ => c₂ + (c₁ - c₂) * step (profile s)) p.1 •
          ContinuousLinearMap.fst ℝ ℝ ℝ - w • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (h1.comp_hasFDerivAt p hasFDerivAt_fst).prodMk
      ((h2.comp_hasFDerivAt p hasFDerivAt_fst).sub (hasFDerivAt_snd.const_mul w))
  have hinj : Function.Injective (fderiv ℝ (cupBand r c₁ c₂ w) p) := by
    intro u v huv
    have h3 := congrArg (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (v 0 * Real.sin θ₀ - v 1 * Real.cos θ₀, v 2)) (cupBand r c₁ c₂ w p)) huv
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp p hKd hbd, hcomp, hF.fderiv] at h3
    have h5 := congrArg Prod.fst h3
    have h6 := congrArg Prod.snd h3
    simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul,
      FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at h5 h6
    have hu : u.1 = v.1 :=
      mul_left_cancel₀ (mul_ne_zero hr (deriv_profile_neg p.1).ne) h5
    rw [hu] at h6
    exact Prod.ext hu (mul_left_cancel₀ hw (by linarith))
  rw [mfderivWithin_eq_fderivWithin,
    hbd.fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) p hp)]
  exact hinj

/-- The distance of a point of the cup from the axis of the cylinder. -/
theorem cupBand_sq_add_sq (r c₁ c₂ w : ℝ) (p : ℝ × ℝ) :
    cupBand r c₁ c₂ w p 0 ^ 2 + cupBand r c₁ c₂ w p 1 ^ 2 =
      1 - r ^ 2 * (1 - profile p.1 ^ 2) -
        2 * r * (1 - r) * (1 + profile p.1 * Real.cos (Real.pi * step (profile p.1))) := by
  rw [cupBand_apply_zero, cupBand_apply_one]
  linear_combination
    (r ^ 2 * profile p.1 ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * step (profile p.1))

/-- The cup lies in the cylinder and meets its boundary exactly in its two ends, when it fits
strictly between the two lids. -/
theorem cupBand_mem_cyl {r c₁ c₂ w : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hw : 0 < w) (h1 : w < c₁)
    (h1' : c₁ + w < 1) (h2 : w < c₂) (h2' : c₂ + w < 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    cupBand r c₁ c₂ w p ∈ {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ∧
      (cupBand r c₁ c₂ w p ∈ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ↔
        p.1 = 0 ∨ p.1 = 1) := by
  have hy := abs_le.1 (abs_profile_le hp.1)
  have hy2 : profile p.1 ^ 2 ≤ 1 := by nlinarith
  have hC := Real.cos_le_one (Real.pi * step (profile p.1))
  have hC' := Real.neg_one_le_cos (Real.pi * step (profile p.1))
  have hqC : 0 ≤ 1 + profile p.1 * Real.cos (Real.pi * step (profile p.1)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + profile p.1)
      (by linarith : (0 : ℝ) ≤ 1 + Real.cos (Real.pi * step (profile p.1))),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - profile p.1)
      (by linarith : (0 : ℝ) ≤ 1 - Real.cos (Real.pi * step (profile p.1)))]
  have t1 : 0 ≤ r ^ 2 * (1 - profile p.1 ^ 2) := mul_nonneg (sq_nonneg r) (by linarith)
  have t2 : 0 ≤ 2 * r * (1 - r) *
      (1 + profile p.1 * Real.cos (Real.pi * step (profile p.1))) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hqC
  obtain ⟨hz0, hz1⟩ : w < c₂ + (c₁ - c₂) * step (profile p.1) ∧
      c₂ + (c₁ - c₂) * step (profile p.1) + w < 1 :=
    lt_add_mul_smoothTransition h2 h2' h1 h1' _
  have hwt : |w * p.2| ≤ w := by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 hp.2)
  have a := abs_le.1 hwt
  have hmem : cupBand r c₁ c₂ w p ∈ {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
    refine ⟨?_, ?_, ?_⟩
    · rw [cupBand_sq_add_sq]
      linarith
    · rw [cupBand_apply_two]
      linarith
    · rw [cupBand_apply_two]
      linarith
  refine ⟨hmem, ?_⟩
  rw [mem_regionBoundary_cyl_iff, ← profile_sq_eq_one_iff hp.1]
  constructor
  · rintro ⟨-, h' | h' | h'⟩
    · rw [cupBand_sq_add_sq] at h'
      have h3 : r ^ 2 * (1 - profile p.1 ^ 2) = 0 := by linarith
      have h4 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 hr.ne')
      linarith
    · rw [cupBand_apply_two] at h'
      linarith
    · rw [cupBand_apply_two] at h'
      linarith
  · intro h'
    refine ⟨hmem, Or.inl ?_⟩
    have hqC0 : 1 + profile p.1 * Real.cos (Real.pi * step (profile p.1)) = 0 := by
      rcases (profile_sq_eq_one_iff hp.1).1 h' with h0 | h0
      · rw [h0, profile_zero, step_of_ge (by norm_num), mul_one, Real.cos_pi]
        norm_num
      · rw [h0, profile_one, step_of_le (by norm_num), mul_zero, Real.cos_zero]
        norm_num
    rw [cupBand_sq_add_sq, h', hqC0]
    ring

/-- **The cup is a relative framed link of the cylinder**, and so is every copy of it shrunk
towards the point `(0, 1)` of the top line.  Its framed points are the intervals of half-length
`w` about the heights `c₁` and `c₂` on the top line, the first run through upwards and the second
downwards; it fits strictly between the two lids and the two intervals are disjoint. -/
theorem isRelLinkParam_cupBand {r c₁ c₂ w : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hw : 0 < w)
    (h1 : w < c₁) (h1' : c₁ + w < 1) (h2 : w < c₂) (h2' : c₂ + w < 1)
    (hc : 2 * w < |c₁ - c₂|) :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
      ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]]
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => cupBand r c₁ c₂ w) := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun i => i.elim0,
    fun _ => (contDiff_cupBand r c₁ c₂ w).contMDiff.contMDiffOn,
    fun _ p hp => injective_mfderivWithin_cupBand hr.ne' c₁ c₂ hw.ne' hp,
    fun j j' p hp p' hp' h' => ⟨Subsingleton.elim j j', cupBand_injOn hr.ne' hw hc hp hp' h'⟩,
    fun i => i.elim0, fun _ p hp => cupBand_mem_cyl hr hr1 hw h1 h1' h2 h2' hp,
    fun _ => ⟨0, 1, fun t _ => ⟨?_, ?_⟩⟩, fun i => ⟨0, ?_⟩⟩
  · -- the first end is the framed point at the height `c₁`, run through backwards
    show cupBand r c₁ c₂ w (0, t) = !₂[0, 1, c₁ + w * -t]
    rw [cupBand_of_le r c₁ c₂ w (by norm_num)]
    congr 1
    ext l
    fin_cases l <;> simp
    ring
  · -- the second end is the framed point at the height `c₂`
    show cupBand r c₁ c₂ w (1, t) = !₂[0, 1, c₂ - w * t]
    rw [cupBand_of_ge r c₁ c₂ w (by norm_num)]
    congr 1
    ext l
    fin_cases l <;> simp
  · -- every framed point is an end
    fin_cases i
    · left
      show cupBand r c₁ c₂ w (0, 0) = !₂[0, 1, c₁ + w * 0]
      rw [cupBand_of_le r c₁ c₂ w (by norm_num)]
      congr 1
      ext l
      fin_cases l <;> simp
    · right
      show cupBand r c₁ c₂ w (1, 0) = !₂[0, 1, c₂ - w * 0]
      rw [cupBand_of_ge r c₁ c₂ w (by norm_num)]
      congr 1
      ext l
      fin_cases l <;> simp

/-- **The set swept out by the cup**, shrunk by the factor `r` towards the point `(0, 1)`: the
points over the loop whose height differs by at most `w` from the height
`c₂ + (c₁ - c₂) τ(q)` of the centre line. -/
theorem arcSet_cupBand (r c₁ c₂ : ℝ) {w : ℝ} (hw : 0 < w) :
    arcSet (fun _ : Fin 1 => cupBand r c₁ c₂ w) =
      {p : EuclideanSpace ℝ (Fin 3) | ∃ q ∈ Icc (-1 : ℝ) 1,
        p 0 = r * (q * Real.sin (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2))) ∧
        p 1 = 1 - r * (1 + q * Real.cos (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2))) ∧
        |p 2 - (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * q / 3 + 1 / 2))| ≤ w} := by
  ext p
  constructor
  · rintro ⟨-, s, t, hs0, hs1, ht, rfl⟩
    have hq := abs_le.1 (abs_profile_le ⟨hs0, hs1⟩)
    refine ⟨profile s, ⟨hq.1, hq.2⟩, cupBand_apply_zero r c₁ c₂ w (s, t),
      cupBand_apply_one r c₁ c₂ w (s, t), ?_⟩
    rw [cupBand_apply_two]
    have e : c₂ + (c₁ - c₂) * step (profile s) - w * t -
        (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * profile s / 3 + 1 / 2)) = -(w * t) := by
      rw [step]
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  · rintro ⟨q, hq, hp0, hp1, hp2⟩
    obtain ⟨s, hs, hsq⟩ := exists_profile_eq (abs_le.2 hq)
    refine ⟨0, s, -(p 2 - (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * q / 3 + 1 / 2))) / w,
      hs.1, hs.2, ?_, ?_⟩
    · rw [abs_div, abs_neg, abs_of_pos hw, div_le_one hw]
      exact hp2
    · ext l
      fin_cases l
      · simp [hsq, hp0, step]
      · simp [hsq, hp1, step]
      · simp only [cupBand, hsq, step]
        simp
        field_simp
        ring

/-- **The set swept out by the cup**: the points `(q sin (π τ(q)), -q cos (π τ(q)), z)` with
`-1 ≤ q ≤ 1` whose height `z` differs by at most `w` from `c₂ + (c₁ - c₂) τ(q)`. -/
theorem arcSet_cupBand_one (c₁ c₂ : ℝ) {w : ℝ} (hw : 0 < w) :
    arcSet (fun _ : Fin 1 => cupBand 1 c₁ c₂ w) =
      {p : EuclideanSpace ℝ (Fin 3) | ∃ q ∈ Icc (-1 : ℝ) 1,
        p 0 = q * Real.sin (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2)) ∧
        p 1 = -(q * Real.cos (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2))) ∧
        |p 2 - (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * q / 3 + 1 / 2))| ≤ w} := by
  rw [arcSet_cupBand 1 c₁ c₂ hw]
  ext p
  constructor
  · rintro ⟨q, hq, hp0, hp1, hp2⟩
    exact ⟨q, hq, by rw [hp0]; ring, by rw [hp1]; ring, hp2⟩
  · rintro ⟨q, hq, hp0, hp1, hp2⟩
    exact ⟨q, hq, by rw [hp0]; ring, by rw [hp1]; ring, hp2⟩

/-- The upper half-size copy of the cup is the cup shrunk by the factor `1 / 2` towards the
point `(0, 1)` of the top line. -/
theorem stackUp_cupBand (c₁ c₂ w : ℝ) (p : ℝ × ℝ) :
    stackUp (cupBand 1 c₁ c₂ w p) = cupBand (1 / 2) c₁ c₂ w p := by
  ext l
  fin_cases l
  · simp [stackUp]
    ring
  · simp [stackUp]
    ring
  · simp [stackUp]

/-- The set swept out by the upper half-size copy of the cup. -/
theorem stackUp_image_arcSet_cupBand (c₁ c₂ w : ℝ) :
    stackUp '' arcSet (fun _ : Fin 1 => cupBand 1 c₁ c₂ w) =
      arcSet (fun _ : Fin 1 => cupBand (1 / 2) c₁ c₂ w) := by
  ext x
  constructor
  · rintro ⟨-, ⟨j, s, t, hs0, hs1, ht, rfl⟩, rfl⟩
    exact ⟨j, s, t, hs0, hs1, ht, (stackUp_cupBand c₁ c₂ w (s, t)).symm⟩
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨_, ⟨j, s, t, hs0, hs1, ht, rfl⟩, stackUp_cupBand c₁ c₂ w (s, t)⟩

/-! ## The cup as a tangle -/

/-- The cup runs along the chords over its two ends to the depth `1 / 4`. -/
theorem isStraight_cupBand (c₁ c₂ w : ℝ) :
    IsStraight (1 / 4) (fun _ : Fin 1 => cupBand 1 c₁ c₂ w) := by
  intro j s hs t _
  have h1s : (3 : ℝ) / 4 ≤ 1 - s := by linarith [hs.2]
  show cupBand 1 c₁ c₂ w (s, t) = chordPoint s (cupBand 1 c₁ c₂ w (0, t)) ∧
    cupBand 1 c₁ c₂ w (1 - s, t) = chordPoint s (cupBand 1 c₁ c₂ w (1, t))
  rw [cupBand_of_le 1 c₁ c₂ w hs.2, cupBand_of_le 1 c₁ c₂ w (by norm_num : (0 : ℝ) ≤ 1 / 4),
    cupBand_of_ge 1 c₁ c₂ w h1s, cupBand_of_ge 1 c₁ c₂ w (by norm_num : (3 : ℝ) / 4 ≤ 1)]
  constructor <;> ext i <;> fin_cases i <;> simp [chordPoint]

/-- **The cup is straight near its ends**: it is a relative framed link of the cylinder whose
two framed points are the intervals of half-length `w` about the heights `c₁` and `c₂` on the
top line, and it runs along the chords over them to the depth `1 / 4`. -/
theorem isStraightLink_cupSet {c₁ c₂ w : ℝ} (hw : 0 < w) (h1 : w < c₁) (h1' : c₁ + w < 1)
    (h2 : w < c₂) (h2' : c₂ + w < 1) (hc : 2 * w < |c₁ - c₂|) :
    IsStraightLink ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] (1 / 4)
      {p : EuclideanSpace ℝ (Fin 3) | ∃ q ∈ Icc (-1 : ℝ) 1,
        p 0 = q * Real.sin (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2)) ∧
        p 1 = -(q * Real.cos (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2))) ∧
        |p 2 - (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * q / 3 + 1 / 2))| ≤ w} := by
  refine ⟨0, 1, fun i => i.elim0, fun _ => cupBand 1 c₁ c₂ w,
    isRelLinkParam_cupBand one_pos le_rfl hw h1 h1' h2 h2' hc, isStraight_cupBand c₁ c₂ w, ?_⟩
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
    ext x
    simp [bandSet]
  rw [hb, empty_union, arcSet_cupBand_one c₁ c₂ hw]

/-- The cup, and every copy of it shrunk towards the point `(0, 1)`, is transverse to the boundary
of the cylinder. -/
theorem isTransverseToBoundary_cupBand {r c₁ c₂ w : ℝ} (hr : 0 < r) (hw : 0 < w) (h1 : w < c₁)
    (h1' : c₁ + w < 1) (h2 : w < c₂) (h2' : c₂ + w < 1) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
      (fun _ : Fin 1 => cupBand r c₁ c₂ w) := by
  refine isTransverseToBoundary_of_chords
    (fun _ => (contDiff_cupBand r c₁ c₂ w).contMDiff.contMDiffOn) hr
    (show (0 : ℝ) < 1 / 4 by norm_num) (fun _ s hs t ht => ?_) fun _ s hs t _ => ?_
  · have hwt : |w * t| ≤ w := by
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le (abs_le.2 ht)
    have hwt' := abs_le.1 hwt
    rcases hs with rfl | rfl
    · rw [cupBand_of_le r c₁ c₂ w (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      exact ⟨by norm_num, by linarith, by linarith, by norm_num⟩
    · rw [cupBand_of_ge r c₁ c₂ w (by norm_num : (3 : ℝ) / 4 ≤ 1)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      exact ⟨by norm_num, by linarith, by linarith, by norm_num⟩
  · have h1s : (3 : ℝ) / 4 ≤ 1 - s := by linarith [hs.2]
    rw [cupBand_of_le r c₁ c₂ w hs.2, cupBand_of_le r c₁ c₂ w (by norm_num : (0 : ℝ) ≤ 1 / 4),
      cupBand_of_ge r c₁ c₂ w h1s, cupBand_of_ge r c₁ c₂ w (by norm_num : (3 : ℝ) / 4 ≤ 1)]
    simp

/-- **The upper half-size copy of the cup is a relative framed link of the cylinder**, with the
two framed points of the cup: the copy ends where the cup ends. -/
theorem isDirectedRelLink_stackUp_image_cupSet {c₁ c₂ w : ℝ} (hw : 0 < w) (h1 : w < c₁)
    (h1' : c₁ + w < 1) (h2 : w < c₂) (h2' : c₂ + w < 1) (hc : 2 * w < |c₁ - c₂|) :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
      ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]]
      (stackUp '' {p : EuclideanSpace ℝ (Fin 3) | ∃ q ∈ Icc (-1 : ℝ) 1,
        p 0 = q * Real.sin (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2)) ∧
        p 1 = -(q * Real.cos (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2))) ∧
        |p 2 - (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * q / 3 + 1 / 2))| ≤ w}) := by
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
    ext x
    simp [bandSet]
  have h := (isRelLinkParam_cupBand (r := 1 / 2) (by norm_num) (by norm_num) hw h1 h1' h2 h2'
    hc).isDirectedRelLink (isTransverseToBoundary_cupBand (by norm_num) hw h1 h1' h2 h2')
  rwa [hb, empty_union, ← stackUp_image_arcSet_cupBand, arcSet_cupBand_one c₁ c₂ hw] at h

/-- **The upper half-size copy of the cup does not meet the middle plane**: the cup has no
point on the bottom line. -/
theorem stackUp_image_cupSet_inter (c₁ c₂ w : ℝ) :
    stackUp '' {p : EuclideanSpace ℝ (Fin 3) | ∃ q ∈ Icc (-1 : ℝ) 1,
        p 0 = q * Real.sin (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2)) ∧
        p 1 = -(q * Real.cos (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2))) ∧
        |p 2 - (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * q / 3 + 1 / 2))| ≤ w} ∩
      {p | p 1 = 0} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨⟨p, ⟨q, hq, -, hp1, -⟩, rfl⟩, hx⟩
  have hx' : (p 1 + 1) / 2 = 0 := by simpa [stackUp] using hx
  have hqC : q * Real.cos (Real.pi * step q) = 1 := by
    rw [step]
    linarith
  have hC := Real.cos_le_one (Real.pi * step q)
  have hC' := Real.neg_one_le_cos (Real.pi * step q)
  have hq2 : (q - 1) * (q + 1) = 0 := by
    have h3 : q ^ 2 * Real.cos (Real.pi * step q) ^ 2 = 1 := by
      rw [← mul_pow, hqC, one_pow]
    have hC2 : Real.cos (Real.pi * step q) ^ 2 ≤ 1 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left hC2 (sq_nonneg q)
    have h5 : 0 ≤ (1 - q) * (1 + q) := mul_nonneg (by linarith [hq.2]) (by linarith [hq.1])
    nlinarith
  rcases mul_eq_zero.1 hq2 with h' | h'
  · have hq1 : q = 1 := by linarith
    rw [hq1, step_of_ge (by norm_num), mul_one, Real.cos_pi] at hqC
    norm_num at hqC
  · have hq1 : q = -1 := by linarith
    rw [hq1, step_of_le (by norm_num), mul_zero, Real.cos_zero] at hqC
    norm_num at hqC

/-- The two framed points of the cup lie on the top line `x = 0`, `y = 1`. -/
theorem endPoints_apply (c₁ c₂ w : ℝ) (i : Fin 2) (t : ℝ) :
    (![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t 0 = 0 ∧
      (![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t 1 = 1 := by
  fin_cases i <;> simp

/-- The two framed points of the cup are embedded and disjoint, when the two heights are more
than `2 w` apart. -/
theorem endPoints_injective {c₁ c₂ w : ℝ} (hw : 0 < w) (hc : 2 * w < |c₁ - c₂|) (i j : Fin 2)
    {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (h : (![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t =
      (![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j t') :
    i = j ∧ t = t' := by
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have hlt : ¬ |c₁ - c₂| ≤ 2 * w := not_le.2 hc
  fin_cases i <;> fin_cases j <;> simp at e2 ⊢
  · exact e2.resolve_right hw.ne'
  · apply hlt
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  · apply hlt
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  · exact e2.resolve_right hw.ne'

/-! ## A cup beside a strand -/

/-- The flat band runs along the chords over its two ends to the depth `1 / 4`. -/
theorem isStraight_band (c w : ℝ) :
    IsStraight (1 / 4) (fun _ : Fin 1 => StackBand.band c w 0) := by
  intro j s hs t _
  have h1s : (3 : ℝ) / 4 ≤ 1 - s := by linarith [hs.2]
  show StackBand.band c w 0 (s, t) = chordPoint s (StackBand.band c w 0 (0, t)) ∧
    StackBand.band c w 0 (1 - s, t) = chordPoint s (StackBand.band c w 0 (1, t))
  rw [StackBand.band_of_le c w 0 hs.2,
    StackBand.band_of_le c w 0 (by norm_num : (0 : ℝ) ≤ 1 / 4),
    StackBand.band_of_ge c w 0 h1s, StackBand.band_of_ge c w 0 (by norm_num : (3 : ℝ) / 4 ≤ 1)]
  constructor <;> ext i <;> fin_cases i <;> simp [chordPoint]

/-- The centre line of the cup stays below every height above its two ends. -/
theorem add_mul_step_lt {c₁ c₂ d : ℝ} (h1 : c₁ < d) (h2 : c₂ < d) (q : ℝ) :
    c₂ + (c₁ - c₂) * step q < d := by
  obtain ⟨h0, h1'⟩ := step_mem_Icc q
  rcases le_total c₁ c₂ with h | h
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h)]

/-- The cup, and every copy of it shrunk towards the point `(0, 1)`, misses a flat band more
than `2 w` above its two ends. -/
theorem cupBand_ne_band {r c₁ c₂ c w : ℝ} (hw : 0 < w) (hc1 : c₁ + 2 * w < c)
    (hc2 : c₂ + 2 * w < c) {p p' : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    cupBand r c₁ c₂ w p ≠ StackBand.band c w 0 p' := by
  intro h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [cupBand_apply_two, StackBand.band_apply_two, zero_mul, add_zero] at e2
  have hlt := add_mul_step_lt (by linarith : c₁ < c - 2 * w) (by linarith : c₂ < c - 2 * w)
    (profile p.1)
  have a1 : -w ≤ w * p.2 := by nlinarith [hp.2.1]
  have a2 : w * p'.2 ≤ w := by nlinarith [hp'.2.2]
  linarith

/-- **A cup beside a strand is straight near its ends.**  The union of the cup between the
heights `c₁` and `c₂` and the flat band at a height `c` more than `2 w` above them is a relative
framed link of the cylinder whose framed points are the two of the cup followed by the two of
the band, three on the top line and one on the bottom line, and it runs along the chords over
them to the depth `1 / 4`. -/
theorem isStraightLink_cupSet_union_band {c₁ c₂ c w : ℝ} (hw : 0 < w) (h1 : w < c₁)
    (h2 : w < c₂) (hc : 2 * w < |c₁ - c₂|) (hc1 : c₁ + 2 * w < c) (hc2 : c₂ + 2 * w < c)
    (h3 : c + w < 1) :
    IsStraightLink
      (Fin.append ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] (points c w))
      (1 / 4)
      ({p : EuclideanSpace ℝ (Fin 3) | ∃ q ∈ Icc (-1 : ℝ) 1,
          p 0 = q * Real.sin (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2)) ∧
          p 1 = -(q * Real.cos (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2))) ∧
          |p 2 - (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * q / 3 + 1 / 2))| ≤ w} ∪
        {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - 0 * (1 - p 1 ^ 2)| ≤ w}) := by
  have hcup := isRelLinkParam_cupBand one_pos le_rfl hw h1 (by linarith) h2 (by linarith) hc
  have hband := isRelLinkParam_band (c := c) (e := 0) hw (by simpa using (by linarith : w < c))
    (by simpa using h3)
  refine ⟨0, 1 + 1, fun i => i.elim0,
    Fin.append (fun _ : Fin 1 => cupBand 1 c₁ c₂ w)
      (fun _ : Fin 1 => StackBand.band c w 0),
    hcup.append_arcs hband fun _ _ p hp p' hp' => cupBand_ne_band hw hc1 hc2 hp hp',
    (isStraight_cupBand c₁ c₂ w).append (isStraight_band c w), ?_⟩
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
    ext x
    simp [bandSet]
  rw [hb, empty_union, arcSet_append, arcSet_cupBand_one c₁ c₂ hw, arcSet_band c 0 hw]

/-- **The stack of a cup beside a strand on the strand is a relative framed link of the
cylinder**: the union of the upper half-size copy of the cup and the flat band, with the framed
points of the cup followed by those of the band. -/
theorem isDirectedRelLink_stackUp_image_cupSet_union_band {c₁ c₂ c w : ℝ} (hw : 0 < w)
    (h1 : w < c₁) (h2 : w < c₂) (hc : 2 * w < |c₁ - c₂|) (hc1 : c₁ + 2 * w < c)
    (hc2 : c₂ + 2 * w < c) (h3 : c + w < 1) :
    IsDirectedRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
      (Fin.append ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] (points c w))
      (stackUp '' {p : EuclideanSpace ℝ (Fin 3) | ∃ q ∈ Icc (-1 : ℝ) 1,
          p 0 = q * Real.sin (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2)) ∧
          p 1 = -(q * Real.cos (Real.pi * Real.smoothTransition (2 * q / 3 + 1 / 2))) ∧
          |p 2 - (c₂ + (c₁ - c₂) * Real.smoothTransition (2 * q / 3 + 1 / 2))| ≤ w} ∪
        {p | p 0 = 0 ∧ |p 1| ≤ 1 ∧ |p 2 - c - 0 * (1 - p 1 ^ 2)| ≤ w}) := by
  have hcup := isRelLinkParam_cupBand (r := 1 / 2) (by norm_num) (by norm_num) hw h1
    (by linarith) h2 (by linarith) hc
  have h0 : w + |(0 : ℝ)| < c := by simpa using (by linarith : w < c)
  have h3' : c + w + |(0 : ℝ)| < 1 := by simpa using h3
  have h := (hcup.append_arcs (isRelLinkParam_band hw h0 h3') fun _ _ p hp p' hp' =>
    cupBand_ne_band hw hc1 hc2 hp hp').isDirectedRelLink ((isTransverseToBoundary_cupBand
      (by norm_num) hw h1 (by linarith) h2 (by linarith)).append
      (isTransverseToBoundary_band hw h0 h3'))
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
    ext x
    simp [bandSet]
  rwa [hb, empty_union, arcSet_append, ← stackUp_image_arcSet_cupBand,
    arcSet_cupBand_one c₁ c₂ hw, arcSet_band c 0 hw] at h

/-- The framed points of a cup beside a strand lie on the top line and on the bottom line. -/
theorem appendPoints_apply (c₁ c₂ c w : ℝ) (i : Fin (2 + 2)) (t : ℝ) :
    Fin.append ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] (points c w)
        i t 0 = 0 ∧
      |Fin.append ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] (points c w)
        i t 1| = 1 := by
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    obtain ⟨e0, e1⟩ := endPoints_apply c₁ c₂ w i t
    exact ⟨e0, by rw [e1, abs_one]⟩
  | right i =>
    rw [Fin.append_right]
    refine ⟨points_apply_zero c w i t, ?_⟩
    rw [points_apply_one]
    split_ifs <;> norm_num

/-- The framed points of a cup beside a strand more than `2 w` above its two ends are embedded
and pairwise disjoint. -/
theorem appendPoints_injective {c₁ c₂ c w : ℝ} (hw : 0 < w) (hc : 2 * w < |c₁ - c₂|)
    (hc1 : c₁ + 2 * w < c) (hc2 : c₂ + 2 * w < c) (i j : Fin (2 + 2)) {t t' : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (h : Fin.append ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] (points c w)
        i t =
      Fin.append ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] (points c w)
        j t') :
    i = j ∧ t = t' := by
  -- a framed point of the cup lies below every framed point of the strand
  have key : ∀ (i : Fin 2) (j : Fin 2) (s s' : ℝ), s ∈ Icc (-1 : ℝ) 1 → s' ∈ Icc (-1 : ℝ) 1 →
      (![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i s ≠ points c w j s' := by
    intro i j s s' hs hs' heq
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    have a1 : |w * s| ≤ w := by
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le (abs_le.2 hs)
    have a2 : |w * s'| ≤ w := by
      rw [abs_mul, abs_of_pos hw]
      exact mul_le_of_le_one_right hw.le (abs_le.2 hs')
    have b1 := abs_le.1 a1
    have b2 := abs_le.1 a2
    simp only [points_apply_two] at e2
    fin_cases i <;> simp at e2 <;> split_ifs at e2 <;> linarith
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left] at h
      obtain ⟨rfl, htt⟩ := endPoints_injective hw hc i j ht ht' h
      exact ⟨rfl, htt⟩
    | right j =>
      rw [Fin.append_left, Fin.append_right] at h
      exact absurd h (key i j t t' ht ht')
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_right, Fin.append_left] at h
      exact absurd h.symm (key j i t' t ht' ht)
    | right j =>
      rw [Fin.append_right, Fin.append_right] at h
      obtain ⟨rfl, htt⟩ := StackBand.endPoints_injective c c hw.ne' i j t t' h
      exact ⟨rfl, htt⟩

/-- The one lower framed point of a cup beside a strand is the lower end of the strand: moved up
by `2` and run through backwards it is the upper framed point of the strand. -/
theorem exists_points_eq_of_lower (c₁ c₂ c w : ℝ) (i : Fin (2 + 2))
    (hi : ∀ t ∈ Icc (-1 : ℝ) 1,
      Fin.append ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] (points c w)
        i t 1 = -1) :
    ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, points c w j t =
      !₂[0, 1, Fin.append ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]]
        (points c w) i (-t) 2] := by
  have h0 := hi 0 ⟨by norm_num, by norm_num⟩
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, (endPoints_apply c₁ c₂ w i 0).2] at h0
    norm_num at h0
  | right i =>
    rw [Fin.append_right, points_apply_one] at h0
    have hi1 : i = 1 := by
      by_contra hne
      have : i = 0 := by omega
      rw [if_pos this] at h0
      norm_num at h0
    subst hi1
    refine ⟨0, fun t _ => ?_⟩
    rw [Fin.append_right]
    ext l
    fin_cases l <;> simp [points]

/-- The upper framed point of the strand, moved down by `2` and run through backwards, is the
lower framed point of a cup beside the strand. -/
theorem exists_appendPoints_eq_of_upper (c₁ c₂ c w : ℝ) (j : Fin 2)
    (hj : ∀ t ∈ Icc (-1 : ℝ) 1, points c w j t 1 = 1) :
    ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      Fin.append ![fun t => !₂[0, 1, c₁ + w * t], fun t => !₂[0, 1, c₂ - w * t]] (points c w)
        i t = !₂[0, -1, points c w j (-t) 2] := by
  have h0 := hj 0 ⟨by norm_num, by norm_num⟩
  rw [points_apply_one] at h0
  have hj0 : j = 0 := by
    by_contra hne
    rw [if_neg hne] at h0
    norm_num at h0
  subst hj0
  refine ⟨Fin.natAdd 2 1, fun t _ => ?_⟩
  rw [Fin.append_right]
  ext l
  fin_cases l
  · simp [points]
  · simp [points]
  · simp [points]
    ring

end StackCup

end Skein
