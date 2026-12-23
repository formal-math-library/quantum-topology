/-
One-strand tangles that depend on parameters: the straight strand between two given end points,
and the strand with a hump of variable size. They serve as members of explicit smooth families of
tangles.
-/
import Canon.Lemmas.Tangle.OfStrands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set
open scoped ContDiff

namespace TangleB

/-! ### The straight strand between two end points -/

/-- The straight segment in the plane `y = 0` that descends from the point `(x₀, 0, h)` to the
point `(x₁, 0, 0)` at constant speed. -/
def slantCurve (x₀ x₁ h : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (x₀ + (x₁ - x₀) * t, 0, h * (1 - t))

/-- A straight segment is smooth. -/
theorem slantCurve_contDiff (x₀ x₁ h : ℝ) : ContDiff ℝ ∞ (slantCurve x₀ x₁ h) := by
  unfold slantCurve
  fun_prop

/-- The velocity of a straight segment. -/
theorem slantCurve_hasDerivAt (x₀ x₁ h t : ℝ) :
    HasDerivAt (slantCurve x₀ x₁ h) (x₁ - x₀, 0, -h) t := by
  have h1 : HasDerivAt (fun t : ℝ => x₀ + (x₁ - x₀) * t) (x₁ - x₀) t := by
    simpa using ((hasDerivAt_id' t).const_mul (x₁ - x₀)).const_add x₀
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have h3 : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) t := by
    simpa using ((hasDerivAt_id' t).const_sub 1).const_mul h
  exact h1.prodMk (h2.prodMk h3)

/-- The velocity of a straight segment. -/
theorem deriv_slantCurve (x₀ x₁ h t : ℝ) : deriv (slantCurve x₀ x₁ h) t = (x₁ - x₀, 0, -h) :=
  (slantCurve_hasDerivAt x₀ x₁ h t).deriv

/-- A straight segment of non-zero height is nowhere stationary. -/
theorem deriv_slantCurve_ne_zero (x₀ x₁ t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    deriv (slantCurve x₀ x₁ h) t ≠ 0 := by
  rw [deriv_slantCurve]
  intro h0
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.snd_zero] at hz
  exact hh (neg_eq_zero.mp hz)

/-- Two straight segments of the same non-zero height meet only at equal parameters. -/
theorem slantCurve_eq_param {x₀ x₁ x₀' x₁' h s t : ℝ} (hh : h ≠ 0)
    (hst : slantCurve x₀ x₁ h s = slantCurve x₀' x₁' h t) : s = t := by
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
  simp only [slantCurve] at hz
  have h2 : 1 - s = 1 - t := mul_left_cancel₀ hh hz
  linarith

/-- The initial point of a straight segment. -/
theorem slantCurve_zero (x₀ x₁ h : ℝ) : slantCurve x₀ x₁ h 0 = (x₀, 0, h) := by
  simp [slantCurve]

/-- The final point of a straight segment. -/
theorem slantCurve_one (x₀ x₁ h : ℝ) : slantCurve x₀ x₁ h 1 = (x₁, 0, 0) := by
  simp [slantCurve]

/-- Between its end points a straight segment stays in the open box, when both end points lie
over the open interval `(0, w)`. -/
theorem slantCurve_mem_openBox {x₀ x₁ w h t : ℝ} (hh : 0 < h) (h₀ : x₀ ∈ Ioo (0 : ℝ) w)
    (h₁ : x₁ ∈ Ioo (0 : ℝ) w) (ht : t ∈ Ioo (0 : ℝ) 1) : slantCurve x₀ x₁ h t ∈ openBox w h := by
  obtain ⟨ht0, ht1⟩ := ht
  have e : x₀ + (x₁ - x₀) * t = (1 - t) * x₀ + t * x₁ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [slantCurve]
  · rw [e]
    nlinarith [h₀.1, h₁.1]
  · rw [e]
    nlinarith [h₀.2, h₁.2]
  · norm_num
  · norm_num
  · nlinarith
  · nlinarith

/-- The tangle with a single strand, in the box of width `w` and height `h`, that descends along
the straight segment from `(x₀, 0, h)` on the top line to `(x₁, 0, 0)` on the bottom line. For
`x₀ = x₁` it is a vertical strand. -/
def slantedStrand (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ) (h₀ : x₀ ∈ Ioo (0 : ℝ) w)
    (h₁ : x₁ ∈ Ioo (0 : ℝ) w) : TangleB 1 0 :=
  ofStrands w h hw hh (fun _ : Fin 1 => slantCurve x₀ x₁ h)
    (fun _ => slantCurve_contDiff x₀ x₁ h)
    (fun _ t _ => deriv_slantCurve_ne_zero x₀ x₁ t hh.ne')
    (fun i i' _ _ _ _ hst => ⟨Subsingleton.elim i i', slantCurve_eq_param hh.ne' hst⟩)
    (fun _ _ ht => slantCurve_mem_openBox hh h₀ h₁ ht)
    (fun _ => by
      rw [slantCurve_zero]
      exact ⟨h₀.1, h₀.2, rfl, Or.inr rfl⟩)
    (fun _ => by
      rw [slantCurve_one]
      exact ⟨h₁.1, h₁.2, rfl, Or.inl rfl⟩)

/-- The box of `TangleB.slantedStrand` has the given width. -/
@[simp] theorem slantedStrand_width (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) :
    (slantedStrand w h hw hh x₀ x₁ h₀ h₁).width = w := rfl

/-- The box of `TangleB.slantedStrand` has the given height. -/
@[simp] theorem slantedStrand_height (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) :
    (slantedStrand w h hw hh x₀ x₁ h₀ h₁).height = h := rfl

/-- The arc of `TangleB.slantedStrand` descends from `(x₀, 0, h)` to `(x₁, 0, 0)` along a straight
segment. -/
theorem slantedStrand_arc (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) (i : Fin 1) (t : ℝ) :
    (slantedStrand w h hw hh x₀ x₁ h₀ h₁).arc i t = (x₀ + (x₁ - x₀) * t, 0, h * (1 - t)) := rfl

/-! ### The strand with a hump of variable size -/

/-- The curve in the plane `y = 0` that descends from `(1/2, 0, h)` to `(1/2, 0, 0)` with an
S-shaped excursion of relative size `l`: for `l = 0` it is the vertical segment, and for `l = 1`
its height is not monotone. -/
noncomputable def humpCurve (h l : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + l / 4 * Real.sin (2 * Real.pi * t), 0,
    h * (1 - t) - l * (h / 2) * Real.sin (2 * Real.pi * t))

/-- A hump curve is smooth. -/
theorem humpCurve_contDiff (h l : ℝ) : ContDiff ℝ ∞ (humpCurve h l) := by
  unfold humpCurve
  fun_prop

/-- The velocity of a hump curve. -/
theorem humpCurve_hasDerivAt (h l t : ℝ) :
    HasDerivAt (humpCurve h l)
      (l / 4 * (2 * Real.pi * Real.cos (2 * Real.pi * t)), 0,
        -h - l * (h / 2) * (2 * Real.pi * Real.cos (2 * Real.pi * t))) t := by
  have hs : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
    have := ((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin
    simpa [mul_comm] using this
  have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + l / 4 * Real.sin (2 * Real.pi * t))
      (l / 4 * (2 * Real.pi * Real.cos (2 * Real.pi * t))) t :=
    (hs.const_mul (l / 4)).const_add (1 / 2)
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have h3 : HasDerivAt (fun t : ℝ => h * (1 - t) - l * (h / 2) * Real.sin (2 * Real.pi * t))
      (-h - l * (h / 2) * (2 * Real.pi * Real.cos (2 * Real.pi * t))) t := by
    have h4 : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) t := by
      simpa using ((hasDerivAt_id' t).const_sub 1).const_mul h
    exact h4.sub (hs.const_mul (l * (h / 2)))
  exact h1.prodMk (h2.prodMk h3)

/-- A hump curve of non-zero height is nowhere stationary. -/
theorem deriv_humpCurve_ne_zero (l t : ℝ) {h : ℝ} (hh : h ≠ 0) : deriv (humpCurve h l) t ≠ 0 := by
  rw [(humpCurve_hasDerivAt h l t).deriv]
  intro h0
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.fst_zero, Prod.snd_zero] at hx hz
  have e : l * (h / 2) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) =
      2 * h * (l / 4 * (2 * Real.pi * Real.cos (2 * Real.pi * t))) := by ring
  rw [e, hx] at hz
  apply hh
  linarith

/-- A hump curve of non-zero height is injective. -/
theorem humpCurve_injective (l : ℝ) {h : ℝ} (hh : h ≠ 0) : Function.Injective (humpCurve h l) := by
  intro s t hst
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
  simp only [humpCurve] at hx hz
  have e : ∀ u : ℝ, l * (h / 2) * Real.sin (2 * Real.pi * u) =
      2 * h * (l / 4 * Real.sin (2 * Real.pi * u)) := fun u => by ring
  rw [e s, e t] at hz
  have h1 : l / 4 * Real.sin (2 * Real.pi * s) = l / 4 * Real.sin (2 * Real.pi * t) := by linarith
  rw [h1] at hz
  have h2 : h * (1 - s) = h * (1 - t) := by linarith
  have h3 : 1 - s = 1 - t := mul_left_cancel₀ hh h2
  linarith

/-- The initial point of a hump curve. -/
theorem humpCurve_zero (h l : ℝ) : humpCurve h l 0 = (1 / 2, 0, h) := by
  simp [humpCurve]

/-- The final point of a hump curve. -/
theorem humpCurve_one (h l : ℝ) : humpCurve h l 1 = (1 / 2, 0, 0) := by
  simp [humpCurve]

/-- Between its end points a hump curve of relative size between `0` and `1` stays in the open
box of unit width. -/
theorem humpCurve_mem_openBox {h l t : ℝ} (hh : 0 < h) (hl : l ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : humpCurve h l t ∈ openBox 1 h := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hl0, hl1⟩ := hl
  have hpi := Real.pi_pos
  have hle := Real.sin_le_one (2 * Real.pi * t)
  have hge := Real.neg_one_le_sin (2 * Real.pi * t)
  have hneg : 1 / 2 ≤ t → Real.sin (2 * Real.pi * t) ≤ 0 := by
    intro h2
    have : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t - 2 * Real.pi) := by
      rw [Real.sin_sub_two_pi]
    rw [this]
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> nlinarith
  have hpos : t ≤ 1 / 2 → 0 ≤ Real.sin (2 * Real.pi * t) := by
    intro h2
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith
  have hprod : |l * Real.sin (2 * Real.pi * t)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hl0]
    exact mul_le_one₀ hl1 (abs_nonneg _) (Real.abs_sin_le_one _)
  obtain ⟨hp1, hp2⟩ := abs_le.mp hprod
  have ez : h * (1 - t) - l * (h / 2) * Real.sin (2 * Real.pi * t) =
      h * ((1 - t) - (l * Real.sin (2 * Real.pi * t)) / 2) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [humpCurve]
  · linarith
  · linarith
  · norm_num
  · norm_num
  · rw [ez]
    apply mul_pos hh
    rcases lt_or_ge t (1 / 2) with h2 | h2
    · linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hl0 (hneg h2)
      linarith
  · rw [ez]
    have : (1 - t) - (l * Real.sin (2 * Real.pi * t)) / 2 < 1 := by
      rcases lt_or_ge (1 / 2) t with h2 | h2
      · linarith
      · have := mul_nonneg hl0 (hpos h2)
        linarith
    nlinarith

/-- The tangle with a single strand, in the box of unit width and height `h`, that descends from
`(1/2, 0, h)` to `(1/2, 0, 0)` along the hump curve of relative size `l` between `0` and `1`. -/
noncomputable def humpedStrand (h : ℝ) (hh : 0 < h) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    TangleB 1 0 :=
  ofStrands 1 h one_pos hh (fun _ : Fin 1 => humpCurve h l)
    (fun _ => humpCurve_contDiff h l)
    (fun _ t _ => deriv_humpCurve_ne_zero l t hh.ne')
    (fun i i' _ _ _ _ hst => ⟨Subsingleton.elim i i', humpCurve_injective l hh.ne' hst⟩)
    (fun _ _ ht => humpCurve_mem_openBox hh hl ht)
    (fun _ => by
      rw [humpCurve_zero]
      exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)
    (fun _ => by
      rw [humpCurve_one]
      exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)

/-- The box of `TangleB.humpedStrand` has unit width. -/
@[simp] theorem humpedStrand_width (h : ℝ) (hh : 0 < h) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    (humpedStrand h hh l hl).width = 1 := rfl

/-- The box of `TangleB.humpedStrand` has the given height. -/
@[simp] theorem humpedStrand_height (h : ℝ) (hh : 0 < h) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    (humpedStrand h hh l hl).height = h := rfl

/-- The arc of `TangleB.humpedStrand`. -/
theorem humpedStrand_arc (h : ℝ) (hh : 0 < h) (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (i : Fin 1)
    (t : ℝ) : (humpedStrand h hh l hl).arc i t =
      (1 / 2 + l / 4 * Real.sin (2 * Real.pi * t), 0,
        h * (1 - t) - l * (h / 2) * Real.sin (2 * Real.pi * t)) := rfl

end TangleB
