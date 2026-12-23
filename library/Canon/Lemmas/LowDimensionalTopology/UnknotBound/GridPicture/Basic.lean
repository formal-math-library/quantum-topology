/-
Pictures of corner data: rounded rectilinear knot diagrams with levels.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Corners
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Diagram.Projection

/-!
# Pictures of corner data

Loose corner data `a`, `b` of period `n` give a closed rounded rectilinear curve with vertical
parts `[2q, 2q + 1]` and horizontal parts `[2p + 1, 2p + 2]`.  A sequence of levels, one for each
part, decides which branch passes over at a crossing of a vertical and a horizontal part: the one
of the higher level.  The pictures of the data are the plane diagrams obtained in this way.

* `LowDimensionalTopology.GridPicture.curve`, `level`: the plane curve and the height above it.
* `LowDimensionalTopology.GridPicture.IsLevels`: the levels separate the two parts of every crossing.
* `LowDimensionalTopology.GridPicture.IsPicture`: the pictures of corner data with levels.
* `LowDimensionalTopology.GridPicture.IsCrossingAt`, `sameParam_or_crossingAt`: the double points, each at
  fixed distance from the ends of its two parts, with the height equal to the levels there.
* `LowDimensionalTopology.GridPicture.exists_isPicture`: every data with levels have a picture.
-/

open Real Set Grid.RoundStair

open scoped ContDiff Manifold Real

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K c τ σ : ℝ} {a b : ℤ → ℝ} {lev : ℤ → ℝ} {q p : ℤ}

/-- The closed plane curve of the corner data, its corners rounded by `c`. -/
noncomputable def curve (n : ℕ) (a b : ℤ → ℝ) (c s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[stair a (shift c (s / (π / n))), stair b (shift c (s / (π / n) + 1))]

/-- A smooth function, `1` on the middle of the vertical parts and `0` on that of the horizontal
ones. -/
noncomputable def weight (c τ : ℝ) : ℝ :=
  smoothTransition (1 / 2 + sin (π * τ) / (2 * sin (π * c)))

/-- The height of the picture: on the middle of each part the level of this part. -/
noncomputable def level (lev : ℤ → ℝ) (c τ : ℝ) : ℝ :=
  weight c τ * stair (fun q => lev (2 * q)) (shift c τ) +
    (1 - weight c τ) * stair (fun q => lev (2 * q - 1)) (shift c (τ + 1))

/-- Levels of the `2n` parts that differ at every crossing. -/
structure IsLevels (n : ℕ) (a b lev : ℤ → ℝ) : Prop where
  periodic : ∀ m, lev (m + 2 * n) = lev m
  ne : ∀ q p, Crosses a b q p → lev (2 * q) ≠ lev (2 * p + 1)

/-- The diagram `D` is a picture of the corner data `a`, `b` with the levels `lev`: it is the
projection of a knot lying at the heights of the levels over the rounded curve of the data. -/
def IsPicture (n : ℕ) (a b lev : ℤ → ℝ) (D : Diagram.PlaneDiagram 1) : Prop :=
  ∃ (K c : ℝ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
    0 < n ∧ 0 < c ∧ IsSmall K c ∧ IsLoose n K a b ∧ IsLevels n a b lev ∧
      (∀ s, L 0 s = !₂[curve n a b c s 0, curve n a b c s 1, level lev c (s / (π / n))]) ∧
      D.IsProjectionOf L

/-- The parameters `τ` and `σ` are those of the crossing of the vertical part `q` with the
horizontal part `p`. -/
structure IsCrossingAt (c : ℝ) (a b : ℤ → ℝ) (q p : ℤ) (τ σ : ℝ) : Prop where
  crosses : Crosses a b q p
  mem_vertical : τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c)
  mem_horizontal : σ ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c)
  fst_vertical : stair a (shift c τ) = a q
  fst_horizontal : stair a (shift c σ) = a q
  snd_vertical : stair b (shift c (τ + 1)) = b (p + 1)
  snd_horizontal : stair b (shift c (σ + 1)) = b (p + 1)

/-- Where a moving staircase is far from both ends of its step, the parameter is not near the ends
of the part. -/
theorem mem_of_moving_far (hb : ∀ q, |b (q + 1) - b q| ≤ K) (hc : IsSmall K c)
    (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1)) (h1 : 3 / 4 ≤ |stair b (shift c (τ + 1)) - b q|)
    (h2 : 3 / 4 ≤ |stair b (shift c (τ + 1)) - b (q + 1)|) :
    τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c) := by
  obtain ⟨e, -, -⟩ := eq_moving (a := b) (q := q) hc
    (⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : τ + 1 ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
  obtain ⟨hc0, hc8, hcK⟩ := hc
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb q)
  rw [e, add_sub_cancel_left, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)] at h1
  rw [e, show ∀ x : ℝ, b q + (b (q + 1) - b q) * x - b (q + 1) =
      -((b (q + 1) - b q) * (1 - x)) from fun x => by ring, abs_neg, abs_mul,
    ← smoothTransition_one_sub, abs_of_nonneg (smoothTransition.nonneg _)] at h2
  have key : ∀ u, 3 / 4 ≤ |b (q + 1) - b q| * smoothTransition u → 2 * c < u := by
    intro u hu
    by_contra hle
    nlinarith [mul_le_mul (hb q) (smoothTransition_mono (not_lt.1 hle) (by linarith))
      (smoothTransition.nonneg u) hK]
  have hu1 := key _ h1
  have hu2 := key _ h2
  have hb1 := abs_le.1 (abs_shift_sub_le hc0 (τ + 1))
  exact ⟨by linarith, by linarith⟩

/-- A crossing of segments gives the parameters of a crossing of the curve. -/
theorem exists_isCrossingAt (h : IsLoose n K a b) (hc : IsSmall K c) (hc' : 0 < c)
    (hx : Crosses a b q p) : ∃ τ σ, IsCrossingAt c a b q p τ σ := by
  obtain ⟨h1, h2, h3, h4⟩ := h.one_le_abs hx
  obtain ⟨τ, σ, hτ, hσ, e1, e2, e3, e4, -⟩ := h.exists_double_point hc hc' hx
  refine ⟨τ, σ, hx, ?_, ?_, e1, e2, e3, e4⟩
  · exact mem_of_moving_far (fun q => (h.step_snd q).2) hc ⟨hτ.1.le, hτ.2.le⟩
      (by rw [e3]; linarith) (by rw [e3]; linarith)
  · have := mem_of_moving_far (q := p + 1) (τ := σ + 1) (fun q => (h.symm.step_snd q).2) hc
      ⟨by push_cast; linarith [hσ.1], by push_cast; linarith [hσ.2]⟩
      (by
        rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, e2]
        simp only [add_sub_cancel_right]
        linarith)
      (by
        rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, e2]
        simp only [add_sub_cancel_right]
        linarith)
    obtain ⟨i1, i2⟩ := this
    push_cast at i1 i2
    exact ⟨by linarith, by linarith⟩

theorem curve_apply_zero (n : ℕ) (a b : ℤ → ℝ) (c s : ℝ) :
    curve n a b c s 0 = stair a (shift c (s / (π / n))) := rfl

theorem curve_apply_one (n : ℕ) (a b : ℤ → ℝ) (c s : ℝ) :
    curve n a b c s 1 = stair b (shift c (s / (π / n) + 1)) := rfl

/-- Two equal parameters of the circle, in the time of the staircases. -/
theorem exists_eq_add_of_div (hn : 0 < n) {s t : ℝ} {j : ℤ}
    (hj : s / (π / n) - t / (π / n) = 2 * ((n * j : ℤ) : ℝ)) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  refine ⟨j, ?_⟩
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  push_cast at hj
  field_simp at hj
  nlinarith

/-- **The double points of the curve**: one point of the circle, or a crossing. -/
theorem sameParam_or_crossingAt (h : IsLoose n K a b) (hn : 0 < n) (hc : IsSmall K c)
    (hc' : 0 < c) {s t : ℝ} (he : curve n a b c s = curve n a b c t) :
    (∃ k : ℤ, s - t = k * (2 * π)) ∨ ∃ (q p : ℤ) (τ σ : ℝ),
      (s / (π / n) = τ ∧ t / (π / n) = σ ∨ t / (π / n) = τ ∧ s / (π / n) = σ) ∧
        IsCrossingAt c a b q p τ σ := by
  have hx : curve n a b c s 0 = curve n a b c t 0 := by rw [he]
  have hy : curve n a b c s 1 = curve n a b c t 1 := by rw [he]
  rw [curve_apply_zero, curve_apply_zero] at hx
  rw [curve_apply_one, curve_apply_one] at hy
  rcases h.same_or_crossing hc hc' hx hy with ⟨j, hj⟩ | ⟨q, p, τ, σ, hcase, hX, hτ, hσ, ex, ey⟩
  · exact Or.inl (exists_eq_add_of_div hn hj)
  obtain ⟨h1, h2, h3, h4⟩ := h.one_le_abs hX
  obtain ⟨rτ, -, -⟩ := eq_of_moving_near (a := a) (fun q => (h.step_snd q).2) hc
    ⟨hτ.1.le, hτ.2.le⟩ (by rw [ey]; linarith) (by rw [ey]; linarith)
  obtain ⟨rσ, -, -⟩ := eq_of_moving_near (a := b) (b := fun q => a (q - 1)) (τ := σ + 1)
    (q := p + 1) (fun q => (h.symm.step_snd q).2) hc
    ⟨by push_cast; linarith [hσ.1], by push_cast; linarith [hσ.2]⟩
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, ex]
      simp only [add_sub_cancel_right]
      linarith)
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, ex]
      simp only [add_sub_cancel_right]
      linarith)
  refine Or.inr ⟨q, p, τ, σ, hcase, hX, ?_, ?_, rτ, ex, ey, rσ⟩
  · exact mem_of_moving_far (fun q => (h.step_snd q).2) hc ⟨hτ.1.le, hτ.2.le⟩
      (by rw [ey]; linarith) (by rw [ey]; linarith)
  · have := mem_of_moving_far (q := p + 1) (τ := σ + 1) (fun q => (h.symm.step_snd q).2) hc
      ⟨by push_cast; linarith [hσ.1], by push_cast; linarith [hσ.2]⟩
      (by
        rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, ex]
        simp only [add_sub_cancel_right]
        linarith)
      (by
        rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, ex]
        simp only [add_sub_cancel_right]
        linarith)
    obtain ⟨i1, i2⟩ := this
    push_cast at i1 i2
    exact ⟨by linarith, by linarith⟩

/-- On the middle of a vertical part the sine is at least that of the rounding, and on the middle
of a horizontal part at most its negative. -/
theorem sin_bounds (hc : IsSmall K c) {m : ℤ} {x : ℝ}
    (hx : x ∈ Icc (2 * (m : ℝ) + c) (2 * m + 1 - c)) :
    sin (π * c) ≤ sin (π * x) ∧ sin (π * (x + 1)) ≤ -sin (π * c) := by
  have e : sin (π * x) = sin (π * (x - 2 * m)) := by
    rw [show π * (x - 2 * (m : ℝ)) = π * x - (m : ℝ) * (2 * π) by ring, sin_sub_int_mul_two_pi]
  have hv : sin (π * c) ≤ sin (π * x) := by
    rw [e]
    rcases le_total (x - 2 * (m : ℝ)) (1 / 2) with g | g
    · refine sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_ <;>
        nlinarith [pi_pos, hc.1, hx.1]
    · rw [← sin_pi_sub (π * (x - 2 * m))]
      refine sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_ <;>
        nlinarith [pi_pos, hc.1, hx.2]
  refine ⟨hv, ?_⟩
  rw [mul_add, mul_one, sin_add_pi]
  linarith

/-- The sine of the rounding is positive. -/
theorem sin_pi_mul_pos (hc : IsSmall K c) (hc' : 0 < c) : 0 < sin (π * c) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos, hc.2.1])

/-- On the middle of a vertical part the height is the level of this part. -/
theorem level_vertical (hc : IsSmall K c) (hc' : 0 < c)
    (hτ : τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c)) : level lev c τ = lev (2 * q) := by
  have hs := sin_pi_mul_pos hc hc'
  have hw : weight c τ = 1 := smoothTransition.one_of_one_le (by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * sin (π * c) by linarith)).2
      (show (1 / 2 : ℝ) * (2 * sin (π * c)) ≤ sin (π * τ) by linarith [(sin_bounds hc hτ).1])
    linarith)
  obtain ⟨g1, g2⟩ := abs_le.1 (abs_shift_sub_le hc.1 τ)
  rw [level, hw, stair_of_mem_Icc _ (q := q) (by linarith [hτ.1]) (by linarith [hτ.2])]
  ring

/-- On the middle of a horizontal part the height is the level of this part. -/
theorem level_horizontal (hc : IsSmall K c) (hc' : 0 < c)
    (hσ : σ ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c)) :
    level lev c σ = lev (2 * p + 1) := by
  have hs := sin_pi_mul_pos hc hc'
  have h2 := (sin_bounds hc (m := p) (x := σ - 1)
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).2
  rw [sub_add_cancel] at h2
  have hw : weight c σ = 0 := smoothTransition.zero_of_nonpos (by
    have := (div_le_iff₀ (show (0 : ℝ) < 2 * sin (π * c) by linarith)).2
      (show sin (π * σ) ≤ (-(1 / 2) : ℝ) * (2 * sin (π * c)) by linarith)
    linarith)
  obtain ⟨g1, g2⟩ := abs_le.1 (abs_shift_sub_le hc.1 (σ + 1))
  rw [level, hw, zero_mul, sub_zero, one_mul, zero_add,
    stair_of_mem_Icc _ (q := p + 1) (by push_cast; linarith [hσ.1])
      (by push_cast; linarith [hσ.2])]
  congr 1
  ring

/-- At a crossing the two heights are the levels of the parts. -/
theorem IsCrossingAt.level_eq (h : IsCrossingAt c a b q p τ σ) (hc : IsSmall K c) (hc' : 0 < c) :
    level lev c τ = lev (2 * q) ∧ level lev c σ = lev (2 * p + 1) :=
  ⟨level_vertical hc hc' h.mem_vertical, level_horizontal hc hc' h.mem_horizontal⟩

/-- At a crossing the velocities are along the two segments and do not vanish. -/
theorem IsCrossingAt.exists_hasDerivAt (h : IsLoose n K a b) (hx : IsCrossingAt c a b q p τ σ)
    (hc : IsSmall K c) (hc' : 0 < c) :
    HasDerivAt (fun t => stair a (shift c t)) 0 τ ∧
      HasDerivAt (fun t => stair b (shift c (t + 1))) 0 σ ∧
      (∃ D, HasDerivAt (fun t => stair b (shift c (t + 1))) D τ ∧ 0 < (b (q + 1) - b q) * D) ∧
      ∃ D, HasDerivAt (fun t => stair a (shift c t)) D σ ∧ 0 < (a (p + 1) - a p) * D := by
  obtain ⟨h1, h2, h3, h4⟩ := h.one_le_abs hx.crosses
  obtain ⟨i1, i2⟩ := hx.mem_vertical
  obtain ⟨j1, j2⟩ := hx.mem_horizontal
  obtain ⟨-, dτ, -⟩ := eq_of_moving_near (a := a) (q := q) (fun q => (h.step_snd q).2) hc
    (⟨by linarith, by linarith⟩ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1))
        (by rw [hx.snd_vertical]; linarith)
    (by rw [hx.snd_vertical]; linarith)
  obtain ⟨-, dσ, -⟩ := eq_of_moving_near (a := b) (b := fun q => a (q - 1)) (τ := σ + 1)
    (q := p + 1) (fun q => (h.symm.step_snd q).2) hc
    ⟨by push_cast; linarith, by push_cast; linarith⟩
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, hx.fst_horizontal]
      simp only [add_sub_cancel_right]
      linarith)
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, hx.fst_horizontal]
      simp only [add_sub_cancel_right]
      linarith)
  obtain ⟨D1, hD1, hD1'⟩ := exists_hasDerivAt_moving hc hc'
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_snd q).1)))
    (⟨by linarith, by linarith⟩ : τ + 1 ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
  obtain ⟨D2, hD2, hD2'⟩ := exists_hasDerivAt_moving hc hc'
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_fst p).1)))
    (⟨by linarith, by linarith⟩ : σ ∈ Icc (2 * (p : ℝ) + 1) (2 * p + 2))
  exact ⟨dτ, dσ.comp_add_const σ 1, ⟨D1, hD1.comp_add_const τ 1, hD1'⟩, D2, hD2, hD2'⟩

/-- The derivative of the curve, from those of the two staircases. -/
theorem hasDerivAt_curve {X Y s : ℝ}
    (hX : HasDerivAt (fun t => stair a (shift c t)) X (s / (π / n)))
    (hY : HasDerivAt (fun t => stair b (shift c (t + 1))) Y (s / (π / n))) :
    HasDerivAt (curve n a b c) !₂[X * (π / n)⁻¹, Y * (π / n)⁻¹] s := by
  have hd := (hasDerivAt_id s).div_const (π / n)
  have e : HasDerivAt (fun t : ℝ => t / (π / n)) (π / n)⁻¹ s := by simpa using hd
  have hv : HasDerivAt
      (fun t => ![stair a (shift c (t / (π / n))), stair b (shift c (t / (π / n) + 1))])
      ![X * (π / n)⁻¹, Y * (π / n)⁻¹] s := hasDerivAt_pi.2 fun i => by
    fin_cases i
    exacts [hX.comp s e, hY.comp (h₂ := fun u => stair b (shift c (u + 1))) s e]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s hv

/-- The curve is smooth, together in the rounding and in the parameter. -/
theorem contDiff_curve : ContDiff ℝ ∞ fun x : ℝ × ℝ => curve n a b x.1 x.2 := by
  have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 / (π / n) := contDiff_snd.div_const _
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact (contDiff_stair _).comp (contDiff_shift.comp (contDiff_fst.prodMk ht))
  · exact (contDiff_stair _).comp
      (contDiff_shift.comp (contDiff_fst.prodMk (ht.add contDiff_const)))

/-- The curve has period `2π`. -/
theorem periodic_curve (h : IsLoose n K a b) (hn : 0 < n) (c : ℝ) :
    Function.Periodic (curve n a b c) (2 * π) := by
  intro s
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs := h.stair_shift_eq c (s / (π / n)) 1
  have e : (s + 2 * π) / (π / n) = s / (π / n) + 2 * (((n : ℤ) * 1 : ℤ) : ℝ) := by
    push_cast
    field_simp
  simp only [curve, e, hs.1, hs.2]

/-- The height has period `2n`. -/
theorem periodic_level (hl : ∀ m, lev (m + 2 * n) = lev m) (c τ : ℝ) :
    level lev c (τ + 2 * n) = level lev c τ := by
  have h1 : ∀ q : ℤ, lev (2 * (q + n)) = lev (2 * q) := fun q => by rw [mul_add, hl]
  have h2 : ∀ q : ℤ, lev (2 * (q + n) - 1) = lev (2 * q - 1) := fun q => by
    rw [show 2 * (q + (n : ℤ)) - 1 = 2 * q - 1 + 2 * n by ring, hl]
  have e := fun x => shift_add_two_mul c x (n : ℤ)
  push_cast at e
  have hw : weight c (τ + 2 * n) = weight c τ := by
    rw [weight, weight, show π * (τ + 2 * (n : ℝ)) = π * τ + ((n : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, sin_add_int_mul_two_pi]
  have k1 := stair_add (fun q => lev (2 * q)) (p := (n : ℤ)) h1 (shift c τ)
  have k2 := stair_add (fun q => lev (2 * q - 1)) (p := (n : ℤ)) h2 (shift c (τ + 1))
  push_cast at k1 k2
  rw [level, level, hw, e, add_right_comm, e, k1, k2]

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_curve_ne_zero (h : IsLoose n K a b) (hn : 0 < n) (hc : IsSmall K c) (hc' : 0 < c)
    (s : ℝ) : deriv (curve n a b c) s ≠ 0 := by
  have hsc : (π / n)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))
  have hX := ((((contDiff_stair a).differentiable (by simp)) (shift c (s / (π / n)))).hasDerivAt
    |>.comp (s / (π / n)) (hasDerivAt_shift c _))
  have hY := ((((contDiff_stair b).differentiable (by simp)) (shift c (s / (π / n) + 1))).hasDerivAt
    |>.comp (s / (π / n) + 1) (hasDerivAt_shift c _)).comp_add_const (s / (π / n)) 1
  intro h0
  rw [(hasDerivAt_curve hX hY).deriv] at h0
  obtain ⟨q, hq | hq⟩ := Grid.RoundStair.exists_part (s / (π / n))
  · obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := b) (q := q) hc hc'
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_snd q).1)))
      (τ := s / (π / n) + 1) ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply] at h1
    rw [hY.unique (hD.comp_add_const _ 1), mul_eq_zero, or_iff_left hsc] at h1
    simp [h1] at hD'
  · obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := a) (q := q) hc hc'
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_fst q).1))) hq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h1
    rw [hX.unique hD, mul_eq_zero, or_iff_left hsc] at h1
    simp [h1] at hD'

/-- **The curve is in general position.** -/
theorem isGeneric_curve (h : IsLoose n K a b) (hn : 0 < n) (hc : IsSmall K c) (hc' : 0 < c) :
    Reidemeister.IsGeneric (2 * π) fun _ : Fin 1 => curve n a b c where
  period_pos := by positivity
  contDiff _ := ((contDiff_curve.comp (contDiff_const.prodMk contDiff_id)).of_le (m := 1)
    (by exact_mod_cast le_top) :)
  periodic _ := periodic_curve h hn c
  deriv_ne_zero _ := deriv_curve_ne_zero h hn hc hc'
  transversal i j s t hst := by
    rcases sameParam_or_crossingAt h hn hc hc' hst.1 with hk | ⟨q, p, τ, σ, hcase, hx⟩
    · exact absurd ⟨Subsingleton.elim i j, hk⟩ hst.2
    obtain ⟨dX, dY, ⟨Dv, hDv, hDv'⟩, Dh, hDh, hDh'⟩ := hx.exists_hasDerivAt h hc hc'
    have hsc : (π / n)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    · rw [← e1] at dX hDv
      rw [← e2] at dY hDh
      show Diagram.planeDet (deriv (curve n a b c) s) (deriv (curve n a b c) t) ≠ 0
      rw [(hasDerivAt_curve dX hDv).deriv, (hasDerivAt_curve hDh dY).deriv, Diagram.planeDet]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
        mul_zero, zero_sub, sub_zero, neg_ne_zero, mul_ne_zero_iff, hsc, ne_eq, not_false_eq_true,
        and_true]
      constructor <;> intro e <;> simp [e] at hDv' hDh'
  no_triple i j k s t u h1 h2 := by
    rcases sameParam_or_crossingAt h hn hc hc' h1 with g1 | ⟨q, p, τ, σ, c1, x1⟩
    · exact Or.inl ⟨Subsingleton.elim i j, g1⟩
    rcases sameParam_or_crossingAt h hn hc hc' h2 with g2 | ⟨q', p', τ', σ', c2, x2⟩
    · exact Or.inr (Or.inl ⟨Subsingleton.elim j k, g2⟩)
    rcases sameParam_or_crossingAt h hn hc hc' (h1.trans h2) with g3 | ⟨q'', p'', τ'', σ'', c3, x3⟩
    · exact Or.inr (Or.inr ⟨Subsingleton.elim i k, g3⟩)
    -- a parameter is never on both kinds of part
    have excl : ∀ {q p : ℤ} {x : ℝ}, x ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c) →
        x ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c) → False := by
      intro q p x hv hh
      rcases le_or_gt q p with g | g
      · have : (q : ℝ) ≤ p := by exact_mod_cast g
        linarith [hv.2, hh.1]
      · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast g
        linarith [hv.1, hh.2]
    obtain ⟨-, v1, w1, -⟩ := x1
    obtain ⟨-, v2, w2, -⟩ := x2
    obtain ⟨-, v3, w3, -⟩ := x3
    rcases c1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases c2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rcases c3 with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> subst a1 b1 a2 b2 a3 b3 <;>
      first
      | exact (excl v1 w2).elim
      | exact (excl v2 w1).elim
      | exact (excl v1 w3).elim
      | exact (excl v3 w1).elim
      | exact (excl v2 w3).elim
      | exact (excl v3 w2).elim

/-- The knot at the heights of the levels over the curve. -/
theorem exists_link (h : IsLoose n K a b) (hl : IsLevels n a b lev) (hn : 0 < n)
    (hc : IsSmall K c) (hc' : 0 < c) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ s, L 0 s = !₂[curve n a b c s 0, curve n a b c s 1, level lev c (s / (π / n))] := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s => !₂[curve n a b c s 0, curve n a b c s 1, level lev c (s / (π / n))] with hγ
  have hproj : (fun s => Diagram.vertProj (γ s)) = curve n a b c := by
    funext s
    ext i
    fin_cases i <;> rfl
  have hcd : ContDiff ℝ ∞ (curve n a b c) :=
    ((contDiff_curve.comp (contDiff_const.prodMk contDiff_id)) :)
  have hsm : ContDiff ℝ ∞ γ := by
    have ht : ContDiff ℝ ∞ fun s : ℝ => s / (π / n) := contDiff_id.div_const _
    have hsh : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun s => shift c (f s) :=
      fun hf => contDiff_shift.comp (contDiff_const.prodMk hf)
    have hw : ContDiff ℝ ∞ fun s : ℝ => weight c (s / (π / n)) :=
      smoothTransition.contDiff.comp
        (contDiff_const.add ((contDiff_sin.comp (contDiff_const.mul ht)).div_const _))
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_euclidean.1 hcd 0
    · exact contDiff_euclidean.1 hcd 1
    · exact (hw.mul ((contDiff_stair _).comp (hsh ht))).add
        ((contDiff_const.sub hw).mul ((contDiff_stair _).comp (hsh (ht.add contDiff_const))))
  have hper : Function.Periodic γ (2 * π) := by
    intro s
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [hγ, periodic_curve h hn c s]
    rw [show (s + 2 * π) / (π / n) = s / (π / n) + 2 * n by field_simp, periodic_level hl.periodic]
  have hder : ∀ s, deriv γ s ≠ 0 := by
    intro s h0
    refine deriv_curve_ne_zero h hn hc hc' s ?_
    rw [← hproj, Diagram.deriv_vertProj_comp (hsm.differentiable (by simp) s), h0]
    ext i
    fin_cases i <;> rfl
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π) := by
    intro s t hst
    have hp : curve n a b c s = curve n a b c t := by rw [← hproj]; simp only [hst]
    have hz : level lev c (s / (π / n)) = level lev c (t / (π / n)) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hst
    rcases sameParam_or_crossingAt h hn hc hc' hp with hk | ⟨q, p, τ, σ, hcase, hx⟩
    · exact hk
    · obtain ⟨l1, l2⟩ := hx.level_eq (lev := lev) hc hc'
      refine absurd ?_ (hl.ne q p hx.crosses)
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, l1, l2] at hz
      · exact hz
      · exact hz.symm
  exact ⟨Knot.Link.ofContDiff (fun _ => γ) (fun _ => hsm) (fun _ => hper) (fun _ => hder)
    (fun i j s t hst => ⟨Subsingleton.elim i j, hinj s t hst⟩),
    fun _ => Knot.Link.ofContDiff_apply ..⟩

/-- The projection of a link over the curve is the curve. -/
theorem vertProj_eq_curve
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ s, L 0 s = !₂[curve n a b c s 0, curve n a b c s 1, level lev c (s / (π / n))])
    (i : Fin 1) (s : ℝ) : Diagram.vertProj (L i s) = curve n a b c s := by
  rw [Subsingleton.elim i 0, hL]
  ext j
  fin_cases j <;> rfl

/-- **Pictures exist.** -/
theorem exists_isPicture (h : IsLoose n K a b) (hl : IsLevels n a b lev) (hn : 0 < n) :
    ∃ D, IsPicture n a b lev D := by
  obtain ⟨c₀, hc₀, hsmall⟩ := exists_isSmall K
  obtain ⟨L, hL⟩ := exists_link h hl hn (hsmall c₀ hc₀.le le_rfl) hc₀
  obtain ⟨D, hD⟩ := Diagram.exists_isProjectionOf_of_isGeneric L (by
    simpa only [vertProj_eq_curve hL] using isGeneric_curve h hn (hsmall c₀ hc₀.le le_rfl) hc₀)
  exact ⟨D, K, c₀, L, hn, hc₀, hsmall c₀ hc₀.le le_rfl, h, hl, hL, hD⟩

/-- In a picture the part of the higher level passes over. -/
theorem IsPicture.exists_isOver_iff {D : Diagram.PlaneDiagram 1}
    (hD : IsPicture n a b lev D) : ∃ K c, 0 < c ∧ IsSmall K c ∧ IsLoose n K a b ∧
      (∀ s, D 0 s = curve n a b c s) ∧ ∀ q p τ σ, IsCrossingAt c a b q p τ σ →
        ((D.IsOver 0 (τ * (π / n)) ↔ lev (2 * p + 1) < lev (2 * q)) ∧
          (D.IsOver 0 (σ * (π / n)) ↔ lev (2 * q) < lev (2 * p + 1))) := by
  obtain ⟨K, c, L, hn, hc', hc, h, -, hL, hp, ho⟩ := hD
  have hcur : ∀ s, D 0 s = curve n a b c s := fun s => by rw [hp, vertProj_eq_curve hL]
  refine ⟨K, c, hc', hc, h, hcur, fun q p τ σ hx => ?_⟩
  have hd : π / n ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  have heq : D 0 (τ * (π / n)) = D 0 (σ * (π / n)) := by
    rw [hcur, hcur, curve, curve, mul_div_cancel_right₀ _ hd, mul_div_cancel_right₀ _ hd,
      hx.fst_vertical, hx.fst_horizontal, hx.snd_vertical, hx.snd_horizontal]
  have hne : ∀ u v : ℝ, (u = τ ∧ v = σ ∨ u = σ ∧ v = τ) →
      ¬ Diagram.SameParam (0 : Fin 1) 0 (u * (π / n)) (v * (π / n)) := by
    rintro u v huv ⟨-, k, hk⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have e : u - v = 2 * (((n : ℤ) * k : ℤ) : ℝ) := by
      push_cast
      field_simp at hk
      nlinarith [pi_pos]
    have par : ∀ m : ℤ, τ ≠ σ + 2 * (m : ℝ) := by
      intro m hm
      rcases le_or_gt q (p + m) with g | g
      · have : (q : ℝ) ≤ p + m := by exact_mod_cast g
        linarith [hx.mem_vertical.2, hx.mem_horizontal.1]
      · have : (p : ℝ) + m + 1 ≤ q := by exact_mod_cast g
        linarith [hx.mem_vertical.1, hx.mem_horizontal.2]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact par ((n : ℤ) * k) (by linarith)
    · exact par (-((n : ℤ) * k)) (by push_cast at e ⊢; linarith)
  obtain ⟨l1, l2⟩ := hx.level_eq (lev := lev) hc hc'
  constructor
  · rw [ho 0 0 _ _ heq (hne _ _ (Or.inl ⟨rfl, rfl⟩)), hL, hL]
    simp [mul_div_cancel_right₀ _ hd, l1, l2]
  · rw [ho 0 0 _ _ heq.symm (hne _ _ (Or.inr ⟨rfl, rfl⟩)), hL, hL]
    simp [mul_div_cancel_right₀ _ hd, l1, l2]

end LowDimensionalTopology.GridPicture
