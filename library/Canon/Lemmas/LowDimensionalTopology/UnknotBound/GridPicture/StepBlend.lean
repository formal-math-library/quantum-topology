/-
Blending a rounded picture with the same picture with a step inserted in its last part.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.StepStair
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.NearPeriod

/-!
# Inserting a step: the blended curves

Spread corner data `a`, `b` of period `n` and data `a'`, `b'` of period `n + 1` that differ from
them only by a small step inserted in the last horizontal segment: the linear interpolation of the
two rounded curves, the second one read on the clock of the first, is a near curve of `a`, `b`.

* `LowDimensionalTopology.GridPicture.IsStepData`, `IsStepTiming`: the hypotheses.
* `LowDimensionalTopology.GridPicture.blend`: the interpolation.
* `LowDimensionalTopology.GridPicture.IsStepData.isNearCurve_blend`: it is a near curve.
-/

open Real Set Grid.RoundStair

open scoped ContDiff Real

namespace LowDimensionalTopology.GridPicture

/-- The data `a'`, `b'` are `a`, `b` with a small step inserted in the last horizontal segment. -/
structure IsStepData (n : ℕ) (K : ℝ) (a b a' b' : ℤ → ℝ) : Prop where
  spread : IsSpread n a b
  old : IsLoose n K a b
  new : IsLoose (n + 1) K a' b'
  fst_eq : ∀ q : ℤ, 0 ≤ q → q < n → a' q = a q
  snd_eq : ∀ q : ℤ, 1 ≤ q → q < n → b' q = b q
  between : Strictly (a' n) (a (n - 1)) (a n)
  band_first : |b' 0 - b 0| ≤ 3 / 2
  band_last : |b' n - b 0| ≤ 3 / 2

/-- Roundings and windows suited to the clock `ψ` of an inserted step. -/
structure IsStepTiming (n : ℕ) (K c c₀ η : ℝ) (ψ : ℝ → ℝ) : Prop where
  small_eta : IsSmall K η
  small_window : IsSmall K c₀
  small : IsSmall K c
  pos : 0 < c
  lt_window : c < c₀
  le_eta : c₀ ≤ η
  contDiff : ContDiff ℝ ∞ ψ
  deriv_pos : ∀ τ, 0 < deriv ψ τ
  period : ∀ (τ : ℝ) (j : ℤ), ψ (τ + 2 * ((n * j : ℤ) : ℝ)) =
    ψ τ + 2 * (((n + 1 : ℕ) * j : ℤ) : ℝ)
  knot : ∀ k : ℤ, 0 ≤ k → k ≤ 4 * (n : ℤ) - 2 → ψ (k / 2) = k / 2
  middle : ψ (2 * n - 1 / 2) = 2 * n + 1 / 2
  last : ψ (2 * n) = 2 * n + 2
  window : ∀ k : ℤ, 0 ≤ k → k ≤ 2 * n → ψ (k + c₀) ≤ ψ k + η ∧ ψ k + c < ψ (k + c₀) ∧
    ψ k - η ≤ ψ (k - c₀) ∧ ψ (k - c₀) < ψ k - c

/-- The interpolation between the staircase of `f` and, on the clock `ψ`, that of `g`. -/
noncomputable def blend (c : ℝ) (ψ : ℝ → ℝ) (f g : ℤ → ℝ) (e u τ : ℝ) : ℝ :=
  (1 - u) * stair f (shift c (τ + e)) + u * stair g (shift c (ψ τ + e))

variable {n : ℕ} {K c c₀ η u τ e : ℝ} {ψ : ℝ → ℝ} {a b a' b' f g : ℤ → ℝ} {q : ℤ}

/-- A rounded staircase is smooth. -/
theorem contDiff_stair_shift (f : ℤ → ℝ) (c : ℝ) : ContDiff ℝ ∞ fun t => stair f (shift c t) :=
  (contDiff_stair f).comp (contDiff_shift.comp (contDiff_const.prodMk contDiff_id))

/-- The interpolation is smooth. -/
theorem contDiff_blend (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (f g : ℤ → ℝ) (e u : ℝ) :
    ContDiff ℝ ∞ (blend c ψ f g e u) :=
  (contDiff_const.mul ((contDiff_stair_shift f c).comp (contDiff_id.add contDiff_const))).add
    (contDiff_const.mul ((contDiff_stair_shift g c).comp (hψ.add contDiff_const)))

/-- The velocity of the interpolation. -/
theorem deriv_blend (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) (f g : ℤ → ℝ) (e u τ : ℝ) :
    deriv (blend c ψ f g e u) τ = (1 - u) * deriv (fun t => stair f (shift c t)) (τ + e) +
      u * (deriv (fun t => stair g (shift c t)) (ψ τ + e) * deriv ψ τ) := by
  have d : ∀ (f : ℤ → ℝ) (x : ℝ), HasDerivAt (fun t => stair f (shift c t))
      (deriv (fun t => stair f (shift c t)) x) x := fun f x =>
    ((contDiff_stair_shift f c).differentiable (by simp) x).hasDerivAt
  have h1 := ((d f (τ + e)).comp_add_const τ e).const_mul (1 - u)
  have h2 := ((d g (ψ τ + e)).comp τ
    ((hψ.differentiable (by simp) τ).hasDerivAt.add_const e)).const_mul u
  exact (h1.add h2).deriv

/-- A sign common to two numbers is that of their convex combinations. -/
theorem mix_nonneg {s D E w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : 0 < w) (hD : 0 ≤ s * D)
    (hE : 0 ≤ s * E) : 0 ≤ s * ((1 - u) * D + u * (E * w)) := by
  have h1 := mul_nonneg (sub_nonneg.2 hu.2) hD
  have h2 := mul_nonneg (mul_nonneg hu.1 hw.le) hE
  linarith

/-- A strict sign common to two numbers is that of their convex combinations. -/
theorem mix_pos {s D E w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : 0 < w) (hD : 0 < s * D)
    (hE : 0 < s * E) : 0 < s * ((1 - u) * D + u * (E * w)) := by
  rcases hu.1.eq_or_lt with rfl | h0
  · linarith
  · have h1 := mul_nonneg (sub_nonneg.2 hu.2) hD.le
    have h2 := mul_pos (mul_pos h0 hw) hE
    linarith

/-- A sign passes to a step of the same sign. -/
theorem sign_transfer {s d D : ℝ} (hsd : 0 < s * d) (hD : 0 ≤ d * D) : 0 ≤ s * D := by
  have hd : d ≠ 0 := right_ne_zero_of_mul hsd.ne'
  by_contra hlt
  nlinarith [mul_pos hsd (neg_pos.2 (not_le.1 hlt)), mul_nonneg (mul_self_nonneg s) hD]

/-- A strict sign passes to a step of the same sign. -/
theorem sign_transfer_pos {s d D : ℝ} (hsd : 0 < s * d) (hD : 0 < d * D) : 0 < s * D := by
  refine (sign_transfer hsd hD.le).lt_of_ne fun e => ?_
  rcases mul_eq_zero.1 e.symm with g | g
  · simp [g] at hsd
  · simp [g] at hD

/-- At least half of a step done, or at most half. -/
theorem half_bounds {d Z : ℝ} :
    (d * Z ≤ -(d * d / 2) → (0 < d → Z ≤ -(d / 2)) ∧ (d < 0 → -(d / 2) ≤ Z)) ∧
      (d * d / 2 ≤ d * Z → (0 < d → d / 2 ≤ Z) ∧ (d < 0 → Z ≤ d / 2)) := by
  refine ⟨fun h => ⟨fun g => ?_, fun g => ?_⟩, fun h => ⟨fun g => ?_, fun g => ?_⟩⟩ <;> nlinarith

namespace IsStepTiming

theorem strictMono (T : IsStepTiming n K c c₀ η ψ) : StrictMono ψ :=
  strictMono_of_deriv_pos T.deriv_pos

theorem mapsTo (T : IsStepTiming n K c c₀ η ψ) {x y x' y' : ℝ} (hx : ψ x = x') (hy : ψ y = y')
    (hτ : τ ∈ Icc x y) : ψ τ ∈ Icc x' y' :=
  ⟨hx ▸ T.strictMono.monotone hτ.1, hy ▸ T.strictMono.monotone hτ.2⟩

/-- The clock at the ends and the middle of a vertical part. -/
theorem knot_vertical (T : IsStepTiming n K c c₀ η ψ) (h0 : 0 ≤ q) (h1 : q < n) :
    ψ (2 * q) = 2 * q ∧ ψ (2 * q + 1 / 2) = 2 * q + 1 / 2 ∧ ψ (2 * q + 1) = 2 * q + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · convert T.knot (4 * q) (by omega) (by omega) using 2 <;> push_cast <;> ring
  · convert T.knot (4 * q + 1) (by omega) (by omega) using 2 <;> push_cast <;> ring
  · convert T.knot (4 * q + 2) (by omega) (by omega) using 2 <;> push_cast <;> ring

/-- The clock at the end of a horizontal part before the last. -/
theorem knot_horizontal (T : IsStepTiming n K c c₀ η ψ) (h0 : 0 ≤ q) (h1 : q + 1 < n) :
    ψ (2 * q + 2) = 2 * q + 2 := by
  convert T.knot (4 * q + 4) (by omega) (by omega) using 2 <;> push_cast <;> ring

end IsStepTiming

namespace IsStepData

variable (h : IsStepData n K a b a' b')
include h

theorem pos : 0 < n := two_pos.trans_le h.spread.two_le

theorem fst_wrap : a' (n + 1) = a n ∧ a' (-1) = a' n := by
  constructor
  · rw [show (n : ℤ) + 1 = 0 + ((n + 1 : ℕ) : ℤ) by push_cast; ring, h.new.periodic_fst,
      h.fst_eq 0 le_rfl (by exact_mod_cast h.pos), ← h.old.periodic_fst 0, zero_add]
  · rw [← h.new.periodic_fst (-1)]
    congr 1
    push_cast
    ring

theorem snd_wrap : b' (n + 1) = b' 0 ∧ b n = b 0 := by
  constructor
  · rw [show (n : ℤ) + 1 = 0 + ((n + 1 : ℕ) : ℤ) by push_cast; ring, h.new.periodic_snd]
  · rw [← h.old.periodic_snd 0, zero_add]

theorem snd_close (h0 : 0 ≤ q) (h1 : q ≤ n) : |b' q - b q| ≤ 3 / 2 := by
  rcases eq_or_lt_of_le h0 with rfl | g
  · exact h.band_first
  rcases eq_or_lt_of_le h1 with rfl | g'
  · rw [h.snd_wrap.2]
    exact h.band_last
  · rw [h.snd_eq q (by omega) g', sub_self, abs_zero]
    norm_num

theorem far_snd (q : ℤ) : 10 ≤ |b (q + 1) - b q| := by
  by_contra hlt
  have := Int.le_of_dvd one_pos (by simpa using h.spread.snd _ _ (not_le.1 hlt))
  have := h.spread.two_le
  omega

/-- The direction of the inserted step agrees with the segment. -/
theorem between_sign : 0 < (a n - a (n - 1)) * (a' n - a (n - 1)) ∧
    0 < (a n - a (n - 1)) * (a n - a' n) := by
  rcases h.between with ⟨g, g'⟩ | ⟨g, g'⟩ <;> constructor <;> nlinarith

/-- The step of the new data after and before a vertical part agrees with that of the old. -/
theorem fst_step_sign (h0 : 0 ≤ q) (h1 : q < n) :
    0 < (a (q + 1) - a q) * (a' (q + 1) - a' q) ∧
      0 < (a q - a (q - 1)) * (a' q - a' (q - 1)) := by
  have hb := h.between_sign
  have ne : ∀ r, a (r + 1) - a r ≠ 0 := fun r =>
    abs_pos.1 (one_pos.trans_le (h.old.step_fst r).1)
  rw [h.fst_eq q h0 h1]
  constructor
  · rcases lt_or_eq_of_le (show q + 1 ≤ n by omega) with g | g
    · rw [h.fst_eq (q + 1) (by omega) g]
      exact mul_self_pos.2 (ne q)
    · rw [g, show q = (n : ℤ) - 1 by omega]
      exact hb.1
  · rcases h0.eq_or_lt with rfl | g
    · rw [zero_sub, h.fst_wrap.2, ← h.old.periodic_fst 0, ← h.old.periodic_fst (-1), zero_add,
        show (-1 : ℤ) + n = n - 1 by ring]
      exact hb.2
    · rw [h.fst_eq (q - 1) (by omega) (by omega)]
      have := ne (q - 1)
      rw [sub_add_cancel] at this
      exact mul_self_pos.2 this

/-- The new data on the three parts that replace the last horizontal part. -/
theorem stretch (hc : IsSmall K c) (hc' : 0 < c) {y : ℝ}
    (hy : y ∈ Icc (2 * (n : ℝ) - 1) (2 * n + 2)) :
    0 ≤ (a n - a (n - 1)) * deriv (fun t => stair a' (shift c t)) y ∧
    (0 < (a n - a (n - 1)) * deriv (fun t => stair a' (shift c t)) y ∨
      y ∈ Ioo (2 * (n : ℝ)) (2 * n + 1) ∧ |stair a' (shift c y) - a' n| ≤ 1 / 4 ∧
        0 < (b' (n + 1) - b' n) * deriv (fun t => stair b' (shift c t)) (y + 1)) ∧
    |stair b' (shift c (y + 1)) - b 0| ≤ 7 / 4 ∧
    min (a (n - 1)) (a n) - 1 / 4 ≤ stair a' (shift c y) ∧
      stair a' (shift c y) ≤ max (a (n - 1)) (a n) + 1 / 4 := by
  obtain ⟨s1, s2⟩ := h.between_sign
  have ha' := fun q => (h.new.step_fst q).2
  have hb' := fun q => (h.new.step_snd q).2
  have hA : a' (n - 1) = a (n - 1) := by
    have := h.pos
    exact h.fst_eq _ (by omega) (by omega)
  have hbn := h.band_last
  have hb0 := h.band_first
  rw [abs_le] at hbn hb0
  have hbet : min (a (n - 1)) (a n) ≤ a' n ∧ a' n ≤ max (a (n - 1)) (a n) := by
    rcases h.between with ⟨g, g'⟩ | ⟨g, g'⟩
    · exact ⟨(min_le_left _ _).trans g.le, g'.le.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans g.le, g'.le.trans (le_max_left _ _)⟩
  have m1 := min_le_left (a ((n : ℤ) - 1)) (a n)
  have m2 := min_le_right (a ((n : ℤ) - 1)) (a n)
  have m3 := le_max_left (a ((n : ℤ) - 1)) (a n)
  have m4 := le_max_right (a ((n : ℤ) - 1)) (a n)
  rcases le_or_gt y (2 * (n : ℝ)) with g | g
  · -- the part before the step
    have hy' : y ∈ Icc (2 * ((n - 1 : ℤ) : ℝ) + 1) (2 * ((n - 1 : ℤ) : ℝ) + 2) :=
      ⟨by push_cast; linarith [hy.1], by push_cast; linarith⟩
    obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := a') (q := (n : ℤ) - 1) hc hc'
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.new.step_fst _).1))) hy'
    rw [hD.deriv]
    rw [sub_add_cancel, hA] at hD'
    have hpos := sign_transfer_pos s1 hD'
    obtain ⟨e1, e2⟩ := mem_between (a := a') hc hy'
    rw [sub_add_cancel, hA] at e1 e2
    refine ⟨hpos.le, Or.inl hpos, ?_, ?_, ?_⟩
    · have := abs_le.1 (abs_sub_le hb' hc (q := (n : ℤ)) (τ := y + 1)
        ⟨by push_cast; linarith [hy.1], by push_cast; linarith⟩)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact (le_min (by linarith) (by linarith [hbet.1])).trans e1
    · exact e2.trans (max_le (by linarith) (by linarith [hbet.2]))
  rcases le_or_gt (2 * (n : ℝ) + 1) y with g' | g'
  · -- the part after the step
    have hy' : y ∈ Icc (2 * ((n : ℤ) : ℝ) + 1) (2 * ((n : ℤ) : ℝ) + 2) :=
      ⟨by push_cast; linarith, by push_cast; linarith [hy.2]⟩
    obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := a') (q := (n : ℤ)) hc hc'
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.new.step_fst _).1))) hy'
    rw [hD.deriv]
    rw [h.fst_wrap.1] at hD'
    have hpos := sign_transfer_pos s2 hD'
    obtain ⟨e1, e2⟩ := mem_between (a := a') hc hy'
    rw [h.fst_wrap.1] at e1 e2
    refine ⟨hpos.le, Or.inl hpos, ?_, ?_, ?_⟩
    · have := abs_le.1 (abs_sub_le hb' hc (q := (n : ℤ) + 1) (τ := y + 1)
        ⟨by push_cast; linarith, by push_cast; linarith [hy.2]⟩)
      rw [h.snd_wrap.1] at this
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact (le_min (by linarith [hbet.1]) (by linarith)).trans e1
    · exact e2.trans (max_le (by linarith [hbet.2]) (by linarith))
  · -- the step
    have hshift := abs_le.1 (abs_shift_sub_le hc.1 y)
    have hc8 := hc.2.1
    have hnear := abs_le.1 (abs_sub_le ha' hc (q := (n : ℤ)) (τ := y)
      ⟨by push_cast; linarith, by push_cast; linarith⟩)
    refine ⟨?_, Or.inr ⟨⟨g, g'⟩, abs_le.2 hnear, ?_⟩, ?_,
      by linarith [hbet.1], by linarith [hbet.2]⟩
    · rcases le_or_gt (shift c y) (2 * (n : ℝ)) with r | r
      · refine sign_transfer (d := a' n - a (n - 1)) s1 ?_
        have := deriv_stair_shift_nonneg (a := a') hc (x := y) (q := (n : ℤ) - 1)
          (by push_cast; linarith) (by push_cast; linarith)
        rwa [sub_add_cancel, hA] at this
      · refine sign_transfer (d := a n - a' n) s2 ?_
        have := deriv_stair_shift_nonneg (a := a') hc (x := y) (q := (n : ℤ))
          (by push_cast; linarith) (by push_cast; linarith)
        rwa [h.fst_wrap.1] at this
    · obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := b') (q := (n : ℤ)) hc hc'
        (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.new.step_snd _).1)))
        (τ := y + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
      rwa [hD.deriv]
    · obtain ⟨e1, e2⟩ := mem_between (a := b') hc (q := (n : ℤ)) (x := y + 1)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [h.snd_wrap.1] at e1 e2
      rcases le_total (b' n) (b' 0) with r | r <;> simp only [r, min_eq_left, min_eq_right,
        max_eq_left, max_eq_right] at e1 e2 <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The first coordinate of the blend on a vertical part, and the second between the ends. -/
theorem blend_vertical_near (T : IsStepTiming n K c c₀ η ψ) (hu : u ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ q)
    (h1 : q < n) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1)) :
    |blend c ψ a a' 0 u τ - a q| ≤ 2 ∧ min (b q) (b (q + 1)) - 2 ≤ blend c ψ b b' 1 u τ ∧
      blend c ψ b b' 1 u τ ≤ max (b q) (b (q + 1)) + 2 := by
  obtain ⟨k0, -, k2⟩ := T.knot_vertical h0 h1
  have hψτ := T.mapsTo k0 k2 hτ
  obtain ⟨u0, u1⟩ := hu
  have u1' := sub_nonneg.2 u1
  have cq := abs_le.1 (h.snd_close h0 h1.le)
  have cq1 := abs_le.1 (h.snd_close (q := q + 1) (by omega) (by omega))
  have oX := abs_le.1 (abs_sub_le (fun q => (h.old.step_fst q).2) T.small hτ)
  have nX := abs_le.1 (abs_sub_le (fun q => (h.new.step_fst q).2) T.small hψτ)
  rw [h.fst_eq q h0 h1] at nX
  obtain ⟨oY1, oY2⟩ := mem_between (a := b) T.small (q := q) (x := τ + 1)
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨nY1, nY2⟩ := mem_between (a := b') T.small (q := q) (x := ψ τ + 1)
    ⟨by linarith [hψτ.1], by linarith [hψτ.2]⟩
  have mlo : min (b q) (b (q + 1)) - 3 / 2 ≤ stair b' (shift c (ψ τ + 1)) :=
    (le_min (by linarith [min_le_left (b q) (b (q + 1))])
      (by linarith [min_le_right (b q) (b (q + 1))])).trans nY1
  have mhi : stair b' (shift c (ψ τ + 1)) ≤ max (b q) (b (q + 1)) + 3 / 2 :=
    nY2.trans (max_le (by linarith [le_max_left (b q) (b (q + 1))])
      (by linarith [le_max_right (b q) (b (q + 1))]))
  simp only [blend, add_zero]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- The blend moves along a vertical part. -/
theorem blend_vertical_move (T : IsStepTiming n K c c₀ η ψ) (hu : u ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ q)
    (h1 : q < n) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1)) :
    0 < (b (q + 1) - b q) * deriv (blend c ψ b b' 1 u) τ := by
  obtain ⟨k0, -, k2⟩ := T.knot_vertical h0 h1
  have hψτ := T.mapsTo k0 k2 hτ
  have cq := abs_le.1 (h.snd_close h0 h1.le)
  have cq1 := abs_le.1 (h.snd_close (q := q + 1) (by omega) (by omega))
  have hstep : 0 < (b (q + 1) - b q) * (b' (q + 1) - b' q) := by
    rcases le_abs.1 (h.far_snd q) with g | g
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := b) (q := q) T.small T.pos
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.old.step_snd q).1)))
    (τ := τ + 1) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨E, hE, hE'⟩ := exists_hasDerivAt_moving (a := b') (q := q) T.small T.pos
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.new.step_snd q).1)))
    (τ := ψ τ + 1) ⟨by linarith [hψτ.1], by linarith [hψτ.2]⟩
  rw [deriv_blend T.contDiff, hD.deriv, hE.deriv]
  exact mix_pos hu (T.deriv_pos τ) hD' (sign_transfer_pos hstep hE')

/-- At most one of the two ends of a vertical segment is moved. -/
theorem snd_keep (h0 : 0 ≤ q) (h1 : q < n) : b' q = b q ∨ b' (q + 1) = b (q + 1) := by
  rcases h0.eq_or_lt with rfl | g
  · exact Or.inr (h.snd_eq _ le_rfl (by have := h.spread.two_le; omega))
  · exact Or.inl (h.snd_eq q (by omega) h1)

/-- The first half of a vertical part of the blend. -/
theorem blend_vertical_first (T : IsStepTiming n K c c₀ η ψ) (hu : u ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ q)
    (h1 : q < n) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1 / 2)) :
    2 < |blend c ψ b b' 1 u τ - b (q + 1)| ∧
      0 ≤ (a q - a (q - 1)) * deriv (blend c ψ a a' 0 u) τ := by
  obtain ⟨k0, k1, -⟩ := T.knot_vertical h0 h1
  have hψτ := T.mapsTo k0 k1 hτ
  obtain ⟨u0, u1⟩ := hu
  constructor
  · have cq := abs_le.1 (h.snd_close h0 h1.le)
    have cq1 := abs_le.1 (h.snd_close (q := q + 1) (by omega) (by omega))
    obtain ⟨u2, u3⟩ := half_bounds.1 (first_half_le (a := b) (q := q) T.small (x := τ + 1)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    obtain ⟨u4, u5⟩ := half_bounds.1 (first_half_le (a := b') (q := q) T.small (x := ψ τ + 1)
      ⟨by linarith [hψτ.1], by linarith [hψτ.2]⟩)
    simp only [blend]
    rcases le_abs.1 (h.far_snd q) with g | g
    · have o2 : stair b (shift c (τ + 1)) - b (q + 1) ≤ -(17 / 4) := by linarith [u2 (by linarith)]
      have n2 : stair b' (shift c (ψ τ + 1)) - b (q + 1) ≤ -(17 / 4) := by
        rcases h.snd_keep h0 h1 with k | k <;> linarith [u4 (by linarith)]
      have := mul_le_mul_of_nonneg_left o2 (sub_nonneg.2 u1)
      have := mul_le_mul_of_nonneg_left n2 u0
      exact lt_abs.2 (Or.inr (by linarith))
    · have o2 : 17 / 4 ≤ stair b (shift c (τ + 1)) - b (q + 1) := by linarith [u3 (by linarith)]
      have n2 : 17 / 4 ≤ stair b' (shift c (ψ τ + 1)) - b (q + 1) := by
        rcases h.snd_keep h0 h1 with k | k <;> linarith [u5 (by linarith)]
      have := mul_le_mul_of_nonneg_left o2 (sub_nonneg.2 u1)
      have := mul_le_mul_of_nonneg_left n2 u0
      exact lt_abs.2 (Or.inl (by linarith))
  · rw [deriv_blend T.contDiff, add_zero, add_zero]
    have hc8 := T.small.2.1
    have g1 := abs_le.1 (abs_shift_sub_le T.small.1 τ)
    have g2 := abs_le.1 (abs_shift_sub_le T.small.1 (ψ τ))
    have o := deriv_stair_shift_nonneg (a := a) T.small (x := τ) (q := q - 1)
      (by push_cast; linarith [hτ.1]) (by push_cast; linarith [hτ.2])
    have nn := deriv_stair_shift_nonneg (a := a') T.small (x := ψ τ) (q := q - 1)
      (by push_cast; linarith [hψτ.1]) (by push_cast; linarith [hψτ.2])
    rw [sub_add_cancel] at o nn
    exact mix_nonneg ⟨u0, u1⟩ (T.deriv_pos τ) o (sign_transfer (h.fst_step_sign h0 h1).2 nn)

/-- The second half of a vertical part of the blend. -/
theorem blend_vertical_second (T : IsStepTiming n K c c₀ η ψ) (hu : u ∈ Icc (0 : ℝ) 1)
    (h0 : 0 ≤ q) (h1 : q < n) (hτ : τ ∈ Icc (2 * (q : ℝ) + 1 / 2) (2 * q + 1)) :
    2 < |blend c ψ b b' 1 u τ - b q| ∧
      0 ≤ (a (q + 1) - a q) * deriv (blend c ψ a a' 0 u) τ := by
  obtain ⟨-, k1, k2⟩ := T.knot_vertical h0 h1
  have hψτ := T.mapsTo k1 k2 hτ
  obtain ⟨u0, u1⟩ := hu
  constructor
  · have cq := abs_le.1 (h.snd_close h0 h1.le)
    have cq1 := abs_le.1 (h.snd_close (q := q + 1) (by omega) (by omega))
    obtain ⟨u2, u3⟩ := half_bounds.2 (second_half_le (a := b) (q := q) T.small (x := τ + 1)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    obtain ⟨u4, u5⟩ := half_bounds.2 (second_half_le (a := b') (q := q) T.small (x := ψ τ + 1)
      ⟨by linarith [hψτ.1], by linarith [hψτ.2]⟩)
    simp only [blend]
    rcases le_abs.1 (h.far_snd q) with g | g
    · have o2 : 17 / 4 ≤ stair b (shift c (τ + 1)) - b q := by linarith [u2 (by linarith)]
      have n2 : 17 / 4 ≤ stair b' (shift c (ψ τ + 1)) - b q := by
        rcases h.snd_keep h0 h1 with k | k <;> linarith [u4 (by linarith)]
      have := mul_le_mul_of_nonneg_left o2 (sub_nonneg.2 u1)
      have := mul_le_mul_of_nonneg_left n2 u0
      exact lt_abs.2 (Or.inl (by linarith))
    · have o2 : stair b (shift c (τ + 1)) - b q ≤ -(17 / 4) := by linarith [u3 (by linarith)]
      have n2 : stair b' (shift c (ψ τ + 1)) - b q ≤ -(17 / 4) := by
        rcases h.snd_keep h0 h1 with k | k <;> linarith [u5 (by linarith)]
      have := mul_le_mul_of_nonneg_left o2 (sub_nonneg.2 u1)
      have := mul_le_mul_of_nonneg_left n2 u0
      exact lt_abs.2 (Or.inr (by linarith))
  · rw [deriv_blend T.contDiff, add_zero, add_zero]
    have hc8 := T.small.2.1
    have g1 := abs_le.1 (abs_shift_sub_le T.small.1 τ)
    have g2 := abs_le.1 (abs_shift_sub_le T.small.1 (ψ τ))
    have o := deriv_stair_shift_nonneg (a := a) T.small (x := τ) (q := q)
      (by linarith [hτ.1]) (by linarith [hτ.2])
    have nn := deriv_stair_shift_nonneg (a := a') T.small (x := ψ τ) (q := q)
      (by linarith [hψτ.1]) (by linarith [hψτ.2])
    exact mix_nonneg ⟨u0, u1⟩ (T.deriv_pos τ) o (sign_transfer (h.fst_step_sign h0 h1).1 nn)

/-- Far from the ends of a vertical segment the blend rests in the first coordinate. -/
theorem blend_vertical_rest (T : IsStepTiming n K c c₀ η ψ) (hu : u ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ q)
    (h1 : q < n) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1))
    (f1 : 4 ≤ |blend c ψ b b' 1 u τ - b q|) (f2 : 4 ≤ |blend c ψ b b' 1 u τ - b (q + 1)|) :
    blend c ψ a a' 0 u τ = a q ∧ deriv (blend c ψ a a' 0 u) τ = 0 ∧
      τ ∈ Icc (2 * (q : ℝ) + c₀) (2 * q + 1 - c₀) := by
  obtain ⟨k0, -, k2⟩ := T.knot_vertical h0 h1
  have hψτ := T.mapsTo k0 k2 hτ
  obtain ⟨u0, u1⟩ := hu
  have u1' := sub_nonneg.2 u1
  have hcη := T.lt_window.le.trans T.le_eta
  obtain ⟨w1, w2, -, -⟩ := T.window (2 * q) (by omega) (by omega)
  obtain ⟨-, -, w3, w4⟩ := T.window (2 * q + 1) (by omega) (by omega)
  push_cast at w1 w2 w3 w4
  rw [k0] at w1 w2
  rw [k2] at w3 w4
  simp only [blend] at f1 f2
  have lo : 2 * (q : ℝ) + c₀ ≤ τ := by
    by_contra hlt
    have hlt := (not_le.1 hlt).le
    have hψl := (T.strictMono.monotone hlt).trans w1
    have cq := abs_le.1 (h.snd_close h0 h1.le)
    have o := abs_le.1 (abs_sub_start_le (a := b) (q := q) (x := τ + 1)
      (fun q => (h.old.step_snd q).2) T.small_eta T.small hcη
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (by linarith [T.le_eta]))
    have nn := abs_le.1 (abs_sub_start_le (a := b') (q := q) (x := ψ τ + 1)
      (fun q => (h.new.step_snd q).2) T.small_eta T.small hcη
      ⟨by linarith [hψτ.1], by linarith [hψτ.2]⟩ (by linarith))
    rcases le_abs.1 f1 with r | r <;> nlinarith
  have hi : τ ≤ 2 * (q : ℝ) + 1 - c₀ := by
    by_contra hlt
    have hlt := (not_le.1 hlt).le
    have hψl := w3.trans (T.strictMono.monotone hlt)
    have cq1 := abs_le.1 (h.snd_close (q := q + 1) (by omega) (by omega))
    have o := abs_le.1 (abs_sub_end_le (a := b) (q := q) (x := τ + 1)
      (fun q => (h.old.step_snd q).2) T.small_eta T.small hcη
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (by linarith [T.le_eta]))
    have nn := abs_le.1 (abs_sub_end_le (a := b') (q := q) (x := ψ τ + 1)
      (fun q => (h.new.step_snd q).2) T.small_eta T.small hcη
      ⟨by linarith [hψτ.1], by linarith [hψτ.2]⟩ (by linarith))
    rcases le_abs.1 f2 with r | r <;> nlinarith
  have hψl := w2.trans_le (T.strictMono.monotone lo)
  have hψh := (T.strictMono.monotone hi).trans_lt w4
  have g1 := abs_le.1 (abs_shift_sub_le T.small.1 τ)
  have g2 := abs_le.1 (abs_shift_sub_le T.small.1 (ψ τ))
  have hcw := T.lt_window
  obtain ⟨e1, d1⟩ := hasDerivAt_rest (a := a) (q := q) (c := c) (x := τ) (by linarith) (by linarith)
  obtain ⟨e2, d2⟩ := hasDerivAt_rest (a := a') (q := q) (c := c) (x := ψ τ)
    (by linarith) (by linarith)
  refine ⟨?_, ?_, lo, hi⟩
  · simp only [blend, add_zero]
    rw [e1, e2, h.fst_eq q h0 h1]
    ring
  · rw [deriv_blend T.contDiff, add_zero, add_zero, d1.deriv, d2.deriv]
    ring

end IsStepData

end LowDimensionalTopology.GridPicture
