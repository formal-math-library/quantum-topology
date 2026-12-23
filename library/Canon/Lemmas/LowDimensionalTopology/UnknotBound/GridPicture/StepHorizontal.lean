/-
The horizontal parts of the blend with an inserted step, and the blend as a near curve.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.StepBlend

/-!
# The blend is a near curve

* `LowDimensionalTopology.GridPicture.IsStepData.one_le_abs_step`: a vertical segment crossing the segment
  that receives the step keeps away from it.
* `LowDimensionalTopology.GridPicture.IsStepData.blend_horizontal`: the blend on a horizontal part.
* `LowDimensionalTopology.GridPicture.IsStepData.isNearCurve_blend`: the blend is a near curve.
-/

open Real Set Grid.RoundStair

open scoped ContDiff Real

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K c c₀ η u τ σ : ℝ} {ψ : ℝ → ℝ} {a b a' b' : ℤ → ℝ} {q r : ℤ}

namespace IsStepData

variable (h : IsStepData n K a b a' b')
include h

/-- A vertical segment across the segment that receives the step keeps away from the step. -/
theorem one_le_abs_step (hx : Crosses a b r (n - 1)) : 1 ≤ |a' n - a r| := by
  have hn := h.pos
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨-, hB⟩ := hx
  rw [sub_add_cancel, h.snd_wrap.2] at hB
  set r₀ := r % (n : ℤ) with hr₀
  have r0 : 0 ≤ r₀ := Int.emod_nonneg r hn'.ne'
  have r1 : r₀ < n := Int.emod_lt_of_pos r hn'
  have hr : r = r₀ + n * (r / n) := (Int.emod_add_mul_ediv r n).symm
  rw [hr, add_mul_eq h.old.periodic_snd, add_right_comm, add_mul_eq h.old.periodic_snd] at hB
  rw [hr, add_mul_eq h.old.periodic_fst]
  by_contra hlt
  have hlt' : |a' n - a' r₀| < 1 := by rwa [h.fst_eq r₀ r0 r1, ← not_le]
  rcases h.new.sep_fst _ _ hlt' with hd | hap
  · have := Int.le_of_dvd (by omega) hd
    push_cast at this
    omega
  rw [h.snd_wrap.1] at hap
  have sep : ∀ y, b 0 ≠ b y → 10 ≤ |b 0 - b y| := fun y hne => by
    by_contra hl
    obtain ⟨j, hj⟩ := h.spread.snd 0 y (not_le.1 hl)
    exact hne (by rw [show (0 : ℤ) = y + n * j by omega, add_mul_eq h.old.periodic_snd])
  have c1 := abs_le.1 (h.snd_close r0 r1.le)
  have c2 := abs_le.1 (h.snd_close (q := r₀ + 1) (by omega) (by omega))
  have b1 := abs_le.1 h.band_first
  have b2 := abs_le.1 h.band_last
  rcases hB with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
    rcases le_abs.1 (sep r₀ (by intro e; linarith)) with s | s <;>
    rcases le_abs.1 (sep (r₀ + 1) (by intro e; linarith)) with s' | s' <;>
    rcases hap with hap | hap
  all_goals
    have := le_max_left (b' n) (b' 0)
    have := min_le_left (b' n) (b' 0)
    have := le_max_left (b' r₀) (b' (r₀ + 1))
    have := le_max_right (b' r₀) (b' (r₀ + 1))
    have := min_le_left (b' r₀) (b' (r₀ + 1))
    have := min_le_right (b' r₀) (b' (r₀ + 1))
    linarith

/-- The new data on a horizontal part away from the step, or on the three parts of the step. -/
theorem new_horizontal (T : IsStepTiming n K c c₀ η ψ) (h0 : 0 ≤ q) (h1 : q < n)
    (hτ : τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2)) :
    0 ≤ (a (q + 1) - a q) * deriv (fun t => stair a' (shift c t)) (ψ τ) ∧
    (0 < (a (q + 1) - a q) * deriv (fun t => stair a' (shift c t)) (ψ τ) ∨
      q = (n : ℤ) - 1 ∧ ψ τ ∈ Ioo (2 * (n : ℝ)) (2 * n + 1) ∧
        |stair a' (shift c (ψ τ)) - a' n| ≤ 1 / 4 ∧
        0 < (b' (n + 1) - b' n) * deriv (fun t => stair b' (shift c t)) (ψ τ + 1)) ∧
    |stair b' (shift c (ψ τ + 1)) - b (q + 1)| ≤ 7 / 4 ∧
    min (a q) (a (q + 1)) - 1 / 4 ≤ stair a' (shift c (ψ τ)) ∧
      stair a' (shift c (ψ τ)) ≤ max (a q) (a (q + 1)) + 1 / 4 := by
  obtain ⟨-, -, k⟩ := T.knot_vertical h0 h1
  rcases lt_or_eq_of_le (show q + 1 ≤ n by omega) with g | g
  · have k' := T.knot_horizontal h0 g
    have hψ := T.mapsTo k k' hτ
    have hA := h.fst_eq q h0 h1
    have hA' := h.fst_eq (q + 1) (by omega) g
    obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := a') (q := q) T.small T.pos
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.new.step_fst q).1))) hψ
    rw [hA, hA'] at hD'
    rw [hD.deriv]
    obtain ⟨e1, e2⟩ := mem_between (a := a') T.small hψ
    rw [hA, hA'] at e1 e2
    have := abs_le.1 (abs_sub_le (fun q => (h.new.step_snd q).2) T.small (q := q + 1)
      (τ := ψ τ + 1) ⟨by push_cast; linarith [hψ.1], by push_cast; linarith [hψ.2]⟩)
    rw [h.snd_eq (q + 1) (by omega) g] at this
    exact ⟨hD'.le, Or.inl hD', abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have hq : q = (n : ℤ) - 1 := by omega
    have hy : ψ τ ∈ Icc (2 * (n : ℝ) - 1) (2 * n + 2) := by
      subst hq
      push_cast at hτ k
      refine T.mapsTo (x := 2 * (n : ℝ) - 1) (y := 2 * n) ?_ T.last
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [show 2 * (n : ℝ) - 1 = 2 * ((n : ℝ) - 1) + 1 by ring]
      exact k
    obtain ⟨s0, s1, s2, s3, s4⟩ := h.stretch T.small T.pos hy
    rw [g, h.snd_wrap.2, hq]
    exact ⟨s0, s1.imp_right fun r => ⟨rfl, r⟩, s2, s3, s4⟩

/-- The blend on a horizontal part: it does not turn back, and rests only in the step at the end
of the interpolation, where it climbs. -/
theorem blend_horizontal (T : IsStepTiming n K c c₀ η ψ) (hu : u ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ q)
    (h1 : q < n) (hτ : τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2)) :
    0 ≤ (a (q + 1) - a q) * deriv (blend c ψ a a' 0 u) τ ∧
    (0 < (a (q + 1) - a q) * deriv (blend c ψ a a' 0 u) τ ∨
      q = (n : ℤ) - 1 ∧ u = 1 ∧ ψ τ ∈ Ioo (2 * (n : ℝ)) (2 * n + 1) ∧
        |blend c ψ a a' 0 u τ - a' n| ≤ 1 / 4 ∧
        0 < (b' (n + 1) - b' n) * deriv (blend c ψ b b' 1 u) τ) ∧
    |blend c ψ b b' 1 u τ - b (q + 1)| ≤ 2 ∧
    min (a q) (a (q + 1)) - 2 ≤ blend c ψ a a' 0 u τ ∧
      blend c ψ a a' 0 u τ ≤ max (a q) (a (q + 1)) + 2 := by
  obtain ⟨n0, n1, n2, n3, n4⟩ := h.new_horizontal T h0 h1 hτ
  obtain ⟨u0, u1⟩ := hu
  have u1' := sub_nonneg.2 u1
  have hw := T.deriv_pos τ
  obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving (a := a) (q := q) T.small T.pos
    (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.old.step_fst q).1))) hτ
  obtain ⟨e1, e2⟩ := mem_between (a := a) T.small hτ
  have oY := abs_le.1 (abs_sub_le (fun q => (h.old.step_snd q).2) T.small (q := q + 1)
    (τ := τ + 1) ⟨by push_cast; linarith [hτ.1], by push_cast; linarith [hτ.2]⟩)
  rw [abs_le] at n2
  refine ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [deriv_blend T.contDiff, add_zero, add_zero, hD.deriv]
    exact mix_nonneg ⟨u0, u1⟩ hw hD'.le n0
  · rcases n1 with n1 | ⟨hq, hmem, hX, hY⟩
    · left
      rw [deriv_blend T.contDiff, add_zero, add_zero, hD.deriv]
      exact mix_pos ⟨u0, u1⟩ hw hD' n1
    · rcases u1.eq_or_lt with rfl | hlt
      · refine Or.inr ⟨hq, rfl, hmem, ?_, ?_⟩
        · simpa [blend] using hX
        · rw [deriv_blend T.contDiff]
          simpa [← mul_assoc] using mul_pos hY hw
      · left
        rw [deriv_blend T.contDiff, add_zero, add_zero, hD.deriv]
        have g1 := mul_pos (sub_pos.2 hlt) hD'
        have g2 := mul_nonneg (mul_nonneg u0 hw.le) n0
        linarith
  · simp only [blend]; nlinarith
  · simp only [blend]; nlinarith
  · simp only [blend, add_zero]; nlinarith
  · simp only [blend, add_zero]; nlinarith

/-- The blend does not return to a point on a horizontal part. -/
theorem blend_turn (T : IsStepTiming n K c c₀ η ψ) (hu : u ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ q)
    (h1 : q < n) (hτ : τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
    (hσ : σ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
    (hX : blend c ψ a a' 0 u τ = blend c ψ a a' 0 u σ)
    (hY : blend c ψ b b' 1 u τ = blend c ψ b b' 1 u σ) (hlt : τ < σ) : False := by
  have hXs := contDiff_blend T.contDiff c a a' 0 u
  have hYs := contDiff_blend T.contDiff c b b' 1 u
  have hne : a (q + 1) - a q ≠ 0 := abs_pos.1 (one_pos.trans_le (h.old.step_fst q).1)
  have inside : ∀ y ∈ Icc τ σ, y ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) :=
    fun y hy => ⟨hτ.1.trans hy.1, hy.2.trans hσ.2⟩
  -- the first coordinate is constant between the two parameters
  have hconst : ∀ y ∈ Ioo τ σ, deriv (blend c ψ a a' 0 u) y = 0 := by
    intro y hy
    have key : ∀ z ∈ Icc τ σ, (a (q + 1) - a q) * blend c ψ a a' 0 u z =
        (a (q + 1) - a q) * blend c ψ a a' 0 u τ := by
      intro z hz
      have g1 := IsNearCurve.le_of_deriv (d := a (q + 1) - a q) hXs hz.1 fun w hw =>
        (h.blend_horizontal T hu h0 h1 (inside w ⟨hw.1.le, hw.2.le.trans hz.2⟩)).1
      have g2 := IsNearCurve.le_of_deriv (d := a (q + 1) - a q) hXs hz.2 fun w hw =>
        (h.blend_horizontal T hu h0 h1 (inside w ⟨hz.1.trans hw.1.le, hw.2.le⟩)).1
      rw [← hX] at g2
      linarith
    have ev : blend c ψ a a' 0 u =ᶠ[nhds y] fun _ => blend c ψ a a' 0 u τ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2)
        fun z hz => mul_left_cancel₀ hne (key z ⟨hz.1.le, hz.2.le⟩)
    rw [ev.deriv_eq, deriv_const]
  have hmove := IsNearCurve.lt_of_deriv (d := b' ((n : ℤ) + 1) - b' n) hYs hlt fun y hy => by
    rcases (h.blend_horizontal T hu h0 h1 (inside y ⟨hy.1.le, hy.2.le⟩)).2.1 with g | g
    · simp [hconst y hy] at g
    · exact g.2.2.2.2
  rw [hY] at hmove
  exact lt_irrefl _ hmove

/-- Far from the ends of a horizontal segment the blend is away from the ends of the part. -/
theorem blend_horizontal_rest (T : IsStepTiming n K c c₀ η ψ) (hu : u ∈ Icc (0 : ℝ) 1)
    (h0 : 0 ≤ q) (h1 : q < n) (hτ : τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2))
    (f1 : 4 ≤ |blend c ψ a a' 0 u τ - a q|) (f2 : 4 ≤ |blend c ψ a a' 0 u τ - a (q + 1)|) :
    τ ∈ Icc (2 * (q : ℝ) + 1 + c₀) (2 * q + 2 - c₀) := by
  obtain ⟨-, -, k⟩ := T.knot_vertical h0 h1
  obtain ⟨u0, u1⟩ := hu
  have u1' := sub_nonneg.2 u1
  have hcη := T.lt_window.le.trans T.le_eta
  have hη := T.small_eta.2.1
  obtain ⟨w1, -, -, -⟩ := T.window (2 * q + 1) (by omega) (by omega)
  obtain ⟨-, -, w3, -⟩ := T.window (2 * q + 2) (by omega) (by omega)
  push_cast at w1 w3
  rw [k] at w1
  have ha := fun q => (h.old.step_fst q).2
  have ha' := fun q => (h.new.step_fst q).2
  simp only [blend, add_zero] at f1 f2
  have hA := h.fst_eq q h0 h1
  constructor
  · by_contra hlt
    have hlt := (not_le.1 hlt).le
    have hψl := (T.strictMono.monotone hlt).trans w1
    have hψ0 : 2 * (q : ℝ) + 1 ≤ ψ τ := k ▸ T.strictMono.monotone hτ.1
    have o := abs_le.1 (abs_sub_start_le (a := a) (q := q) ha T.small_eta T.small hcη hτ
      (by linarith [T.le_eta]))
    have nn := abs_le.1 (abs_sub_start_le (a := a') (q := q) (x := ψ τ) ha' T.small_eta T.small hcη
      ⟨hψ0, by linarith⟩ (by linarith))
    rw [hA] at nn
    rcases le_abs.1 f1 with r | r <;> nlinarith
  · by_contra hlt
    have hlt := (not_le.1 hlt).le
    have hψl := w3.trans (T.strictMono.monotone hlt)
    have hψ0 := T.strictMono.monotone hτ.2
    have o := abs_le.1 (abs_sub_end_le (a := a) (q := q) ha T.small_eta T.small hcη hτ
      (by linarith [T.le_eta]))
    rcases lt_or_eq_of_le (show q + 1 ≤ n by omega) with g | g
    · rw [T.knot_horizontal h0 g] at hψl hψ0
      have nn := abs_le.1 (abs_sub_end_le (a := a') (q := q) (x := ψ τ) ha' T.small_eta T.small hcη
        ⟨by linarith, hψ0⟩ (by linarith))
      rw [h.fst_eq (q + 1) (by omega) g] at nn
      rcases le_abs.1 f2 with r | r <;> nlinarith
    · have e : 2 * (q : ℝ) + 2 = 2 * n := by
        rw [← Int.cast_natCast (R := ℝ) n, ← g]; push_cast; ring
      rw [e, T.last] at hψl hψ0
      have nn := abs_le.1 (abs_sub_end_le (a := a') (q := (n : ℤ)) (x := ψ τ) ha' T.small_eta
        T.small hcη ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast; linarith))
      rw [h.fst_wrap.1, ← g] at nn
      rcases le_abs.1 f2 with r | r <;> nlinarith

/-- **The blend is a near curve.** -/
theorem isNearCurve_blend (T : IsStepTiming n K c c₀ η ψ) (hu : u ∈ Icc (0 : ℝ) 1) :
    IsNearCurve n c₀ a b (blend c ψ a a' 0 u) (blend c ψ b b' 1 u) := by
  have hper : ∀ (f g : ℤ → ℝ), (∀ q, f (q + n) = f q) → (∀ q, g (q + (n + 1 : ℕ)) = g q) →
      ∀ e τ, blend c ψ f g e u (τ + 2 * n) = blend c ψ f g e u τ := by
    intro f g hf hg e τ
    have hp := T.period τ 1
    push_cast at hp
    rw [mul_one, mul_one] at hp
    have e1 := shift_add_two_mul c (τ + e) (n : ℤ)
    have e2 := shift_add_two_mul c (ψ τ + e) ((n + 1 : ℕ) : ℤ)
    have k1 := stair_add f (p := (n : ℤ)) hf (shift c (τ + e))
    have k2 := stair_add g (p := ((n + 1 : ℕ) : ℤ)) hg (shift c (ψ τ + e))
    push_cast at e1 e2 k1 k2
    simp only [blend, hp, add_right_comm _ _ e]
    rw [e1, e2, k1, k2]
  refine isNearCurve_of_onPart h.pos h.old.periodic_fst h.old.periodic_snd
    (hper a a' h.old.periodic_fst h.new.periodic_fst 0)
    (hper b b' h.old.periodic_snd h.new.periodic_snd 1)
    (contDiff_blend T.contDiff c a a' 0 u) (contDiff_blend T.contDiff c b b' 1 u)
    fun q h0 h1 => ?_
  have hXs := contDiff_blend T.contDiff c a a' 0 u
  obtain ⟨-, -, kq⟩ := T.knot_vertical h0 h1
  have hstart : 0 < (a (q + 1) - a q) * deriv (blend c ψ a a' 0 u) (2 * q + 1) := by
    rcases (h.blend_horizontal T hu h0 h1 ⟨le_rfl, by linarith⟩).2.1 with g | ⟨hq, -, hm, -⟩
    · exact g
    · rw [kq] at hm
      have : (q : ℝ) = n - 1 := by rw [hq]; push_cast; ring
      linarith [hm.1]
  have hend : 0 < (a (q + 1) - a q) * deriv (blend c ψ a a' 0 u) (2 * q + 2) := by
    rcases (h.blend_horizontal T hu h0 h1 ⟨by linarith, le_rfl⟩).2.1 with g | ⟨hq, -, hm, -⟩
    · exact g
    · rw [show 2 * (q : ℝ) + 2 = 2 * n by rw [hq]; push_cast; ring, T.last] at hm
      linarith [hm.2]
  refine ⟨fun τ hτ => h.blend_vertical_near T hu h0 h1 hτ, fun τ hτ => ?_,
    fun τ hτ => h.blend_vertical_move T hu h0 h1 hτ, fun τ hτ σ hσ hX hY => ?_,
    fun σ hσ => ?_, fun σ hσ => ?_, fun τ hτ => ?_, fun r σ hx hσ he => ?_,
    fun τ hτ => h.blend_vertical_first T hu h0 h1 hτ,
    fun τ hτ => h.blend_vertical_second T hu h0 h1 hτ,
    fun τ hτ => h.blend_vertical_rest T hu h0 h1 hτ,
    fun τ hτ => h.blend_horizontal_rest T hu h0 h1 hτ⟩
  · exact (h.blend_horizontal T hu h0 h1 hτ).2.2
  · rcases lt_trichotomy τ σ with g | g | g
    · exact (h.blend_turn T hu h0 h1 hτ hσ hX hY g).elim
    · exact g
    · exact (h.blend_turn T hu h0 h1 hσ hτ hX.symm hY.symm g).elim
  · exact lt_of_deriv_nonneg hXs hσ.1 (fun y hy =>
      (h.blend_horizontal T hu h0 h1 ⟨hy.1.le, by linarith [hy.2, hσ.2]⟩).1) (Or.inl hstart)
  · exact lt_of_deriv_nonneg hXs hσ.2 (fun y hy =>
      (h.blend_horizontal T hu h0 h1 ⟨by linarith [hy.1, hσ.1], hy.2.le⟩).1) (Or.inr hend)
  · rcases (h.blend_horizontal T hu h0 h1 hτ).2.1 with g | g
    · exact Or.inl (right_ne_zero_of_mul g.ne')
    · exact Or.inr (right_ne_zero_of_mul g.2.2.2.2.ne')
  · rcases (h.blend_horizontal T hu h0 h1 hσ).2.1 with g | ⟨hq, -, -, hnear, -⟩
    · exact right_ne_zero_of_mul g.ne'
    · subst hq
      rw [he, abs_sub_comm] at hnear
      linarith [h.one_le_abs_step hx]

end IsStepData

end LowDimensionalTopology.GridPicture
