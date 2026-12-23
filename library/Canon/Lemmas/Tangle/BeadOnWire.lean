import Canon.Tangle.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The bead on a wire

The tangle of Bar-Natan, Le and Thurston formed by a vertical wire and a closed bead around it, in
a box, with the bead tilted so that the height on it has two nondegenerate critical points.

## Main definitions

* `TangleB.beadOnWire`: the tangle, the linking number being `1`.
-/

noncomputable section

namespace TangleB

open Real

/-- The bead on a wire. The wire runs upwards along the vertical line through `(1, 0)` in a box of
width `2` and height `1`; the bead `θ ↦ (1 + cos θ / 2, sin θ / 2, 1/2 + cos θ / 4)`, with
`θ = 2πs`, is tilted so that it has one maximum of the height and goes once anticlockwise around
the wire, seen from above: the linking number of the bead and the wire is `1`. -/
def beadOnWire : TangleB 1 1 where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  arc _ s := (1, 0, s)
  circle _ s := (1 + cos (2 * π * s) / 2, sin (2 * π * s) / 2, 1 / 2 + cos (2 * π * s) / 4)
  arc_contDiff _ := by fun_prop
  circle_contDiff _ := by fun_prop
  circle_periodic _ s := by simp [mul_add]
  arc_deriv_ne_zero _ t _ h := by
    have hd : HasDerivAt (fun s : ℝ => ((1 : ℝ), (0 : ℝ), s)) (0, 0, 1) t :=
      (hasDerivAt_const t (1 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    rw [hd.deriv] at h
    simp [Prod.ext_iff] at h
  circle_deriv_ne_zero _ t h := by
    have hθ : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hd : HasDerivAt
        (fun s : ℝ => (1 + cos (2 * π * s) / 2, sin (2 * π * s) / 2, 1 / 2 + cos (2 * π * s) / 4))
        (-sin (2 * π * t) * (2 * π) / 2, cos (2 * π * t) * (2 * π) / 2,
          -sin (2 * π * t) * (2 * π) / 4) t :=
      ((hθ.cos.div_const 2).const_add 1).prodMk
        ((hθ.sin.div_const 2).prodMk ((hθ.cos.div_const 4).const_add (1 / 2)))
    rw [hd.deriv] at h
    simp [Prod.ext_iff, pi_ne_zero] at h
    nlinarith [sin_sq_add_cos_sq (2 * π * t), h.1, h.2]
  arc_injective i i' t _ t' _ h := ⟨Subsingleton.elim i i', congrArg (fun p => p.2.2) h⟩
  circle_injective j j' t ht t' ht' h := by
    refine ⟨Subsingleton.elim j j', ?_⟩
    have hc : cos (2 * π * t) = cos (2 * π * t') := by
      have := congrArg (fun p => p.1) h
      simp only at this
      linarith
    have hs : sin (2 * π * t) = sin (2 * π * t') := by
      have := congrArg (fun p => p.2.1) h
      simp only at this
      linarith
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    have e : t - t' = k := mul_left_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero)
      (by linarith : 2 * π * (t - t') = 2 * π * k)
    have h1 : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
    have h2 : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < k := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    linarith [e, (Int.cast_zero : ((0 : ℤ) : ℝ) = 0)]
  arc_ne_circle _ _ t _ t' h := by
    have hc := congrArg (fun p => p.1) h
    have hs := congrArg (fun p => p.2.1) h
    simp only at hc hs
    nlinarith [sin_sq_add_cos_sq (2 * π * t'), hc, hs]
  arc_mem_openBox _ t ht := ⟨one_pos, one_lt_two, by norm_num, one_pos, ht.1, ht.2⟩
  circle_mem_openBox _ t := by
    have h1 := neg_one_le_cos (2 * π * t)
    have h2 := cos_le_one (2 * π * t)
    have h3 := neg_one_le_sin (2 * π * t)
    have h4 := sin_le_one (2 * π * t)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
  arc_zero_mem _ := ⟨one_pos, one_lt_two, rfl, Or.inl rfl⟩
  arc_one_mem _ := ⟨one_pos, one_lt_two, rfl, Or.inr rfl⟩

end TangleB

end
