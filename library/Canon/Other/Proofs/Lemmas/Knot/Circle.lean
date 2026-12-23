import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Knot.Unknot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The round unknot

The standard unknot in coordinates, with the two parameters at which it meets the
plane `x = 0`.
-/

noncomputable section

open Real Set

namespace Canon.Knot

lemma unknot_curve (t : ℝ) : unknot.curve t = !₂[cos (2 * π * t), sin (2 * π * t), 0] := by
  ext j; fin_cases j <;> simp [unknot, Knot.curve, Link.unlink, Link.unitCircleAt]

/-- The round unknot pushed three units along the first axis, off the plane `x = 0`. -/
def shiftedCircle : Knot :=
  ofCurve ((Link.unlink 2).curve (1 : Fin 2)) ((Link.unlink 2).smooth _)
    ((Link.unlink 2).periodic _) ((Link.unlink 2).deriv_ne_zero _)
    (fun s t h => by
      obtain ⟨-, k, hk⟩ := (Link.unlink 2).eq_imp (1 : Fin 2) (1 : Fin 2) s t h
      rw [hk]; simp)

lemma shiftedCircle_curve (t : ℝ) :
    shiftedCircle.curve t = !₂[3 + cos (2 * π * t), sin (2 * π * t), 0] := by
  ext j; fin_cases j <;> simp [shiftedCircle, Knot.curve, Knot.ofCurve, Link.unlink, Link.unitCircleAt]

lemma isUnknot_unknot : unknot.1.IsUnknot :=
  ⟨fun _ => false, by
    have h : unknot.1.reverseComponents (fun _ => false) = unknot.1 := rfl
    rw [h]; exact Link.isIsotopic_refl _⟩

lemma cos_eq_zero_quarters (s : ℝ) :
    s ∈ Ico (0 : ℝ) 1 ∧ cos (2 * π * s) = 0 ↔ s = 1 / 4 ∨ s = 3 / 4 := by
  constructor
  · rintro ⟨⟨h0, h1⟩, hc⟩
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
    have hs : 4 * s = 2 * (k : ℝ) + 1 := mul_left_cancel₀ pi_ne_zero (by linarith)
    have hk0 : 0 ≤ k := by
      by_contra h; push Not at h
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      linarith
    have hk1 : k ≤ 1 := by
      by_contra h; push Not at h
      have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    interval_cases k
    · left; push_cast at hs; linarith
    · right; push_cast at hs; linarith
  · rintro (rfl | rfl)
    · exact ⟨by constructor <;> norm_num, by
        rw [show 2 * π * (1 / 4) = π / 2 by ring]; exact cos_pi_div_two⟩
    · exact ⟨by constructor <;> norm_num, by
        rw [show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi]; simp⟩

/-- The round unknot meets the plane `x = 0` at the parameters `1/4` and `3/4`. -/
lemma setOf_unknot_curve_eq_zero :
    {s ∈ Ico (0 : ℝ) 1 | unknot.curve s 0 = 0} = {1 / 4, 3 / 4} := by
  ext s; simpa [unknot_curve] using cos_eq_zero_quarters s

/-- A plane knot that crosses `x = 0` twice, tangentially both times: its first coordinate is
the cube of the cosine. -/
def tangentCircle : Knot :=
  ofCurve (fun t => !₂[cos (2 * π * t) ^ 3, sin (2 * π * t) + cos (2 * π * t), 0])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop)
    (fun t => by
      ext j; fin_cases j <;> simp [mul_add, cos_add_two_pi, sin_add_two_pi])
    (fun t h => by
      have hs : DifferentiableAt ℝ
          (fun u : ℝ => (!₂[cos (2 * π * u) ^ 3, sin (2 * π * u) + cos (2 * π * u), 0] :
            EuclideanSpace ℝ (Fin 3))) t :=
        (contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop :
          ContDiff ℝ 1 _).differentiable one_ne_zero t
      have hj : ∀ j : Fin 3, HasDerivAt (fun u : ℝ =>
          (!₂[cos (2 * π * u) ^ 3, sin (2 * π * u) + cos (2 * π * u), 0] :
            EuclideanSpace ℝ (Fin 3)) j) 0 t := fun j => by
        have := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hs.hasDerivAt
        rw [h, map_zero] at this
        exact this
      have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      have e0 := (hj 0).unique (by simpa using ha.cos.fun_pow 3)
      have e1 := (hj 1).unique (by simpa using ha.sin.fun_add ha.cos)
      have hsq := sin_sq_add_cos_sq (2 * π * t)
      rcases mul_eq_zero.1 (show sin (2 * π * t) * cos (2 * π * t) ^ 2 = 0 by
        have := pi_pos
        nlinarith [e0]) with h' | h'
      · rw [h'] at hsq e1
        have : cos (2 * π * t) = 0 := by
          have := pi_pos
          nlinarith [e1]
        rw [this] at hsq
        norm_num at hsq
      · have hc : cos (2 * π * t) = 0 := by simpa using h'
        rw [hc] at hsq e1
        have : sin (2 * π * t) = 0 := by
          have := pi_pos
          nlinarith [e1]
        rw [this] at hsq
        norm_num at hsq)
    (fun s t h => by
      have h0 : cos (2 * π * s) ^ 3 = cos (2 * π * t) ^ 3 := by
        simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have hc : cos (2 * π * s) = cos (2 * π * t) :=
        (Odd.strictMono_pow (by decide : Odd 3)).injective h0
      have hs : sin (2 * π * s) = sin (2 * π * t) := by
        simpa [hc] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      refine unknot.coe_eq_of_curve_eq ?_
      simp [unknot_curve, hc, hs])

lemma tangentCircle_curve (t : ℝ) :
    tangentCircle.curve t = !₂[cos (2 * π * t) ^ 3, sin (2 * π * t) + cos (2 * π * t), 0] :=
  rfl

end Canon.Knot

end
