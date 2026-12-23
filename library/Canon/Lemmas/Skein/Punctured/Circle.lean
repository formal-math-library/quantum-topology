/-
Circles round the origin as lifted curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Line

/-!
# Circles round the origin as lifted curves

The circles of radius less than `1 / 2` round the origin of the plane are lifts of simple closed
curves of the once-punctured torus, and all of them have the class of the loop round the
puncture.

## Main results

* `Skein.Punctured.isPLoop_circleLoop`: a circle of radius less than `1 / 2` round the origin is
  the lift of a simple closed curve.
* `Skein.Punctured.pClass_circleLoop`: all these circles have the class of the loop round the
  puncture.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The circle of radius `ρ` about the origin of the plane, run through once in one unit of
time. -/
def circleLoop (ρ : ℝ) (s : ℝ) : ℝ × ℝ :=
  ρ • (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s))

/-- A convex combination of two positive numbers is positive. -/
theorem convexCombination_pos {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    0 < (1 - σ) * a + σ * b := by
  rcases le_total σ (1 / 2) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) ha.le, mul_nonneg h0 hb.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) ha.le, mul_nonneg (sub_nonneg.2 h) hb.le]

/-- An integer which is the product of a number between `0` and `1 / 2` and the difference of
two numbers between `-1` and `1` vanishes. -/
theorem intCast_eq_zero_of_mul_sub_eq {ρ x y : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) {m : ℤ} (h : ρ * x - ρ * y = m) :
    m = 0 := by
  have hm : |(m : ℝ)| < 1 := by
    rw [← h, abs_lt]
    constructor
    · nlinarith [mul_nonneg h0.le (sub_nonneg.2 hx.2), mul_nonneg h0.le (sub_nonneg.2 hy.1),
        hx.1, hy.2]
    · nlinarith [mul_nonneg h0.le (sub_nonneg.2 hx.1), mul_nonneg h0.le (sub_nonneg.2 hy.2),
        hx.2, hy.1]
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast hm)

/-- A circle of radius less than `1 / 2` round the origin is the lift of a simple closed
curve which closes up in the plane. -/
theorem isPLoop_circleLoop {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) : IsPLoop (circleLoop ρ) 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcos : ∀ x : ℝ, Real.cos x ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hsin : ∀ x : ℝ, Real.sin x ∈ Icc (-1 : ℝ) 1 := fun x =>
    ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s s' h => ?_⟩
  · exact ContDiff.const_smul ρ
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · simp only [circleLoop, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp
  · have hd1 : HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).cos
    have hd2 : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).sin
    have hd3 : HasDerivAt (circleLoop ρ) (ρ •
        (-Real.sin (2 * Real.pi * s) * (2 * Real.pi),
          Real.cos (2 * Real.pi * s) * (2 * Real.pi))) s :=
      (hd1.prodMk hd2).const_smul ρ
    rw [hd3.deriv]
    intro hz
    have e1 : Real.sin (2 * Real.pi * s) = 0 := by
      have h3 : ρ * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) = 0 := by
        simpa using congrArg Prod.fst hz
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h h0.ne'
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · exact absurd h hpi.ne'
    have e2 : Real.cos (2 * Real.pi * s) = 0 := by
      have h3 : ρ * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) = 0 := by
        simpa using congrArg Prod.snd hz
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h h0.ne'
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hpi.ne'
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]
  · intro hmem
    obtain ⟨m, n, hmn⟩ := mem_lattice_iff_exists_eq_mk.1 hmem
    have e1 : ρ * Real.cos (2 * Real.pi * s) - ρ * 0 = m := by
      simpa [circleLoop] using congrArg Prod.fst hmn
    have e2 : ρ * Real.sin (2 * Real.pi * s) - ρ * 0 = n := by
      simpa [circleLoop] using congrArg Prod.snd hmn
    rw [intCast_eq_zero_of_mul_sub_eq h0 h1 (hcos _) hzero e1, Int.cast_zero, mul_zero,
      sub_zero] at e1
    rw [intCast_eq_zero_of_mul_sub_eq h0 h1 (hsin _) hzero e2, Int.cast_zero, mul_zero,
      sub_zero] at e2
    have e1' : Real.cos (2 * Real.pi * s) = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h h0.ne'
      · exact h
    have e2' : Real.sin (2 * Real.pi * s) = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact absurd h h0.ne'
      · exact h
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]
  · obtain ⟨m, n, hmn⟩ := mem_lattice_iff_exists_eq_mk.1 h
    have e1 : ρ * Real.cos (2 * Real.pi * s) - ρ * Real.cos (2 * Real.pi * s') = m := by
      simpa [circleLoop] using congrArg Prod.fst hmn
    have e2 : ρ * Real.sin (2 * Real.pi * s) - ρ * Real.sin (2 * Real.pi * s') = n := by
      simpa [circleLoop] using congrArg Prod.snd hmn
    rw [intCast_eq_zero_of_mul_sub_eq h0 h1 (hcos _) (hcos _) e1, Int.cast_zero, ← mul_sub]
      at e1
    rw [intCast_eq_zero_of_mul_sub_eq h0 h1 (hsin _) (hsin _) e2, Int.cast_zero, ← mul_sub]
      at e2
    have e1' : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h h0.ne'
      · exact sub_eq_zero.1 h
    have e2' : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact absurd h h0.ne'
      · exact sub_eq_zero.1 h
    have hang : ((2 * Real.pi * s' : ℝ) : Real.Angle) = ((2 * Real.pi * s : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj (by simpa using e1'.symm) (by simpa using e2'.symm)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    refine ⟨k, ?_⟩
    have h3 : 2 * Real.pi * (s' - (s + k)) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hpi.ne'
    · linarith

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- All circles of radius less than `1 / 2` round the origin have the class of the loop round
the puncture: they are joined to the circle of radius `1 / (2π)` by a family of circles. -/
theorem pClass_circleLoop {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) :
    pClass o' R A ![circleLoop ρ] = punctureClass o' R A := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hr0 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hr1 : 1 / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_div_iff₀ hpi (by norm_num)]
    linarith
  -- the moving radius
  set β : ℝ → ℝ := fun τ => ρ + Real.smoothTransition τ * (1 / (2 * Real.pi) - ρ) with hβ
  have hβsm : ContDiff ℝ ∞ β :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hβeq : ∀ τ, β τ = (1 - Real.smoothTransition τ) * ρ +
      Real.smoothTransition τ * (1 / (2 * Real.pi)) := by
    intro τ
    simp only [hβ]
    ring
  have hβpos : ∀ τ, 0 < β τ := by
    intro τ
    rw [hβeq]
    exact convexCombination_pos h0 hr0 (Real.smoothTransition.nonneg τ)
      (Real.smoothTransition.le_one τ)
  have hβlt : ∀ τ, β τ < 1 / 2 := by
    intro τ
    have h := convexCombination_pos (sub_pos.2 h1) (sub_pos.2 hr1)
      (Real.smoothTransition.nonneg τ) (Real.smoothTransition.le_one τ)
    rw [hβeq]
    linarith
  have hloop : ∀ τ, IsPLoop (circleLoop (β τ)) 0 := fun τ =>
    isPLoop_circleLoop (hβpos τ) (hβlt τ)
  have hoff : ∀ τ s : ℝ, circleLoop (β τ) s ∉ lattice := fun τ s => (hloop τ).2.2.2.1 s
  -- the family of links
  have key : ∀ τ : ℝ, ∃ K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
      (∀ i t, K i t = proj (circleLoop (β τ) (t / (2 * Real.pi)))) ∧
        K.carrier = pSet ![circleLoop (β τ)] :=
    fun τ => (hloop τ).exists_link
  choose Φ hΦ hcar using key
  have hsmooth : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : ℝ × ℝ => Φ p.1 i p.2 := by
    intro i
    have hfun : (fun p : ℝ × ℝ => Φ p.1 i p.2) =
        fun p : ℝ × ℝ => proj (circleLoop (β p.1) (p.2 / (2 * Real.pi))) :=
      funext fun p => hΦ p.1 i p.2
    rw [hfun]
    refine contMDiff_proj_comp ?_ fun p => hoff p.1 _
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hcd : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        β p.1 • (Real.cos (2 * Real.pi * (p.2 / (2 * Real.pi))),
          Real.sin (2 * Real.pi * (p.2 / (2 * Real.pi)))) :=
      (hβsm.comp contDiff_fst).smul
        ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.div_const _))).prodMk
          (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.div_const _))))
    exact hcd.contMDiff
  have hfam := SkeinModule.mk_ofSet_eq_of_link_family (thickenedOrientation o') R A hsmooth
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
  have hβ0 : β 0 = ρ := by simp [hβ, Real.smoothTransition.zero]
  have hβ1 : β 1 = 1 / (2 * Real.pi) := by simp [hβ, Real.smoothTransition.one]
  rw [hcar 0, hcar 1, hβ0, hβ1] at hfam
  rw [punctureClass, pClass_eq_mk_ofSet, pClass_eq_mk_ofSet]
  exact hfam

end Skein.Punctured
