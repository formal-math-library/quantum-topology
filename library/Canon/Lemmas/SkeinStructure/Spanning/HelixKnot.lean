/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.SkeinStructure.Spanning.AnnulusCurve
import Canon.Lemmas.SkeinStructure.Spanning.Framing
import Canon.Surface.Annulus

/-!
# The helices of the thickened annulus

The helix `H_k` goes `k` times around the core of the thickened annulus while it turns once
around it, in the sense given by the sign of `k`, so that it is the closed positive braid with one
cycle for either sign.  Every knot over a diagram of the annulus is, up to smoothings, such a
helix; the helix without turns is a trivial circle.

## Main definitions and results

* `SkeinStructure.Spanning.helixSign k`: the sense of turning.
* `SkeinStructure.Spanning.helixBand k`, `SkeinStructure.Spanning.helixClass a z δ k`: the helix
  and its class.
* `SkeinStructure.Spanning.helixBand_core`: its core.
* `SkeinStructure.Spanning.helixClass_zero_mem_span`: the helix without turns is a scalar.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Skein Skein.Fibred Homfly

/-- The sense in which the helix with `k` turns around the core turns about it. -/
def helixSign (k : ℤ) : ℝ := if 0 < k then 1 else -1

/-- The sense of a helix is a sign. -/
theorem helixSign_mul_self (k : ℤ) : helixSign k * helixSign k = 1 := by
  unfold helixSign
  split_ifs <;> norm_num

/-- The band along the helix with `k` turns around the core: at the parameters `(s, t)` it is at
the distance `1 + t / 2` from the core, at the angle `helixSign k * 2 π s` of the plane of the place
across the annulus and the height. -/
def helixBand (k : ℤ) (_ : Fin 1) (p : ℝ × ℝ) : (Circle × ℝ) × ℝ :=
  ((Circle.exp (2 * π * (k * p.1)), (1 + p.2 / 2) * cos (2 * π * p.1)),
    helixSign k * ((1 + p.2 / 2) * sin (2 * π * p.1)))

/-- The core of the helix, by coordinates. -/
theorem helixBand_core (k : ℤ) (i : Fin 1) (s : ℝ) :
    helixBand k i (s, 0) =
      annulusCurve (fun s => k * s) (fun s => cos (2 * π * s))
        (fun s => helixSign k * sin (2 * π * s)) i s := by
  simp [helixBand, annulusCurve]

/-- The helix is a family of bands. -/
theorem isBandFamily_helixBand (k : ℤ) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (helixBand k) := by
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (helixBand k i) :=
    fun _ => ((contMDiff_circleExp.comp
      (contDiff_const.mul (contDiff_const.mul contDiff_fst)).contMDiff).prodMk
      (((contDiff_const.add (contDiff_snd.div_const 2)).mul
        (contDiff_cos.comp (contDiff_const.mul contDiff_fst))).contMDiff)).prodMk
      ((contDiff_const.mul ((contDiff_const.add (contDiff_snd.div_const 2)).mul
        (contDiff_sin.comp (contDiff_const.mul contDiff_fst)))).contMDiff)
  refine ⟨hc, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' he =>
    ⟨Subsingleton.elim i j, ?_⟩, fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · refine Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨k, ?_⟩) ?_) ?_
    · ring
    · simp only [helixBand]
      rw [mul_add, mul_one, cos_add_two_pi]
    · simp only [helixBand]
      rw [mul_add, mul_one, sin_add_two_pi]
  · let side : (Circle × ℝ) × ℝ → ℝ × ℝ := fun q => (q.1.2, q.2)
    have hside : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ side :=
      (contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd
    have hcomp := mfderiv_comp (s, t) (hside.mdifferentiableAt (by simp))
      ((hc i).mdifferentiableAt (x := (s, t)) (by simp))
    refine Injective.of_comp (f := mfderiv _ 𝓘(ℝ, ℝ × ℝ) side (helixBand k i (s, t))) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hcomp, mfderiv_eq_fderiv]
    show Injective (fderiv ℝ (fun p : ℝ × ℝ => ((1 + p.2 / 2) * cos (2 * π * p.1),
      helixSign k * ((1 + p.2 / 2) * sin (2 * π * p.1)))) (s, t))
    have hr : HasFDerivAt (fun p : ℝ × ℝ => 1 + p.2 / 2) ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, t) := by
      simpa [div_eq_inv_mul] using
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, t) : ℝ × ℝ))).const_mul (2 : ℝ)⁻¹).const_add (1 : ℝ)
    have hθ : HasFDerivAt (fun p : ℝ × ℝ => 2 * π * p.1)
        ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, t) : ℝ × ℝ))).const_mul (2 * π)
    erw [((hr.mul hθ.cos).prodMk ((hr.mul hθ.sin).const_mul (helixSign k))).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    replace h2 := (mul_eq_zero.1 h2).resolve_left fun h0 => by
      simpa [h0] using helixSign_mul_self k
    simp at h1 h2
    obtain ⟨x, y⟩ := v
    simp only at h1 h2
    set c := cos (2 * π * s)
    set d := sin (2 * π * s)
    have hcd : d ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
    have hrad : 0 < 1 + t / 2 := by linarith [(abs_le.1 ht).1]
    have hy : y = 0 := by linear_combination 2 * c * h1 + 2 * d * h2 - y * hcd
    have hx : x * (2 * π * (1 + t / 2)) = 0 := by
      linear_combination -d * h1 + c * h2 - x * (2 * π * (1 + t / 2)) * hcd
    refine Prod.ext ?_ hy
    exact (mul_eq_zero.1 hx).resolve_right (by positivity)
  · simp only [helixBand, Prod.mk.injEq] at he
    obtain ⟨⟨-, h1⟩, h2⟩ := he
    replace h2 := mul_left_cancel₀ (fun h0 => by simpa [h0] using helixSign_mul_self k) h2
    have h3 := sin_sq_add_cos_sq (2 * π * s)
    have h4 := sin_sq_add_cos_sq (2 * π * s')
    have hsq : (1 + t / 2) ^ 2 = (1 + t' / 2) ^ 2 := by
      calc (1 + t / 2) ^ 2
          = ((1 + t / 2) * sin (2 * π * s)) ^ 2 + ((1 + t / 2) * cos (2 * π * s)) ^ 2 := by
            linear_combination -(1 + t / 2) ^ 2 * h3
        _ = (1 + t' / 2) ^ 2 := by rw [h1, h2]; linear_combination (1 + t' / 2) ^ 2 * h4
    have hpos : 0 < 1 + t / 2 := by linarith [(abs_le.1 ht).1]
    have hr : 1 + t / 2 = 1 + t' / 2 :=
      (sq_eq_sq₀ hpos.le (by linarith [(abs_le.1 ht').1])).1 hsq
    refine ⟨by linarith, ?_⟩
    rw [← hr] at h1 h2
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hpos.ne' h1) (mul_left_cancel₀ hpos.ne' h2))
    refine ⟨-m, ?_⟩
    push_cast
    nlinarith [pi_pos]

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The class of the helix with `k` turns around the core. -/
def helixClass (k : ℤ) : FramedSkeinAlgebra annulusOrientation a z δ :=
  FramedSkein.mk _ a z δ (helixBand k) (isBandFamily_helixBand k)

/-- The ball of the thickened annulus whose equatorial plane is that of the place across the
annulus and the height. -/
def sideBall (p : EuclideanSpace ℝ (Fin 3)) : (Circle × ℝ) × ℝ :=
  ((Circle.exp (arctan (p 2)), p 0), p 1)

/-- The side ball is smooth. -/
theorem contMDiff_sideBall :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ sideBall := by
  have hp : ∀ k, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    contDiff_piLp_apply (p := 2)
  exact ((contMDiff_circleExp.comp (contDiff_arctan.comp (hp 2)).contMDiff).prodMk
    (hp 0).contMDiff).prodMk (hp 1).contMDiff

/-- The side ball is injective. -/
theorem injective_sideBall : Injective sideBall := by
  intro p q h
  simp only [sideBall, Prod.mk.injEq] at h
  obtain ⟨⟨h2, h0⟩, h1⟩ := h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
  have hb : |(m : ℝ) * (2 * π)| < 1 * (2 * π) := by
    rw [show (m : ℝ) * (2 * π) = arctan (p 2) - arctan (q 2) by linarith, abs_lt]
    constructor <;> linarith [arctan_lt_pi_div_two (p 2), neg_pi_div_two_lt_arctan (p 2),
      arctan_lt_pi_div_two (q 2), neg_pi_div_two_lt_arctan (q 2), pi_pos]
  rw [abs_mul, abs_of_pos two_pi_pos] at hb
  have hm1 := lt_of_mul_lt_mul_right hb two_pi_pos.le
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
  have h2' : p 2 = q 2 := arctan_injective (by simpa [hm0] using hm)
  ext k
  fin_cases k <;> assumption

/-- The differential of the side ball is bijective. -/
theorem bijective_mfderiv_sideBall (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      sideBall p) := by
  set D := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) sideBall p
  have hinj : Injective D := by
    let flat : (Circle × ℝ) × ℝ → ℂ × ℝ × ℝ := fun q => ((q.1.1 : ℂ), q.1.2, q.2)
    have hflat : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ × ℝ) ∞ flat :=
      (ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_fst.comp contMDiff_fst)).prodMk_space
        ((contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd)
    have hcomp := mfderiv_comp p (hflat.mdifferentiableAt (by simp))
      (contMDiff_sideBall.mdifferentiableAt (x := p) (by simp))
    refine Injective.of_comp (f := mfderiv _ 𝓘(ℝ, ℂ × ℝ × ℝ) flat (sideBall p)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hcomp, mfderiv_eq_fderiv]
    show Injective (fderiv ℝ (flat ∘ sideBall) p)
    have hk : ∀ k : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q k)
        (EuclideanSpace.proj (𝕜 := ℝ) k) p := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have he : flat ∘ sideBall =
        fun q => (Complex.exp ((arctan (q 2) : ℂ) * Complex.I), q 0, q 1) := by
      funext q
      simp [flat, sideBall, Circle.coe_exp]
    rw [he]
    erw [((((Complex.ofRealCLM.hasFDerivAt.comp p (hk 2).arctan).mul_const Complex.I).cexp).prodMk
      ((hk 0).prodMk (hk 1))).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h2, h0, h1⟩ : _ ∧ _ ∧ _ :=
      ⟨congrArg Prod.fst hv, congrArg (fun q => q.2.1) hv, congrArg (fun q => q.2.2) hv⟩
    have hpos : (1 + p 2 ^ 2 : ℝ) ≠ 0 := by positivity
    simp [Complex.exp_ne_zero, Complex.I_ne_zero] at h2 h0 h1
    replace h2 := h2.resolve_left (by exact_mod_cast hpos)
    ext k
    fin_cases k <;> assumption
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ := D.toLinearMap
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) := by simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hdim).1 hinj⟩

/-- The core of the trivial circle of a ball. -/
theorem circleBand_core (φ : EuclideanSpace ℝ (Fin 3) → (Circle × ℝ) × ℝ) (i : Fin 1) (s : ℝ) :
    circleBand φ i (s, 0) = φ !₂[3 / 2 * cos (2 * π * s), 3 / 2 * sin (2 * π * s), 0] := by
  simp [circleBand, flatRing]

/-- The trivial circle of an injective oriented ball of the thickened annulus is a scalar. -/
theorem exists_mk_circleBand_mem_span {φ : EuclideanSpace ℝ (Fin 3) → (Circle × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation annulusOrientation) φ) (hinj : Injective φ) :
    ∃ hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (circleBand φ),
      FramedSkein.mk _ a z δ (circleBand φ) hb ∈
        Submodule.span R {(1 : FramedSkeinAlgebra annulusOrientation a z δ)} := by
  have hc0 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (circleBand φ) := by
    have e : circleBand φ = fun _ p => φ (tiltedBand 0 p) := by
      funext i p
      simp [circleBand, tiltedBand, flatRing]
    rw [e]
    exact (isBandFamily_tiltedBand 0).comp_of_preserves hφ.1 hinj hφ.2.1
  refine ⟨hc0, ?_⟩
  have hempty : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → (Circle × ℝ) × ℝ) := IsBandFamily.of_fin_zero _
  have happ := hempty.append hc0 (Set.disjoint_left.2 fun _ ⟨i, _⟩ => i.elim0)
  have h := FramedSkein.mk_circle (a := a) (z := z) (δ := δ) hempty happ hφ
    (Set.disjoint_left.2 fun _ _ ⟨i, _⟩ => i.elim0)
  rw [FramedSkein.mk_congr _ a z δ (hb := hc0) (hb' := happ)
    (OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr (Nat.zero_add 1).symm) fun i => by
      have : finCongr (Nat.zero_add 1).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
      rw [this, Fin.append_right]), h]
  exact Submodule.smul_mem _ δ (Submodule.mem_span_singleton_self _)

/-- The helix without turns, stretched and turned over, to the trivial circle of the side ball. -/
theorem isCoreFamily_flippedHelix :
    IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun u => annulusCurve
      (fun s => sin (π * u) * sin (2 * π * s) / 8)
      (fun s => (1 + u / 2) * cos (2 * π * s))
      (fun s => -((1 + u / 2) * (cos (π * u) * sin (2 * π * s)))) := by
  refine isCoreFamily_annulusCurve (k := 0) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun u s => by simp [mul_add]) (fun u s => by simp [mul_add]) (fun u s => by simp [mul_add])
    (fun u hu s hy hh hx => ?_) (fun u hu s s' hy hh hx => ?_)
  all_goals have hr : (0 : ℝ) < 1 + u / 2 := by linarith [hu.1]
  all_goals have hu1 := sin_sq_add_cos_sq (π * u)
  · have hdc : HasDerivAt (fun r => cos (2 * π * r)) (-sin (2 * π * s) * (2 * π * 1)) s :=
      ((hasDerivAt_id s).const_mul (2 * π)).cos
    have hds : HasDerivAt (fun r => sin (2 * π * r)) (cos (2 * π * s) * (2 * π * 1)) s :=
      ((hasDerivAt_id s).const_mul (2 * π)).sin
    rw [(hdc.const_mul _).deriv] at hy
    rw [deriv.fun_neg, ((hds.const_mul _).const_mul _).deriv] at hh
    rw [((hds.const_mul _).div_const _).deriv] at hx
    have h3 := sin_sq_add_cos_sq (2 * π * s)
    simp [hr.ne', pi_ne_zero] at hy hh hx
    rw [hy, zero_pow two_ne_zero, zero_add] at h3
    have hc : cos (2 * π * s) ≠ 0 := fun h0 => by rw [h0] at h3; norm_num at h3
    rw [hh.resolve_right hc, hx.resolve_right hc] at hu1
    norm_num at hu1
  · obtain ⟨n, hn⟩ := hx
    have hn0 : n = 0 := by
      refine Int.abs_lt_one_iff.1 ?_
      have : |(n : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [abs_mul (sin (π * u)) (sin (2 * π * s)),
          abs_mul (sin (π * u)) (sin (2 * π * s')), le_abs_self (sin (π * u) * sin (2 * π * s)),
          le_abs_self (sin (π * u) * sin (2 * π * s')),
          neg_abs_le (sin (π * u) * sin (2 * π * s)), neg_abs_le (sin (π * u) * sin (2 * π * s')),
          abs_sin_le_one (π * u), abs_sin_le_one (2 * π * s), abs_sin_le_one (2 * π * s'),
          abs_nonneg (sin (π * u)), abs_nonneg (sin (2 * π * s)), abs_nonneg (sin (2 * π * s'))]
      exact_mod_cast this
    subst hn0
    push_cast at hn
    have h1 := mul_left_cancel₀ hr.ne' (neg_inj.1 hh)
    have h2 : sin (2 * π * s') = sin (2 * π * s) := by
      linear_combination (8 * sin (π * u)) * hn - cos (π * u) * h1 -
        (sin (2 * π * s') - sin (2 * π * s)) * hu1
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' hy).symm h2)
    exact ⟨m, by nlinarith [pi_pos]⟩

/-- The helix without turns, stretched and turned, to the trivial circle of the mirrored side
ball. -/
theorem isCoreFamily_turnedHelix :
    IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun u => annulusCurve (fun _ => 0)
      (fun s => (1 + u / 2) * cos (2 * π * s + π * u))
      (fun s => -((1 + u / 2) * sin (2 * π * s + π * u))) := by
  refine isCoreFamily_annulusCurve (k := 0) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun u s => by simp) (fun u s => ?_) (fun u s => ?_)
    (fun u hu s hy hh hx => ?_) (fun u hu s s' hy hh hx => ?_)
  · rw [show 2 * π * (s + 1) + π * u = 2 * π * s + π * u + 2 * π by ring, cos_add_two_pi]
  · rw [show 2 * π * (s + 1) + π * u = 2 * π * s + π * u + 2 * π by ring, sin_add_two_pi]
  all_goals have hr : (0 : ℝ) < 1 + u / 2 := by linarith [hu.1]
  · have hθ : HasDerivAt (fun r => 2 * π * r + π * u) (2 * π * 1) s :=
      ((hasDerivAt_id s).const_mul (2 * π)).add_const _
    rw [(hθ.cos.const_mul _).deriv] at hy
    rw [deriv.fun_neg, (hθ.sin.const_mul _).deriv] at hh
    simp [hr.ne', pi_ne_zero] at hy hh
    have h3 := sin_sq_add_cos_sq (2 * π * s + π * u)
    rw [hy, hh] at h3
    norm_num at h3
  · obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (mul_left_cancel₀ hr.ne' hy).symm (mul_left_cancel₀ hr.ne' (neg_inj.1 hh)).symm)
    exact ⟨m, by nlinarith [pi_pos]⟩

/-- **The helix without turns is a scalar**, for a unit framing parameter. -/
theorem helixClass_zero_mem_span (ha : IsUnit a) :
    helixClass a z δ 0 ∈ Submodule.span R {(1 : FramedSkeinAlgebra annulusOrientation a z δ)} := by
  have hE : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) = 3 := by simp
  have hprop : ∀ o' : Manifold.Orientation (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        ((Circle × ℝ) × ℝ),
      (Manifold.Orientation.euclidean 3).PreservesAt o' sideBall 0 →
        (Manifold.Orientation.euclidean 3).Preserves o' sideBall := fun o' h x =>
    h.of_isPreconnected isPreconnected_univ
      (fun y _ => (contMDiff_sideBall y).of_le (by simp))
      (fun y _ => bijective_mfderiv_sideBall y) (mem_univ 0) (mem_univ x)
  -- either orientation of the ball gives the circle in one of the two directions
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3)
    (thickenedOrientation annulusOrientation) (bijective_mfderiv_sideBall 0) with h | h
  · obtain ⟨hc, hmem⟩ := exists_mk_circleBand_mem_span a z δ
      ⟨contMDiff_sideBall, hprop _ h, injective_sideBall.injOn⟩ injective_sideBall
    refine (mk_mem_iff_of_isCoreFamily _ hE ha isCoreFamily_flippedHelix
      (isBandFamily_helixBand 0) hc (fun i s => ?_) (fun i s => ?_)).2 hmem
    · simp [helixBand, helixSign, annulusCurve]
    · simp [circleBand_core, sideBall, annulusCurve]
      norm_num
  · have hinj : Injective (sideBall ∘ crossingMirror) :=
      injective_sideBall.comp crossingMirror.injective
    obtain ⟨hc, hmem⟩ := exists_mk_circleBand_mem_span a z δ (IsOrientedBall.comp_crossingMirror
      ⟨contMDiff_sideBall, hprop _ h, injective_sideBall.injOn⟩) hinj
    refine (mk_mem_iff_of_isCoreFamily _ hE ha isCoreFamily_turnedHelix
      (isBandFamily_helixBand 0) hc (fun i s => ?_) (fun i s => ?_)).2 hmem
    · simp [helixBand, helixSign, annulusCurve]
    · simp [circleBand_core, sideBall, crossingMirror_apply, annulusCurve]
      norm_num

end SkeinStructure.Spanning
