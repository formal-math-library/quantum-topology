/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedAnnulus
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Homfly.FramedSkein.LoopBands
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Loops
import Canon.Lemmas.SkeinStructure.SolidTorus.Reversal
import Canon.Lemmas.SkeinStructure.Spanning.Framing

/-!
# Helices in the thickened annulus

A helix winding `p > 0` times counterclockwise around the thickened annulus is, up to its framing
and a motion of its core, the closure of the product of all Artin generators on `p` strands: the
closed curve with `p - 1` positive crossings.  Its core is carried by a family of Möbius
transformations to a torus knot, whose braid is read off the loop of configurations.

## Main results

* `SkeinStructure.Spanning.wordClass_eq_of_isConj`: conjugate braids have closed braids of one
  class.
* `SkeinStructure.Spanning.mk_mem_iff_closure_of_helix`: a submodule contains a link with the core
  of a helix exactly if it contains the closed curve with positive crossings.
* `SkeinStructure.Spanning.mk_mem_iff_closureReversed_of_helix`: the same for the helix run
  backwards.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Braid Braid.ClosedBraid Skein Skein.Fibred Homfly Homfly.LoopBands

/-- Conjugate braids have closed braids of one class. -/
theorem wordClass_eq_of_isConj {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : IsConj (BraidGroup.mk n (FreeGroup.mk w)) (BraidGroup.mk n (FreeGroup.mk w'))) :
    wordClass w = wordClass w' := by
  have key : ∀ {x y : List (Fin (n - 1) × Bool)},
      BraidGroup.mk n (FreeGroup.mk x) = BraidGroup.mk n (FreeGroup.mk y) →
        wordClass x = wordClass y := fun {x y} hxy => by
    rw [← mk_band_eq_wordClass, ← mk_band_eq_wordClass]
    exact mk_band_eq_of_mk_eq hxy
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨u, rfl⟩ := exists_word c
  obtain ⟨u', hu'⟩ := exists_word (BraidGroup.mk n (FreeGroup.mk u))⁻¹
  calc wordClass w = wordClass (u' ++ u ++ w) :=
        key (by rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, hu']; simp)
    _ = wordClass (u ++ w ++ u') := by
        rw [List.append_assoc]
        exact BraidGroup.wordInvariant_rotate wordClass wordClass_rotate u' (u ++ w)
    _ = wordClass w' :=
        key (by rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, hu', hc])

/-- The torus loop with one twist has the class of the closed braid with all generators positive
in increasing order. -/
theorem loopClass_torus_one {p : ℕ} (hp : 0 < p) :
    loopClass (isConfLoop_torus hp Nat.one_pos (le_refl (0 : ℝ)) zero_lt_one 0) =
      wordClass (List.ofFn fun l : Fin (p - 1) => (l, true)) := by
  rcases (Nat.one_le_iff_ne_zero.2 hp.ne').eq_or_lt' with rfl | hp2
  · have hidle : IdleOn (torusRadius 1 1 0 0) (Equiv.refl (Fin 1)) 0 (2 * Real.pi) :=
      fun θ _ a b hab => absurd hab (by simp [Subsingleton.elim a b])
    exact AnnulusClosure.loopClass_eq_of_readsOn
      (isConfLoop_torus hp Nat.one_pos (le_refl (0 : ℝ)) zero_lt_one 0)
      (w := []) (show ReadsOn _ _ [] (Equiv.refl (Fin 1)) 0 _ from ⟨Real.two_pi_pos, hidle⟩)
  · have ha0 := trackParam_nonneg (torusWidth_pos hp).le (torusWidth_le hp)
    have ha1 := trackParam_lt_one (torusWidth_pos hp) (torusWidth_le hp)
    have hhom := (confHomotopic_torus hp Nat.one_pos ha0 ha1 0).trans
      (confHomotopic_torus_phase hp Nat.one_pos ha0 ha1)
    obtain ⟨W, hW, hread⟩ := exists_readsOn_torus_step hp2 Nat.one_pos
    rw [Nat.cast_one, div_one] at hread
    rw [loopClass_eq_of_confHomotopic hhom _ hhom.isConfLoop_right,
      AnnulusClosure.loopClass_eq_of_readsOn hhom.isConfLoop_right hread]
    refine wordClass_eq_of_isConj ?_
    rw [mk_torus_step_word hW, List.ofFn_eq_map, mk_map_true_eq_prod, ← torusBraid_one_right]
    simpa using (isConj_torusBraid_dualGarside_zpow p 1).symm

/-- A family of cores which carries the torus knot with one twist to the helix. -/
theorem exists_isCoreFamily_helix {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ → Fin 1 → ℝ → (Circle × ℝ) × ℝ,
      IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) C ∧
      (∀ i s, C 0 i s = ((Circle.exp (2 * Real.pi * p * s), -trackRadius 0 (2 * Real.pi * s)),
        trackHeight 0 (2 * Real.pi * s))) ∧
      ∀ i s, C 1 i s = ((Circle.exp (2 * Real.pi * p * s), -Real.sin (2 * Real.pi * s)),
        Real.cos (2 * Real.pi * s)) := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs2' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set c : ℝ → ℝ := fun u => Real.smoothTransition (1 - u) / √2 with hcdef
  have hc0 : ∀ u, 0 ≤ c u := fun u => div_nonneg (Real.smoothTransition.nonneg _) hs2.le
  have hc1 : ∀ u, c u < 1 := fun u => by
    rw [hcdef, div_lt_one hs2]
    exact (Real.smoothTransition.le_one _).trans_lt (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hc : ContDiff ℝ ∞ c :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _
  have hden : ∀ u s : ℝ, 0 < 1 - c u * Real.sin s := fun u s => by
    nlinarith [hc0 u, hc1 u, Real.sin_le_one s, Real.neg_one_le_sin s]
  have hrt : ∀ u, 0 < 1 - c u ^ 2 := fun u => by nlinarith [hc0 u, hc1 u]
  refine ⟨fun u _ s => ((Circle.exp (2 * Real.pi * p * s),
      -(2 * c u + (Real.sin (2 * Real.pi * s) - c u) / (1 - c u * Real.sin (2 * Real.pi * s)))),
      √(1 - c u ^ 2) * Real.cos (2 * Real.pi * s) / (1 - c u * Real.sin (2 * Real.pi * s))),
    ⟨fun _ => ?_, fun u _ => ⟨fun _ => ?_, fun _ s => ?_, fun _ s => ?_, fun i j s s' he => ?_,
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩⟩, fun _ s => ?_, fun _ s => ?_⟩
  · have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Real.pi * q.2 :=
      contDiff_const.mul contDiff_snd
    have hsn := Real.contDiff_sin.comp hθ
    have hcu : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 := hc.comp contDiff_fst
    have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - c q.1 * Real.sin (2 * Real.pi * q.2) :=
      contDiff_const.sub (hcu.mul hsn)
    exact ((contMDiff_circleExp.comp (contDiff_const.mul contDiff_snd).contMDiff).prodMk
      (((contDiff_const.mul hcu).add
        ((hsn.sub hcu).div hd fun q => (hden _ _).ne')).neg.contMDiff)).prodMk
      ((((contDiff_const.sub (hcu.pow 2)).sqrt fun q => (hrt _).ne').mul
        (Real.contDiff_cos.comp hθ)).div hd fun q => (hden _ _).ne').contMDiff
  · have hθ : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * s := contDiff_const.mul contDiff_id
    have hd : ContDiff ℝ ∞ fun s : ℝ => 1 - c u * Real.sin (2 * Real.pi * s) :=
      contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp hθ))
    exact ((contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).prodMk
      ((contDiff_const.add (((Real.contDiff_sin.comp hθ).sub contDiff_const).div hd
        fun s => (hden _ _).ne')).neg.contMDiff)).prodMk
      ((contDiff_const.mul (Real.contDiff_cos.comp hθ)).div hd
        fun s => (hden _ _).ne').contMDiff
  · simp only [mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
    refine Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨p, by push_cast; ring⟩) rfl) rfl
  · set f : ℝ → (Circle × ℝ) × ℝ := fun s => ((Circle.exp (2 * Real.pi * p * s),
      -(2 * c u + (Real.sin (2 * Real.pi * s) - c u) / (1 - c u * Real.sin (2 * Real.pi * s)))),
      √(1 - c u ^ 2) * Real.cos (2 * Real.pi * s) / (1 - c u * Real.sin (2 * Real.pi * s)))
      with hfdef
    show Function.Injective (mfderiv 𝓘(ℝ, ℝ) _ f s)
    let g : (Circle × ℝ) × ℝ → ℂ := fun x => (x.1.1 : ℂ)
    have hg : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ g :=
      ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_fst.comp contMDiff_fst)
    have hθ : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * s := contDiff_const.mul contDiff_id
    have hd : ContDiff ℝ ∞ fun s : ℝ => 1 - c u * Real.sin (2 * Real.pi * s) :=
      contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp hθ))
    have hf : ContMDiff 𝓘(ℝ, ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ f :=
      ((contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).prodMk
        ((contDiff_const.add (((Real.contDiff_sin.comp hθ).sub contDiff_const).div hd
          fun s => (hden _ _).ne')).neg.contMDiff)).prodMk
        ((contDiff_const.mul (Real.contDiff_cos.comp hθ)).div hd
          fun s => (hden _ _).ne').contMDiff
    have hcomp := mfderiv_comp s (hg.mdifferentiableAt (by simp) (x := f s))
      (hf.mdifferentiableAt (by simp) (x := s))
    refine Function.Injective.of_comp (f := mfderiv _ 𝓘(ℝ, ℂ) g (f s)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hcomp, mfderiv_eq_fderiv]
    have he := (((hasDerivAt_id s).const_mul (2 * Real.pi * (p : ℝ))).ofReal_comp.mul_const
      Complex.I).cexp
    have heq : g ∘ f = fun x => Complex.exp (((2 * Real.pi * p * id x : ℝ) : ℂ) * Complex.I) := by
      funext x
      simp [g, hfdef, Circle.coe_exp]
    rw [heq, he.hasFDerivAt.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    replace hx : (show ℝ from x) • (Complex.exp (((2 * Real.pi * p * id s : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi * p * 1 : ℝ) : ℂ) * Complex.I)) = 0 := hx
    exact (smul_eq_zero.1 hx).resolve_right
      (mul_ne_zero (Complex.exp_ne_zero _) (by simp [Real.pi_ne_zero, hp.ne']))
  · refine ⟨Subsingleton.elim i j, ?_⟩
    simp only [Prod.mk.injEq, neg_inj, add_right_inj] at he
    obtain ⟨⟨-, hX⟩, hY⟩ := he
    have d := hden u (2 * Real.pi * s)
    have d' := hden u (2 * Real.pi * s')
    have hS : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by
      rw [div_eq_div_iff d.ne' d'.ne'] at hX
      exact mul_left_cancel₀ (hrt u).ne' (by linear_combination hX)
    have hC : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by
      rw [hS, div_left_inj' d'.ne'] at hY
      exact mul_left_cancel₀ (Real.sqrt_pos.2 (hrt u)).ne' hY
    have he : Circle.exp (2 * Real.pi * s') = Circle.exp (2 * Real.pi * s) := by
      ext
      rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hS, hC]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)⟩
  · have h0 : c 0 = 1 / √2 := by simp [hcdef, Real.smoothTransition.one]
    have hsq : √(1 - (1 / √2) ^ 2) = 1 / √2 := by
      rw [show 1 - (1 / √2) ^ 2 = (1 / √2) ^ 2 by field_simp; linear_combination hs2']
      exact Real.sqrt_sq (by positivity)
    have hd : 0 < √2 - Real.sin (2 * Real.pi * s) := by
      linarith [Real.sin_le_one (2 * Real.pi * s),
        Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 2 by norm_num)]
    simp only [h0, hsq, trackRadius, trackHeight, trackU_zero, trackV_zero]
    refine Prod.ext (Prod.ext rfl ?_) ?_ <;> simp only
    · rw [neg_inj]
      field_simp
      linear_combination Real.sin (2 * Real.pi * s) * hs2'
    · field_simp
  · have h1 : c 1 = 0 := by simp [hcdef, Real.smoothTransition.zero]
    simp [h1]

variable {R : Type*} [CommRing R] {a z δ : R}
  (S : Submodule R (FramedSkeinAlgebra Skein.annulusOrientation a z δ))
  {p : ℕ} {b : Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ}

/-- When the framing parameter is a unit, a submodule contains a link whose core is the positive
helix winding `p` times exactly if it contains the closure of the product of all generators. -/
theorem mk_mem_iff_closure_of_helix (ha : IsUnit a) (hp : 0 < p)
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hcore : ∀ i s, b i (s, 0) = ((Circle.exp (2 * Real.pi * p * s),
      -Real.sin (2 * Real.pi * s)), Real.cos (2 * Real.pi * s))) :
    FramedSkein.mk _ a z δ b hb ∈ S ↔
      FramedAnnulus.closure a z δ (List.ofFn fun l : Fin (p - 1) => (l, true)) ∈ S := by
  obtain ⟨C, hC, hC0, hC1⟩ := exists_isCoreFamily_helix hp
  have hl := isConfLoop_torus hp Nat.one_pos (le_refl (0 : ℝ)) zero_lt_one 0
  obtain ⟨ε, hε⟩ := exists_width hl
  have hf : IsBase (finRotate p ^ 1) fun _ : Fin 1 => (⟨0, hp⟩ : Fin p) := fun k =>
    ⟨0, sameCycle_finRotate_pow hp (Nat.coprime_one_left p) _ k,
      fun c _ => Subsingleton.elim _ _⟩
  have hbT := isBandFamily hl hε hf
  have hT : FramedSkein.mk _ a z δ _ hbT =
      FramedAnnulus.closure a z δ (List.ofFn fun l : Fin (p - 1) => (l, true)) := by
    refine FramedSkein.mk_congr _ a z δ ?_
    rw [mk_eq_loopClass hl hε hf, loopClass_torus_one hp]
    exact (mk_band_eq_wordClass _).symm
  rw [← hT]
  refine (mk_mem_iff_of_isCoreFamily S (by simp) ha hC hbT hb (fun i s => ?_) fun i s => ?_).symm
  · rw [hC0]
    have e : torusAngle p 1 0 (⟨0, hp⟩ : Fin p) (2 * Real.pi * p * s) = 2 * Real.pi * s := by
      have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
      unfold torusAngle
      field_simp
      simp
    have hper : Function.minimalPeriod (finRotate p) (⟨0, hp⟩ : Fin p) = p := by
      simpa using minimalPeriod_finRotate_pow (Nat.coprime_one_left p) (⟨0, hp⟩ : Fin p)
    simp [LoopBands.band, LoopBands.angle, hper, torusRadius, torusHeight, e]
  · rw [hcore, hC1]

/-- When the framing parameter is a unit, a submodule contains a link whose core is the positive
helix run backwards exactly if it contains the reversed closure of the product of all
generators. -/
theorem mk_mem_iff_closureReversed_of_helix (ha : IsUnit a) (hp : 0 < p)
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hcore : ∀ i s, b i (s, 0) = ((Circle.exp (-(2 * Real.pi * p * s)),
      Real.sin (2 * Real.pi * s)), Real.cos (2 * Real.pi * s))) :
    FramedSkein.mk _ a z δ b hb ∈ S ↔
      FramedAnnulus.closureReversed a z δ (List.ofFn fun l : Fin (p - 1) => (l, true)) ∈ S := by
  obtain ⟨r, -, hr⟩ := exists_reversal a z δ (thickenedOrientation Skein.annulusOrientation)
  have h := mk_mem_iff_closure_of_helix (S.comap r.toLinearMap) (b := fun i q => b i (-q.1, q.2))
    ha hp hb.comp_reverse fun i s => by
      show b i (-s, 0) = _
      simp [hcore, mul_neg]
  have e : FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ
      (fun i q => b i (-(-q.1), q.2)) hb.comp_reverse.comp_reverse =
        FramedSkein.mk _ a z δ b hb :=
    FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => by simp)
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at h
  rw [hr, e, FramedAnnulus.closure, hr] at h
  exact h

end SkeinStructure.Spanning
