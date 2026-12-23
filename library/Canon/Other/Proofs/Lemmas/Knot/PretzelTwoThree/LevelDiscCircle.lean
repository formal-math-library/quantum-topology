import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.GraphLattice
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.RoundCircle
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TopCurveLink

/-!
# The graph without turns bounds a disc

At the angle zero along the inner circle the disc inside a torus round it misses the model knot,
which crosses the solid torus on the other side. So the circle round the inner circle at that
angle is a trivial circle beside every link outside the torus: it shrinks inside the disc to a
small round circle, which is a trivial circle in a small box.

## Main results

* `Canon.PretzelTwoThree.mk_union_discCircle`
* `Canon.PretzelTwoThree.graphStackClass_graphZero`: the graph without turns beside outer cores.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℤ} {r : ℝ}

/-- Points on the positive half of the first axis near the inner circle are off the knot. -/
lemma notMem_modelKnot_of_pos {p : E} (h₀ : 0 < p 0)
    (h : (toSphereThree p).1 2 ^ 2 + (toSphereThree p).1 3 ^ 2 < 9 / 25) :
    p ∉ (modelKnot n).1.image := fun hp => by
  have e := (mem_sphereImage_modelKnot_iff h).1 ⟨p, hp, rfl⟩
  have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) e
  have hs : |(2 : ℝ) * π * chordShift ((toSphereThree p).1 3)| ≤ π / 2 := by
    have h1 := step_nonneg (1 / 10) (1 / 5) ((toSphereThree p).1 3)
    have h2 := step_le_one (1 / 10) (1 / 5) ((toSphereThree p).1 3)
    have h3 := step_nonneg (1 / 10) (1 / 5) (-(toSphereThree p).1 3)
    have h4 := step_le_one (1 / 10) (1 / 5) (-(toSphereThree p).1 3)
    rw [abs_le, chordShift]
    constructor <;> nlinarith [pi_pos]
  have hc := mul_nonneg (sqrt_nonneg (1 - (toSphereThree p).1 3 ^ 2))
    (cos_nonneg_of_mem_Icc (abs_le.1 hs))
  have hlt : 0 < (toSphereThree p).1 0 :=
    div_pos (mul_pos two_pos h₀) (by linarith [(show 0 ≤ sqLength p by
      unfold sqLength; positivity)])
  simp [chordVector] at e₀
  linarith

/-- The positive disc of the plane at the angle zero inside the torus lies inside the torus. -/
lemma side_sq_le_of_disc {p : E} (h₁ : p 1 = 0) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : √(1 - r ^ 2) * (p 0 ^ 2 + p 2 ^ 2 + 1) ≤ 2 * p 0) :
    (toSphereThree p).1 2 ^ 2 + (toSphereThree p).1 3 ^ 2 ≤ r ^ 2 := by
  set s := √(1 - r ^ 2)
  have hs : s ^ 2 = 1 - r ^ 2 := sq_sqrt (by nlinarith [hr.1, hr.2])
  have hsp : 0 < s := sqrt_pos.2 (by nlinarith [hr.1, hr.2])
  have hq : sqLength p = p 0 ^ 2 + p 2 ^ 2 := by simp [sqLength, h₁]
  have hpos : 0 < sqLength p + 1 := by rw [hq]; positivity
  have h0 : s ≤ (toSphereThree p).1 0 :=
    (le_div_iff₀ hpos).2 (by rw [hq]; linarith)
  nlinarith [SphereThree.sq_sum_eq_one (toSphereThree p), sq_nonneg ((toSphereThree p).1 1)]

/-- A circle of the plane at the angle zero, with the speed `e` of its parameter. -/
def discCircle (m ρ e t : ℝ) : E :=
  !₂[m + ρ * ((sin (2 * π * t) - e) / (1 - e * sin (2 * π * t))), 0,
    ρ * (√(1 - e ^ 2) * cos (2 * π * t) / (1 - e * sin (2 * π * t)))]

lemma one_sub_mul_sin_pos {e : ℝ} (he : e ^ 2 < 1) (t : ℝ) : 0 < 1 - e * sin (2 * π * t) := by
  nlinarith [sin_sq_le_one (2 * π * t), sq_nonneg (e - sin (2 * π * t))]

lemma discCircle_unit {e : ℝ} (he : e ^ 2 < 1) (t : ℝ) :
    ((sin (2 * π * t) - e) / (1 - e * sin (2 * π * t))) ^ 2 +
      (√(1 - e ^ 2) * cos (2 * π * t) / (1 - e * sin (2 * π * t))) ^ 2 = 1 := by
  have hd := (one_sub_mul_sin_pos he t).ne'
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hd), mul_pow,
    sq_sqrt (by linarith)]
  linear_combination (1 - e ^ 2) * sin_sq_add_cos_sq (2 * π * t)

/-- The circle at the angle zero on a torus is such a circle. -/
lemma torusPoint_eq_discCircle (hr : r ∈ Ioo (0 : ℝ) 1) (u : ℤ) (t : ℝ) :
    torusPoint ((u : ℝ), t, r) = discCircle (√(1 - r ^ 2))⁻¹ (r / √(1 - r ^ 2)) r t := by
  have hs : √(1 - r ^ 2) ≠ 0 := (sqrt_pos.2 (by nlinarith [hr.1, hr.2])).ne'
  have hd := (one_sub_mul_sin_pos (by nlinarith [hr.1, hr.2] : r ^ 2 < 1) t).ne'
  have hd' : 1 - r * sin (t * π * 2) ≠ 0 := by convert hd using 4; ring
  have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt (by nlinarith [hr.1, hr.2])
  have hc : cos (2 * π * u) = 1 := by rw [mul_comm, cos_int_mul_two_pi]
  have hn : sin (2 * π * u) = 0 := by
    rw [show 2 * π * (u : ℝ) = ((2 * u : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]
  ext i
  fin_cases i
  · simp [torusPoint, torusVector, stereographicExtension, discCircle, hc]
    field_simp
    linear_combination hsq
  · simp [torusPoint, torusVector, stereographicExtension, discCircle, hn]
  · simp [torusPoint, torusVector, stereographicExtension, discCircle]
    field_simp

lemma isSpaceKnot_discCircle {m ρ e : ℝ} (hρ : 0 < ρ) (he : e ^ 2 < 1) {a : ℝ} (ha : a ≠ 0) :
    Skein.IsSpaceKnot (discCircle m ρ e) fun _ => !₂[0, a, 0] where
  smooth := contDiff_euclidean.2 fun i => by
    have := fun t => (one_sub_mul_sin_pos he t).ne'
    fin_cases i <;> simp [discCircle] <;> fun_prop (disch := intro; apply this)
  smooth_framing := contDiff_const
  periodic t := by simp [discCircle, mul_add]
  injective s t h := by
    have h0 := congrArg (fun v : E => v 0) h
    have h2 := congrArg (fun v : E => v 2) h
    simp [discCircle, hρ.ne'] at h0 h2
    have hs := one_sub_mul_sin_pos he s
    have ht := one_sub_mul_sin_pos he t
    have e0 : sin (2 * π * s) = sin (2 * π * t) := by
      rw [div_eq_div_iff hs.ne' ht.ne'] at h0
      exact sub_eq_zero.1 ((mul_eq_zero.1 (show (1 - e ^ 2) *
        (sin (2 * π * s) - sin (2 * π * t)) = 0 by linear_combination h0)).resolve_left
          (by linarith))
    rw [e0, div_left_inj' ht.ne', mul_right_inj' (sqrt_pos.2 (by linarith)).ne'] at h2
    obtain ⟨k, hk⟩ := exists_int_of_cos_sin h2 e0
    exact ⟨-k, by push_cast; linarith⟩
  independent t := by
    have ha' : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hd := one_sub_mul_sin_pos he t
    have hden := (ha'.sin.const_mul e).const_sub 1
    have h0 := (((ha'.sin.sub_const e).div hden hd.ne').const_mul ρ).const_add m
    have h2 := ((ha'.cos.const_mul √(1 - e ^ 2)).div hden hd.ne').const_mul ρ
    have hD : DifferentiableAt ℝ (discCircle m ρ e) t :=
      (contDiff_euclidean.2 fun i => by
        have := fun t => (one_sub_mul_sin_pos he t).ne'
        fin_cases i <;> simp [discCircle] <;> fun_prop (disch := intro; apply this) :
          ContDiff ℝ ∞ (discCircle m ρ e)).differentiable (by simp) t
    have hcomp : ∀ i : Fin 3, HasDerivAt (fun u => discCircle m ρ e u i)
        (deriv (discCircle m ρ e) t i) t := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hD.hasDerivAt
    have v0 := (hcomp 0).unique h0
    have v1 := (hcomp 1).unique (hasDerivAt_const t (0 : ℝ))
    have v2 := (hcomp 2).unique h2
    rcases eq_or_ne (cos (2 * π * t)) 0 with hc | hc
    · refine Skein.linearIndependent_pair_of_minor 2 1 ?_
      have hsn : sin (2 * π * t) ≠ 0 := fun h => by
        simpa [h, hc] using sin_sq_add_cos_sq (2 * π * t)
      simp [v2, v1, hc, ha, hρ.ne', hsn, hd.ne', pi_ne_zero,
        (sqrt_pos.2 (by linarith : 0 < 1 - e ^ 2)).ne']
    · refine Skein.linearIndependent_pair_of_minor 0 1 ?_
      simp [v0, v1, ha, hρ.ne', hd.ne']
      intro h
      have : (1 - e ^ 2) * (2 * π * cos (2 * π * t)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · simp [pi_ne_zero, hc] at h'

/-- A circle in the disc at the angle zero inside a torus misses the knot and what lies outside
the torus. -/
lemma discCircle_off (hr : r ∈ Ioo (0 : ℝ) 1) (hr2 : r ^ 2 < 9 / 25) {C : Set SphereThree}
    (hC : ∀ p ∈ C, r ^ 2 < p.1 2 ^ 2 + p.1 3 ^ 2) {m ρ e : ℝ} (hρ : 0 ≤ ρ)
    (hm : m ≤ (√(1 - r ^ 2))⁻¹) (hle : (√(1 - r ^ 2))⁻¹ - m + ρ ≤ r / √(1 - r ^ 2))
    (he : e ^ 2 < 1) (t : ℝ) :
    discCircle m ρ e t ∉ (modelKnot n).1.image ∧ toSphereThree (discCircle m ρ e t) ∉ C := by
  set S := √(1 - r ^ 2)
  have hS : 0 < S := sqrt_pos.2 (by nlinarith [hr.1, hr.2])
  have hS2 : S ^ 2 = 1 - r ^ 2 := sq_sqrt (by nlinarith [hr.1, hr.2])
  have hu := discCircle_unit he t
  set X := (sin (2 * π * t) - e) / (1 - e * sin (2 * π * t)) with hX
  set Z := √(1 - e ^ 2) * cos (2 * π * t) / (1 - e * sin (2 * π * t)) with hZ
  have h1 : discCircle m ρ e t 1 = 0 := rfl
  have hX1 : |X| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hsq : (S⁻¹ - m + ρ) ^ 2 ≤ (r / S) ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
  have hin : (m + ρ * X - S⁻¹) ^ 2 + (ρ * Z) ^ 2 ≤ (r / S) ^ 2 := by
    have hu' : ρ ^ 2 * X ^ 2 + ρ ^ 2 * Z ^ 2 = ρ ^ 2 := by rw [← mul_add, hu, mul_one]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm) hρ) (by linarith [(abs_le.1 hX1).1] :
      (0 : ℝ) ≤ 1 + X)]
  have key : S * ((m + ρ * X) ^ 2 + (ρ * Z) ^ 2 + 1) ≤ 2 * (m + ρ * X) := by
    have := mul_le_mul_of_nonneg_left hin hS.le
    field_simp at this
    nlinarith
  have hside := side_sq_le_of_disc h1 hr (p := discCircle m ρ e t)
    (by simpa [discCircle, ← hX, ← hZ] using key)
  refine ⟨notMem_modelKnot_of_pos ?_ (lt_of_le_of_lt hside hr2), fun hp => ?_⟩
  · simp only [discCircle, PiLp.toLp_apply, Matrix.cons_val, ← hX]
    nlinarith [sq_nonneg (m + ρ * X), sq_nonneg (ρ * Z)]
  · exact absurd hside (not_le.2 (hC _ hp))

/-- A small box on the first axis round one is close to the inner circle. -/
lemma side_sq_le_of_near {p : E} (h₀ : |p 0 - 1| ≤ 6 / 100) (h₁ : |p 1| ≤ 6 / 100)
    (h₂ : |p 2| ≤ 6 / 100) :
    0 < p 0 ∧ (toSphereThree p).1 2 ^ 2 + (toSphereThree p).1 3 ^ 2 ≤ 1 / 50 := by
  obtain ⟨a₀, b₀⟩ := abs_le.1 h₀
  have hq : sqLength p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by simp [sqLength]
  have q₁ := sq_le_sq' (abs_le.1 h₁).1 (abs_le.1 h₁).2
  have q₂ := sq_le_sq' (abs_le.1 h₂).1 (abs_le.1 h₂).2
  have hl : (88 / 100 : ℝ) ≤ sqLength p := by nlinarith
  have hu : sqLength p ≤ 114 / 100 := by nlinarith
  refine ⟨by linarith, ?_⟩
  show (2 * p 2 / (sqLength p + 1)) ^ 2 + ((sqLength p - 1) / (sqLength p + 1)) ^ 2 ≤ _
  rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The affine map onto the small box. -/
def smallBox : E ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q 1 / 50, q 2 / 100, q 0 / 50]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p => !₂[50 * p 2, 50 * p 0, 100 * p 1]
      left_inv := fun p => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp }

lemma smallBox_apply (q : E) : smallBox q = !₂[q 1 / 50, q 2 / 100, q 0 / 50] := rfl

/-- At the top a circle at an integral angle along the inner circle, framed along the time, is a
trivial circle beside every link outside its torus. -/
theorem mk_union_discCircle (u : ℤ) {L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, topRadius ^ 2 < (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2)
    (hν : IsStraightBand n ν fun t => ((u : ℝ), t, 18 / 100)) (hd : Disjoint L.image ν.image)
    {R : Type*} [CommRing R] (A : Rˣ) :
    SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) •
        SkeinModule.mk (modelKnot n).complementOrientation R A L := by
  set r := topRadius with hrdef
  have hr' := topRadius_mem
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  have hr2 : r ^ 2 < 9 / 25 := by nlinarith [hr'.1, hr'.2]
  set S := √(1 - r ^ 2)
  have hS : 0 < S := sqrt_pos.2 (by nlinarith)
  have hS2 : S ^ 2 = 1 - r ^ 2 := sq_sqrt (by nlinarith)
  have hcurve : ∀ t, straightPoint n ((u : ℝ), t, 18 / 100) = discCircle S⁻¹ (r / S) r t :=
      fun t => by
    rw [straightPoint, levelShear_top (by norm_num), ← torusPoint_eq_discCircle hr]
    rfl
  have hk : IsStraightKnot fun t => ((u : ℝ), t, (18 / 100 : ℝ)) := by
    refine ⟨contDiff_const.prodMk (contDiff_id.prodMk contDiff_const),
      fun t => ⟨by norm_num, by norm_num⟩, fun t => ⟨0, 1, by simp⟩,
      fun s t ⟨k, l, e⟩ => ⟨-l, ?_⟩, fun t => .inr ?_⟩
    · simp [Prod.ext_iff] at e
      push_cast
      linarith [e.2]
    · have : HasDerivAt (fun t : ℝ => ((u : ℝ), t, (18 / 100 : ℝ))) (0, 1, 0) t :=
        (hasDerivAt_const t (u : ℝ)).prodMk
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t _))
      rw [this.deriv]
      exact one_ne_zero
  -- the circles of the discs inside stay off the link and the knot
  have hdisc : ∀ {m ρ e : ℝ}, 0 ≤ ρ → m ≤ S⁻¹ → S⁻¹ - m + ρ ≤ r / S → e ^ 2 < 1 → ∀ t,
      discCircle m ρ e t ∉ (modelKnot n).1.image ∧
        ∀ p ∈ L.image, toSphereThree (discCircle m ρ e t) ≠ p.1 := fun hρ hm hle he t =>
    have h := discCircle_off (C := Subtype.val '' L.image) hr hr2
      (by rintro _ ⟨p, hp, rfl⟩; exact hL p hp) hρ hm hle he t
    ⟨h.1, fun p hp e' => h.2 ⟨p, hp, e'.symm⟩⟩
  -- the field turns out of the plane
  have hfield : ∀ t, straightField n ((u : ℝ), t, 18 / 100) 1 = 0 := fun t => by
    have hl : HasDerivAt (fun θ : ℝ => ((u : ℝ), t, θ)) (0, 0, 1) (18 / 100) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt
      (18 / 100 : ℝ) (((contDiff_straightPoint (n := n)).differentiable (by simp) _).hasFDerivAt
        |>.comp_hasDerivAt (f := fun θ : ℝ => ((u : ℝ), t, θ)) (18 / 100) hl)
    refine h1.unique ((hasDerivAt_const (18 / 100 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds (show (18 / 100 : ℝ) < 22 / 100 by norm_num)] with θ hθ
    have hn : sin (2 * π * u) = 0 := by
      rw [show 2 * π * (u : ℝ) = ((2 * u : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]
    show straightPoint n ((u : ℝ), t, θ) 1 = 0
    rw [straightPoint, levelShear_top hθ.le]
    simp [torusPoint, torusVector, stereographicExtension, hn]
  set σ : ℝ → ℝ := smoothTransition
  have hσ : ContDiff ℝ ∞ σ := smoothTransition.contDiff
  have hσ0 : ∀ s, 0 ≤ σ s := smoothTransition.nonneg
  have hσ1 : ∀ s, σ s ≤ 1 := smoothTransition.le_one
  set a : ℝ := 1 / 100
  have hstart : ∀ t, discCircle S⁻¹ (r / S) r t ∉ (modelKnot n).1.image ∧
      ∀ p ∈ L.image, toSphereThree (discCircle S⁻¹ (r / S) r t) ≠ p.1 :=
    hdisc (div_pos hr.1 hS).le le_rfl (by simp) (by nlinarith)
  have hcs : Skein.IsSpaceKnot (discCircle S⁻¹ (r / S) r) fun _ => !₂[0, a, 0] :=
    isSpaceKnot_discCircle (div_pos hr.1 hS) (by nlinarith) (by norm_num)
  obtain ⟨μ, hμ⟩ := (modelKnot n).exists_isSpaceBand hcs fun t => (hstart t).1
  have hdμ : Disjoint L.image μ.image := hμ.disjoint fun t => (hstart t).2
  have turn : (L.union ν hd).IsIsotopic (L.union μ hdμ) := by
    have hs₀ := hk.isSpaceKnot (n := n)
    refine (modelKnot n).isIsotopic_union_of_family
      (fun x => straightPoint n ((u : ℝ), x.2, 18 / 100))
      (fun x => (1 - σ x.1) • straightField n ((u : ℝ), x.2, 18 / 100) + σ x.1 • !₂[0, a, 0])
      (hs₀.smooth.comp contDiff_snd)
      (((contDiff_const.sub (hσ.comp contDiff_fst)).smul (hs₀.smooth_framing.comp contDiff_snd)).add
        ((hσ.comp contDiff_fst).smul contDiff_const))
      (fun s _ => ⟨hs₀.smooth, ((contDiff_const (c := 1 - σ s)).smul hs₀.smooth_framing).add
        (contDiff_const (c := σ s • (!₂[0, a, 0] : E))),
        fun t => ⟨(hs₀.periodic t).1, by simp only [(hs₀.periodic t).2]⟩, hs₀.injective,
        fun t => ?_⟩)
      (fun s _ t => hcurve t ▸ (hstart t).1) (fun s _ t => hcurve t ▸ (hstart t).2)
      (by simpa [σ, IsStraightBand] using hν)
      (by simpa [σ, hcurve] using hμ) hd hdμ
    rcases (hσ0 s).eq_or_lt with hs | hs
    · simpa [← hs] using hs₀.independent t
    · rw [LinearIndependent.pair_iff]
      intro x y hxy
      have h1 : y * (σ s * a) = 0 := by
        have hy : deriv (fun t => straightPoint n ((u : ℝ), t, 18 / 100)) t 1 = 0 := by
          have := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
            ((hs₀.smooth.differentiable (by simp)) t).hasDerivAt
          refine this.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
            (.of_forall fun τ => ?_))
          show straightPoint n ((u : ℝ), τ, 18 / 100) 1 = 0
          rw [hcurve]
          rfl
        simpa [hy, hfield] using congrArg (fun v : E => v 1) hxy
      obtain rfl : y = 0 := (mul_eq_zero.1 h1).resolve_right (mul_pos hs (by norm_num)).ne'
      rw [zero_smul, add_zero] at hxy
      exact ⟨(smul_eq_zero.1 hxy).resolve_right ((hs₀.independent t).ne_zero 0), rfl⟩
  -- the circle shrinks in its disc
  have hend : Skein.IsSpaceKnot (discCircle 1 a 0) fun _ => !₂[0, a, 0] :=
    isSpaceKnot_discCircle (by norm_num) (by norm_num) (by norm_num)
  have hS1 : S ≤ 1 := by nlinarith
  have hone : (1 : ℝ) ≤ S⁻¹ := one_le_inv_iff₀.2 ⟨hS, hS1⟩
  have hlast : S⁻¹ - 1 + a ≤ r / S := by
    rw [le_div_iff₀ hS, add_mul, sub_mul, inv_mul_cancel₀ hS.ne', one_mul]
    rw [show a = 1 / 100 from rfl]
    nlinarith [mul_nonneg hS.le (sub_nonneg.2 hS1), mul_nonneg (show (0 : ℝ) ≤ r - 1 / 5 by
      linarith [hr'.1]) (show (0 : ℝ) ≤ 3 / 5 - r by linarith [hr'.2])]
  have hmiss : ∀ t, discCircle 1 a 0 t ∉ (modelKnot n).1.image ∧
      ∀ p ∈ L.image, toSphereThree (discCircle 1 a 0 t) ≠ p.1 :=
    hdisc (by norm_num) hone hlast (by norm_num)
  obtain ⟨μ', hμ'⟩ := (modelKnot n).exists_isSpaceBand hend fun t => (hmiss t).1
  have hdμ' : Disjoint L.image μ'.image := hμ'.disjoint fun t => (hmiss t).2
  have shrink : (L.union μ hdμ).IsIsotopic (L.union μ' hdμ') := by
    set M : ℝ → ℝ := fun s => (1 - σ s) * S⁻¹ + σ s * 1
    set P : ℝ → ℝ := fun s => (1 - σ s) * (r / S) + σ s * a
    set e : ℝ → ℝ := fun s => (1 - σ s) * r
    have hP : ∀ s, 0 < P s := fun s => by
      have h1 : 0 < r / S := div_pos hr.1 hS
      rcases (hσ0 s).eq_or_lt with h | h
      · simp only [P, ← h]; linarith
      · simp only [P]; nlinarith [hσ1 s]
    have he : ∀ s, e s ^ 2 < 1 := fun s => by
      simp only [e]
      nlinarith [mul_le_of_le_one_left hr.1.le (sub_le_self (1 : ℝ) (hσ0 s)),
        mul_nonneg (sub_nonneg.2 (hσ1 s)) hr.1.le]
    have hs : ∀ s t, discCircle (M s) (P s) (e s) t ∉ (modelKnot n).1.image ∧
        ∀ p ∈ L.image, toSphereThree (discCircle (M s) (P s) (e s) t) ≠ p.1 := fun s => by
      refine hdisc (hP s).le ?_ ?_ (he s)
      · simp only [M]; nlinarith [hσ0 s]
      · simp only [M, P]; nlinarith [hσ0 s]
    refine (modelKnot n).isIsotopic_union_of_family
      (fun x => discCircle (M x.1) (P x.1) (e x.1) x.2) (fun _ => !₂[0, a, 0]) ?_ contDiff_const
      (fun s _ => isSpaceKnot_discCircle (m := M s) (a := a) (hP s) (he s) (by norm_num))
      (fun s _ t => (hs s t).1) (fun s _ t => (hs s t).2)
      (by simpa [σ, M, P, e] using hμ) (by simpa [σ, M, P, e] using hμ') hdμ hdμ'
    have hd' := fun x : ℝ × ℝ => (one_sub_mul_sin_pos (he x.1) x.2).ne'
    have hsq := fun x : ℝ × ℝ => (sub_pos.2 (he x.1)).ne'
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [discCircle, M, P, e] <;>
      fun_prop (disch := first | (intro x; exact hd' x) | (intro x; exact hsq x))
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (turn.trans _ _ _ shrink)]
  -- a small round circle is trivial
  have hbox : ∀ q : E, (∀ i, |q i| ≤ 3) → 0 < ((!₂[1, 0, 0] : E) + smallBox q) 0 ∧
      (toSphereThree ((!₂[1, 0, 0] : E) + smallBox q)).1 2 ^ 2 +
        (toSphereThree ((!₂[1, 0, 0] : E) + smallBox q)).1 3 ^ 2 ≤ 1 / 50 := fun q hq => by
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    apply side_sq_le_of_near <;> simp [smallBox_apply, abs_div] <;> linarith
  refine Knot.mk_union_roundCircle (c := (!₂[1, 0, 0] : E)) (f := smallBox) ?_ ?_
    (fun p hp q hq e => ?_) hdμ' A fun q hq =>
      notMem_modelKnot_of_pos (hbox q hq).1 (lt_of_le_of_lt (hbox q hq).2 (by norm_num))
  · rw [Matrix.det_fin_three]
    simp [smallBox_apply]
  · convert hμ' using 1
    · funext t
      ext i
      fin_cases i <;> simp [smallBox_apply, discCircle, a, Skein.Closure.cn, Skein.Closure.sn] <;>
        ring
    · funext t
      ext i
      fin_cases i <;> simp [smallBox_apply, Skein.vertical, a]
  · have h := (hbox q fun i => ((hq i).trans (by norm_num)).le).2
    have := hL p hp
    rw [← e] at this
    nlinarith [hr'.1, hr'.2]

/-- Outer stacks lie outside the torus of the top level. -/
lemma sq_topRadius_lt_of_mem_stack {a b : ℕ}
    {L : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : IsStraightLink n L (coreStack (stackTime 1) a b))
    {p : (modelKnot n).sphereComplement} (hp : p ∈ L.image) :
    topRadius ^ 2 < (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 := by
  obtain ⟨x, hx, hxp⟩ := hL.image_val.le (mem_image_of_mem _ hp)
  have ht : x.2.2 ∈ Ioc (18 / 100 : ℝ) (19 / 100) := by
    have hh : ∀ k : ℕ, stackTime 1 k ∈ Ioc (18 / 100 : ℝ) (19 / 100) := fun k =>
      ⟨by simp [stackTime]; positivity, (stackTime_mem (.inl rfl) k).2⟩
    rcases mem_periodShifts_coreStack.1 (show x ∈ periodShifts (coreStack (stackTime 1) a b) from
      ⟨0, 0, by simpa [Prod.mk_zero_zero] using hx⟩) with ⟨-, -, k, -, e⟩ | ⟨-, -, k, -, e⟩ <;>
      exact e ▸ hh k
  have hlt : topRadius < knotRadius x.2.2 := mul_lt_mul_of_pos_left
    (sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [pi_pos]) (by nlinarith [pi_pos, ht.2])
      (mul_lt_mul_of_pos_left ht.1 pi_pos)) (by norm_num)
  simp only [← hxp, straightPoint]
  rw [coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _)]
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow]
  rw [← mul_add, cos_sq_add_sin_sq, mul_one]
  exact pow_lt_pow_left₀ hlt (by linarith [topRadius_mem.1]) two_ne_zero

/-- The graph without turns is a trivial circle beside outer cores. -/
theorem graphStackClass_graphZero (a b : ℕ) {R : Type*} [CommRing R] (A : Rˣ) :
    graphStackClass n R A 1 0 0 a b = (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) •
      straightClass n R A (coreStack (stackTime 1) a b) := by
  obtain ⟨hXt, L, hL⟩ := isStraightSet_stack (n := n) (σ := 1) (.inl rfl) a b
  have hθ : (18 / 100 : ℝ) ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨by norm_num, by norm_num⟩
  have hg := isGraph_latticeGraph 0 0
  have hg0 : latticeGraph 0 0 = fun _ => 1 := funext fun t => by simp [latticeGraph]
  obtain ⟨ν, hν⟩ := exists_isStraightBand (n := n)
    (isStraightKnot_levelCurve hg.isLevelLoop hθ).1 (isStraightKnot_levelCurve hg.isLevelLoop hθ).2
  have hd : Disjoint L.image ν.image := Knot.IsSpaceBand.disjoint hν fun t p hp =>
    hL.ne hXt hθ (notMem_periodShifts_stack (.inl rfl) a b rfl) hp
  rw [← mk_union_eq_graphStackClass A (.inl rfl) (a' := 0) (g := latticeGraph 0 0)
      (by simpa using hg) hL hν hd, straightClass_eq hL]
  refine mk_union_discCircle 1 (fun p hp => sq_topRadius_lt_of_mem_stack hL hp) ?_ hd A
  convert hν using 2
  simp [levelCurve, graphLoop, hg0]

end Canon.PretzelTwoThree

end
