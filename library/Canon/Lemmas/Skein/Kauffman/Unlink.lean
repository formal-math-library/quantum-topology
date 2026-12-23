/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Basic
import Canon.Lemmas.Skein.Kauffman.Twist
import Canon.Lemmas.Skein.Kauffman.Code
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Skein.TorusChart
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Framed links of Euclidean 3-space whose cores form a trivial link

Let `f` be a function of framed links of `ℝ³` with values in a module which is constant on
isotopy classes, which a positive twist of the framing multiplies by a unit and a union with a
trivial framed knot by a scalar.  Then the value of `f` on a framed link whose cores form a link
isotopic to the standard unlink is a multiple of its value on the empty link.  In particular such
a framed link is, in the module of the skein and framing relations modulo the relations removing a
trivial component, a multiple of the empty link.

The isotopy of the cores extends to the bands, so the framed link is isotopic to a framing of the
standard unlink, and every framing of the standard unlink is, up to isotopy, the framed unlink
`framedUnlink` with `k i` full twists on the `i`-th circle.  This twisted unlink is swept out by
the bands `twistBand`, given in polar coordinates about the centres of the circles by a field of
directions in the plane of the inward normal and the vertical, for any smooth angles advancing by
`k i` full turns.  Choosing the angles constant near one point of the `i`-th circle, or following
there the angle of the twisted strip, gives two framed links related by a positive twist of the
framing in the chart `unlinkChart` about the circle.  So the twists of the framing change the
numbers of twists one at a time, down to the framed unlink without twists.  This one is swept out
by concentric flat annuli `annulusBand`, each one a trivial component in a scaled copy of the
standard ball which misses the earlier ones, and they are removed one by one.

The constructions of this file live in the namespace `Skein.KauffmanSphere.Unlink`.

## Main definitions

* `Skein.KauffmanSphere.Unlink.polarBand`: a band given in polar coordinates about a vertical
  axis.
* `Skein.KauffmanSphere.Unlink.twistBand`: the band about a circle of the standard unlink with a
  given field of directions.
* `Skein.KauffmanSphere.Unlink.framedUnlink`: the standard unlink framed by flat bands.
* `Skein.KauffmanSphere.Unlink.unlinkChart`: the chart about a circle of the standard unlink in
  which the twisted bands are strips over the first coordinate axis.
* `Skein.KauffmanSphere.Unlink.annulusLink`: the framed link of the flat annuli about the first
  circles of the standard unlink.

## Main results

* `Skein.KauffmanSphere.Unlink.isBandFamily_polarBand`: a criterion for bands in polar
  coordinates about the circles of the standard unlink to form a family of bands.
* `Skein.KauffmanSphere.Unlink.skeinClass_twist_framedUnlink`: the twisted bands sweep out the
  framed unlink with the twists counted by the angles.
* `Skein.KauffmanSphere.Unlink.exists_isFramingTwist_twist`: one more twist on a circle of the
  framed unlink is a positive twist of the framing.
* `Skein.KauffmanSphere.Unlink.isTrivialUnion_annulusLink`: each flat annulus is a trivial
  component beside the earlier ones.
* `Skein.KauffmanSphere.mem_iff_of_isotopic_unlink`: the value on a framed link whose cores
  form a trivial link of a function which a twist of the framing multiplies by a unit lies in a
  submodule exactly when its value on the flat annuli does.
* `Skein.KauffmanSphere.mem_span_of_isotopic_unlink`: the value of such a function on a framed
  link whose cores form a trivial link lies in the span of its value on the empty link.
* `Skein.KauffmanSphere.mkQ_mem_span_of_isotopic_unlink`: the class of a framed link whose cores
  form a trivial link lies in the span of the class of the empty link.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace KauffmanSphere

namespace Unlink

/-! ### Polar coordinates about the circles of the standard unlink -/

/-- The centre `(3 i, 0, 0)` of the `i`-th circle of the standard unlink. -/
def unlinkCentre (i : ℕ) : E3 := !₂[3 * (i : ℝ), 0, 0]

/-- The point at distance `r` from the vertical axis through `c`, at the angle `θ` and at the
height `z` above `c`. -/
def polar (c : E3) (r θ z : ℝ) : E3 := c + !₂[r * Real.cos θ, r * Real.sin θ, z]

/-- The first coordinate of a point in polar coordinates. -/
@[simp] theorem polar_apply_zero (c : E3) (r θ z : ℝ) :
    polar c r θ z 0 = c 0 + r * Real.cos θ := rfl

/-- The second coordinate of a point in polar coordinates. -/
@[simp] theorem polar_apply_one (c : E3) (r θ z : ℝ) :
    polar c r θ z 1 = c 1 + r * Real.sin θ := rfl

/-- The third coordinate of a point in polar coordinates. -/
@[simp] theorem polar_apply_two (c : E3) (r θ z : ℝ) : polar c r θ z 2 = c 2 + z := rfl

/-- Two points given in polar coordinates about the same centre, at positive distances, are equal
only if they have the same distance and height and their angles differ by a multiple of `2π`. -/
theorem polar_eq_polar {c : E3} {r r' θ θ' z z' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : polar c r θ z = polar c r' θ' z') :
    r = r' ∧ z = z' ∧ ∃ k : ℤ, θ' = θ + 2 * Real.pi * k := by
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [polar_apply_zero, polar_apply_one, polar_apply_two, add_right_inj] at h0 h1 h2
  have hrr : r = r' := by
    have e := Real.cos_sq_add_sin_sq θ
    have e' := Real.cos_sq_add_sin_sq θ'
    have hsq : r ^ 2 = r' ^ 2 := by
      calc r ^ 2 = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by linear_combination (-r ^ 2) * e
        _ = (r' * Real.cos θ') ^ 2 + (r' * Real.sin θ') ^ 2 := by rw [h0, h1]
        _ = r' ^ 2 := by linear_combination r' ^ 2 * e'
    nlinarith
  subst hrr
  exact ⟨rfl, h2, TorusChart.exists_int_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr.ne' h0)
    (mul_left_cancel₀ hr.ne' h1)⟩

/-- Points at distance less than `3/2` from the axes of two circles of the standard unlink are
equal only if the circles are the same. -/
theorem eq_of_polar_unlinkCentre_eq {i j : ℕ} {r r' θ θ' z z' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hlt : r < 3 / 2) (hlt' : r' < 3 / 2)
    (h : polar (unlinkCentre i) r θ z = polar (unlinkCentre j) r' θ' z') : i = j := by
  have h0 := congrArg (fun v : E3 => v 0) h
  simp only [polar_apply_zero, unlinkCentre] at h0
  simp only [Matrix.cons_val_zero] at h0
  have c1 := Real.neg_one_le_cos θ
  have c2 := Real.cos_le_one θ
  have c3 := Real.neg_one_le_cos θ'
  have c4 := Real.cos_le_one θ'
  have hlt1 : (i : ℝ) < j + 1 := by nlinarith
  have hlt2 : (j : ℝ) < i + 1 := by nlinarith
  have h1 : i < j + 1 := by exact_mod_cast hlt1
  have h2 : j < i + 1 := by exact_mod_cast hlt2
  omega

/-! ### Bands in polar coordinates -/

/-- The band about the vertical axis through `c` whose point of parameter `(s, t)` has the angle
`2π s`, the distance `R (s, t)` from the axis and the height `Z (s, t)`. -/
def polarBand (c : E3) (R Z : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : E3 :=
  polar c (R p) (2 * Real.pi * p.1) (Z p)

/-- A band in polar coordinates is smooth when its distance and its height are. -/
theorem contDiff_polarBand (c : E3) {R Z : ℝ × ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hZ : ContDiff ℝ ∞ Z) : ContDiff ℝ ∞ (polarBand c R Z) := by
  refine contDiff_const.add (contDiff_euclidean.2 fun k => ?_)
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * p.1 := contDiff_const.mul contDiff_fst
  fin_cases k
  · exact hR.mul (Real.contDiff_cos.comp ha)
  · exact hR.mul (Real.contDiff_sin.comp ha)
  · exact hZ

/-- The derivative across a band in polar coordinates. -/
theorem fderiv_polarBand_snd (c : E3) {R Z : ℝ × ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hZ : ContDiff ℝ ∞ Z) {s t dR dZ : ℝ} (hdR : HasDerivAt (fun τ => R (s, τ)) dR t)
    (hdZ : HasDerivAt (fun τ => Z (s, τ)) dZ t) :
    fderiv ℝ (polarBand c R Z) (s, t) (0, 1) =
      !₂[dR * Real.cos (2 * Real.pi * s), dR * Real.sin (2 * Real.pi * s), dZ] := by
  have hd : DifferentiableAt ℝ (polarBand c R Z) (s, t) :=
    (contDiff_polarBand c hR hZ).differentiable (by simp) _
  have hline : ∀ τ : ℝ, ((s, t) : ℝ × ℝ) + τ • ((0 : ℝ), (1 : ℝ)) = (s, t + τ) := fun τ => by
    ext <;> simp
  have hR' : HasDerivAt (fun τ : ℝ => R (s, t + τ)) dR 0 :=
    HasDerivAt.comp_const_add t 0 (by simpa using hdR)
  have hZ' : HasDerivAt (fun τ : ℝ => Z (s, t + τ)) dZ 0 :=
    HasDerivAt.comp_const_add t 0 (by simpa using hdZ)
  ext k
  fin_cases k
  · have h1 := TorusChart.hasDerivAt_line_apply hd ((0 : ℝ), (1 : ℝ)) 0
    simp only [hline, polarBand, polar_apply_zero] at h1
    have h2 := (hR'.mul_const (Real.cos (2 * Real.pi * s))).const_add (c 0)
    simpa using h1.unique h2
  · have h1 := TorusChart.hasDerivAt_line_apply hd ((0 : ℝ), (1 : ℝ)) 1
    simp only [hline, polarBand, polar_apply_one] at h1
    have h2 := (hR'.mul_const (Real.sin (2 * Real.pi * s))).const_add (c 1)
    simpa using h1.unique h2
  · have h1 := TorusChart.hasDerivAt_line_apply hd ((0 : ℝ), (1 : ℝ)) 2
    simp only [hline, polarBand, polar_apply_two] at h1
    have h2 := hZ'.const_add (c 2)
    simpa using h1.unique h2

/-- The angle of a point in polar coordinates counts modulo `2π`. -/
theorem polar_add_int_mul_two_pi (c : E3) (r θ z : ℝ) (k : ℤ) :
    polar c r (θ + k * (2 * Real.pi)) z = polar c r θ z := by
  rw [polar, polar, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The derivative of a function of two variables along the second variable. -/
private theorem fderiv_snd_eq {f : ℝ × ℝ → ℝ} {s t d : ℝ} (hf : DifferentiableAt ℝ f (s, t))
    (hd : HasDerivAt (fun τ => f (s, τ)) d t) : fderiv ℝ f (s, t) (0, 1) = d := by
  have h1 : HasDerivAt (fun τ : ℝ => ((s, τ) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact (hf.hasFDerivAt.comp_hasDerivAt t h1).unique hd

/-- The derivative of a function of two variables along a line. -/
private theorem hasDerivAt_line {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (v : ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ => f (p + τ • v)) (fderiv ℝ f p v) 0 := by
  have hline : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h' : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact h'.comp_hasDerivAt 0 hline

/-- A function of period `1` in its first variable is invariant under integer translations of
that variable. -/
private theorem apply_fst_add_int {f : ℝ × ℝ → ℝ} (hf : ∀ s t, f (s + 1, t) = f (s, t)) (k : ℤ)
    (s t : ℝ) :
    f (s + k, t) = f (s, t) := by
  have h : Function.Periodic (fun σ => f (σ, t)) 1 := fun σ => hf σ t
  simpa using h.int_mul k s

/-- **Bands in polar coordinates about the circles of the standard unlink.**  The bands whose
points have the angle `2π s`, the distance `R i (s, t)` from the vertical axis through the centre
of the `i`-th circle and the height `Z i (s, t)` form a family of pairwise disjoint embedded
annuli as soon as `R i` and `Z i` are smooth, of period `1` in `s`, the distance lies strictly
between `0` and `3/2`, and for each `s` the curve `t ↦ (R i (s, t), Z i (s, t))` is injective
with nonzero velocity on `[-1, 1]`. -/
theorem isBandFamily_polarBand {n : ℕ} {R Z : Fin n → ℝ × ℝ → ℝ}
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hZ : ∀ i, ContDiff ℝ ∞ (Z i))
    (hRp : ∀ i s t, R i (s + 1, t) = R i (s, t)) (hZp : ∀ i s t, Z i (s + 1, t) = Z i (s, t))
    (hpos : ∀ i s t, |t| ≤ 1 → 0 < R i (s, t)) (hlt : ∀ i s t, |t| ≤ 1 → R i (s, t) < 3 / 2)
    (hinj : ∀ i s t t', |t| ≤ 1 → |t'| ≤ 1 → R i (s, t) = R i (s, t') →
      Z i (s, t) = Z i (s, t') → t = t')
    (himm : ∀ i s t, |t| ≤ 1 → ∃ dR dZ : ℝ, HasDerivAt (fun τ => R i (s, τ)) dR t ∧
      HasDerivAt (fun τ => Z i (s, τ)) dZ t ∧ (dR ≠ 0 ∨ dZ ≠ 0)) :
    IsBandFamily 𝓘(ℝ, E3) fun i : Fin n => polarBand (unlinkCentre i) (R i) (Z i) := by
  refine isBandFamily_iff_fderiv.2 ⟨fun i => contDiff_polarBand _ (hR i) (hZ i),
    fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_⟩
  · simp only [polarBand, hRp, hZp]
    have e : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + (1 : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, polar_add_int_mul_two_pi]
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hd : DifferentiableAt ℝ (polarBand (unlinkCentre i) (R i) (Z i)) (s, t) :=
      (contDiff_polarBand _ (hR i) (hZ i)).differentiable (by simp) _
    have hdR : DifferentiableAt ℝ (R i) (s, t) := (hR i).differentiable (by simp) _
    have hdZ : DifferentiableAt ℝ (Z i) (s, t) := (hZ i).differentiable (by simp) _
    have hRl := hasDerivAt_line hdR v
    have hZl := hasDerivAt_line hdZ v
    have hang : HasDerivAt (fun τ : ℝ => 2 * Real.pi * (((s, t) : ℝ × ℝ) + τ • v).1)
        (2 * Real.pi * v.1) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => s + τ * v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add s
      simpa using h1.const_mul (2 * Real.pi)
    have h0 := TorusChart.hasDerivAt_line_apply hd v 0
    have h1 := TorusChart.hasDerivAt_line_apply hd v 1
    have h2 := TorusChart.hasDerivAt_line_apply hd v 2
    simp only [hv, polarBand, polar_apply_zero, polar_apply_one, polar_apply_two,
      PiLp.zero_apply] at h0 h1 h2
    have e0 := h0.unique ((hRl.mul hang.cos).const_add _)
    have e1 := h1.unique ((hRl.mul hang.sin).const_add _)
    have e2 := h2.unique (hZl.const_add _)
    simp only [zero_smul, add_zero] at e0 e1
    have hRpos := hpos i s t ht
    have hv1 : v.1 = 0 := by
      have h3 : R i (s, t) * (2 * Real.pi * v.1) = 0 := by
        linear_combination (-Real.cos (2 * Real.pi * s)) * e1 +
          Real.sin (2 * Real.pi * s) * e0 -
          (R i (s, t) * (2 * Real.pi * v.1)) * (Real.cos_sq_add_sin_sq (2 * Real.pi * s))
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hRpos.ne'
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact absurd h5 Real.two_pi_pos.ne'
        · exact h5
    have hdR0 : fderiv ℝ (R i) (s, t) v = 0 := by
      linear_combination (-Real.cos (2 * Real.pi * s)) * e0 -
        Real.sin (2 * Real.pi * s) * e1 -
        (fderiv ℝ (R i) (s, t) v) * (Real.cos_sq_add_sin_sq (2 * Real.pi * s))
    obtain ⟨dR, dZ, hdR', hdZ', hne⟩ := himm i s t ht
    have hvv : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [hv1]
    have hv2 : v.2 = 0 := by
      rw [hvv, map_smul, fderiv_snd_eq hdR hdR', smul_eq_mul] at hdR0
      have e2' : fderiv ℝ (Z i) (s, t) v = 0 := e2.symm
      rw [hvv, map_smul, fderiv_snd_eq hdZ hdZ', smul_eq_mul] at e2'
      rcases hne with h | h
      · exact (mul_eq_zero.1 hdR0).resolve_right h
      · exact (mul_eq_zero.1 e2').resolve_right h
    ext <;> simp [hv1, hv2]
  · have hij : (i : ℕ) = j := eq_of_polar_unlinkCentre_eq (hpos i s t ht) (hpos j s' t' ht')
      (hlt i s t ht) (hlt j s' t' ht') h
    obtain rfl : i = j := Fin.ext hij
    obtain ⟨hr, hz, k, hk⟩ := polar_eq_polar (hpos i s t ht) (hpos i s' t' ht') h
    have hs : s' = s + k := by
      have h3 : 2 * Real.pi * s' = 2 * Real.pi * (s + k) := by
        simp only at hk
        rw [hk]
        ring
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h3
    refine ⟨rfl, ?_, k, hs⟩
    rw [hs, apply_fst_add_int (hRp i)] at hr
    rw [hs, apply_fst_add_int (hZp i)] at hz
    exact hinj i s t t' ht ht' hr hz

/-! ### The twisted bands about the circles of the standard unlink -/

/-- The exponential is less than `3/2` up to `1/3`. -/
private theorem exp_lt_three_halves {u : ℝ} (hu : u ≤ 1 / 3) : Real.exp u < 3 / 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 3) (by norm_num) (by norm_num)
  have h' := Real.exp_le_exp.2 hu
  norm_num at h
  linarith

/-- The band about the `i`-th circle of the standard unlink whose cross-section at the angle
`2π s` is the short arc through the circle in the direction `(C s, S s)` of the plane of the
inward horizontal normal and the vertical: the point of parameter `(s, t)` has the distance
`exp (-t C s / 36)` from the axis and the height `t S s / 36`. -/
def twistBand (i : ℕ) (C S : ℝ → ℝ) : ℝ × ℝ → E3 :=
  polarBand (unlinkCentre i) (fun p => Real.exp (-(p.2 * C p.1) / 36))
    fun p => p.2 * S p.1 / 36

/-- The points of a twisted band. -/
theorem twistBand_apply (i : ℕ) (C S : ℝ → ℝ) (s t : ℝ) :
    twistBand i C S (s, t) =
      polar (unlinkCentre i) (Real.exp (-(t * C s) / 36)) (2 * Real.pi * s) (t * S s / 36) :=
  rfl

/-- A product of a number of `[-1, 1]` and a coordinate of a unit vector lies in `[-1, 1]`. -/
private theorem abs_mul_le_one {t c d : ℝ} (ht : |t| ≤ 1) (h : c ^ 2 + d ^ 2 = 1) :
    |t * c| ≤ 1 := by
  have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg d])
  rw [abs_mul]
  exact mul_le_one₀ ht (abs_nonneg c) hc

/-- The twisted bands about the circles of the standard unlink form a family of pairwise disjoint
embedded annuli, for smooth unit direction fields of period `1`. -/
theorem isBandFamily_twistBand {n : ℕ} {C S : Fin n → ℝ → ℝ} (hC : ∀ i, ContDiff ℝ ∞ (C i))
    (hS : ∀ i, ContDiff ℝ ∞ (S i)) (hCp : ∀ i s, C i (s + 1) = C i s)
    (hSp : ∀ i s, S i (s + 1) = S i s) (hsq : ∀ i s, C i s ^ 2 + S i s ^ 2 = 1) :
    IsBandFamily 𝓘(ℝ, E3) fun i : Fin n => twistBand i (C i) (S i) := by
  refine isBandFamily_polarBand
    (fun i => Real.contDiff_exp.comp
      (((contDiff_snd.mul ((hC i).comp contDiff_fst)).neg).div_const 36))
    (fun i => (contDiff_snd.mul ((hS i).comp contDiff_fst)).div_const 36)
    (fun i s t => by simp only [hCp]) (fun i s t => by simp only [hSp])
    (fun i s t _ => Real.exp_pos _) (fun i s t ht => exp_lt_three_halves ?_)
    (fun i s t t' ht ht' h1 h2 => ?_) (fun i s t ht => ?_)
  · have h := abs_le.1 (abs_mul_le_one ht (hsq i s))
    simp only
    linarith [h.1]
  · have e1 : (t - t') * C i s = 0 := by
      have := Real.exp_injective h1
      simp only at this
      linarith
    have e2 : (t - t') * S i s = 0 := by
      simp only at h2
      linarith
    have e3 : (t - t') ^ 2 = 0 := by
      linear_combination (t - t') * C i s * e1 + (t - t') * S i s * e2 -
        (t - t') ^ 2 * hsq i s
    have := pow_eq_zero_iff (two_ne_zero) |>.1 e3
    linarith
  · refine ⟨Real.exp (-(t * C i s) / 36) * (-(C i s) / 36), S i s / 36, ?_, ?_, ?_⟩
    · have h := ((((hasDerivAt_id t).mul_const (C i s)).neg).div_const 36).exp
      simpa using h
    · have h := ((hasDerivAt_id t).mul_const (S i s)).div_const 36
      simpa using h
    · by_cases hc : C i s = 0
      · right
        have := hsq i s
        rw [hc] at this
        intro h0
        have hS0 : S i s = 0 := by linarith
        rw [hS0] at this
        norm_num at this
      · left
        exact mul_ne_zero (Real.exp_pos _).ne' (div_ne_zero (neg_ne_zero.2 hc) (by norm_num))

/-- The derivative across the core of a twisted band. -/
theorem fderiv_twistBand_snd (i : ℕ) {C S : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S)
    (s : ℝ) :
    fderiv ℝ (twistBand i C S) (s, 0) (0, 1) =
      !₂[-(C s) / 36 * Real.cos (2 * Real.pi * s), -(C s) / 36 * Real.sin (2 * Real.pi * s),
        S s / 36] := by
  refine fderiv_polarBand_snd _
    (Real.contDiff_exp.comp (((contDiff_snd.mul (hC.comp contDiff_fst)).neg).div_const 36))
    ((contDiff_snd.mul (hS.comp contDiff_fst)).div_const 36) ?_ ?_
  · have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (C s)).neg).div_const 36).exp
    simpa using h
  · have h := ((hasDerivAt_id (0 : ℝ)).mul_const (S s)).div_const 36
    simpa using h

/-! ### The framed unlink and its twists -/

/-- The flat bands about the circles of the standard unlink: thin annuli in the plane of the
circles. -/
def flatBands (n : ℕ) : Fin n → ℝ × ℝ → E3 := fun i => twistBand i (fun _ => 1) fun _ => 0

/-- The flat bands form a family of pairwise disjoint embedded annuli. -/
theorem isBandFamily_flatBands (n : ℕ) : IsBandFamily 𝓘(ℝ, E3) (flatBands n) :=
  isBandFamily_twistBand (fun _ => contDiff_const) (fun _ => contDiff_const) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => by norm_num)

/-- The standard unlink framed by the flat bands: its field is the inward horizontal normal, of
length `1/36`. -/
def framedUnlink (n : ℕ) : Knot.FramedLink E3 n :=
  Knot.FramedLink.ofBands (flatBands n) (isBandFamily_flatBands n)

/-- The core of a twisted band is the circle of the standard unlink. -/
theorem twistBand_core (i : ℕ) (C S : ℝ → ℝ) (θ : ℝ) :
    twistBand i C S (θ / (2 * Real.pi), 0) = Knot.unlinkCurve i θ := by
  have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
    field_simp
  rw [twistBand_apply, e]
  ext k
  fin_cases k <;> simp [Knot.unlinkCurve, unlinkCentre]

/-- The curves of the framed unlink are the circles of the standard unlink. -/
theorem framedUnlink_toFun (n : ℕ) (i : Fin n) (θ : ℝ) :
    (framedUnlink n).toFun i θ = Knot.unlinkCurve i θ :=
  (Knot.FramedLink.ofBands_toFun _ _ i θ).trans (twistBand_core i _ _ θ)

/-- The field of the framed unlink. -/
theorem framedUnlink_framing (n : ℕ) (i : Fin n) (θ : ℝ) :
    (framedUnlink n).framing i θ = !₂[-Real.cos θ / 36, -Real.sin θ / 36, 0] := by
  have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
    field_simp
  change fderiv ℝ (twistBand i (fun _ => 1) fun _ => 0) (θ / (2 * Real.pi), 0) (0, 1) = _
  rw [fderiv_twistBand_snd i contDiff_const contDiff_const, e]
  ext k
  fin_cases k <;> simp <;> ring

/-- The velocity of the framed unlink. -/
theorem deriv_framedUnlink_toFun (n : ℕ) (i : Fin n) (θ : ℝ) :
    deriv ((framedUnlink n).toFun i) θ = !₂[-Real.sin θ, Real.cos θ, 0] := by
  have h : (framedUnlink n).toFun i = Knot.xyCircle (3 * ((i : ℕ) : ℝ)) :=
    funext fun θ => framedUnlink_toFun n i θ
  rw [h, (Knot.hasDerivAt_xyCircle _ θ).deriv]

/-- **The twisted bands are the bands of the twisted unlink.**  The framed link of the cores of
the bands twisted by the angles `Θ i`, which advance by `k i` full turns along the `i`-th circle,
is isotopic to the framed unlink with `k i` more twists on the `i`-th circle. -/
theorem isotopic_ofBands_twistBand {n : ℕ} {Θ : Fin n → ℝ → ℝ} (hΘ : ∀ i, ContDiff ℝ ∞ (Θ i))
    (k : Fin n → ℤ) (hk : ∀ i s, Θ i (s + 1) = Θ i s + k i * (2 * Real.pi))
    (hb : IsBandFamily 𝓘(ℝ, E3) fun i : Fin n =>
      twistBand i (fun s => Real.cos (Θ i s)) fun s => Real.sin (Θ i s)) :
    (Knot.FramedLink.ofBands _ hb).IsotopicB ((framedUnlink n).twist k) := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  refine (framedUnlink n).isotopic_twist_of_framing_eq _ (fun i θ => ?_)
    (φ := fun i θ => Θ i (θ / (2 * Real.pi)))
    (fun i => (hΘ i).comp (contDiff_id.div_const _)) k (fun i θ => ?_) (fun i θ => ?_)
  · rw [framedUnlink_toFun]
    exact (Knot.FramedLink.ofBands_toFun _ _ i θ).trans (twistBand_core i _ _ θ)
  · have e : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      field_simp
    simp only [e, hk]
  · have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    have hc : ContDiff ℝ ∞ fun s => Real.cos (Θ i s) := Real.contDiff_cos.comp (hΘ i)
    have hs : ContDiff ℝ ∞ fun s => Real.sin (Θ i s) := Real.contDiff_sin.comp (hΘ i)
    rw [Knot.FramedLink.ofBands_framing, fderiv_twistBand_snd i hc hs, framedUnlink_framing,
      deriv_framedUnlink_toFun, e]
    ext j
    fin_cases j
    · simp [Knot.cross]
      ring
    · simp [Knot.cross]
      ring
    · simp [Knot.cross]
      linear_combination
        (-(Real.sin (Θ i (θ / (2 * Real.pi))) / 36)) * Real.sin_sq_add_cos_sq θ

/-- The bands twisted by smooth angles which advance by full turns form a family of pairwise
disjoint embedded annuli. -/
theorem isBandFamily_twistBand_angle {n : ℕ} {Θ : Fin n → ℝ → ℝ} (hΘ : ∀ i, ContDiff ℝ ∞ (Θ i))
    (k : Fin n → ℤ) (hk : ∀ i s, Θ i (s + 1) = Θ i s + k i * (2 * Real.pi)) :
    IsBandFamily 𝓘(ℝ, E3) fun i : Fin n =>
      twistBand i (fun s => Real.cos (Θ i s)) fun s => Real.sin (Θ i s) :=
  isBandFamily_twistBand (fun i => Real.contDiff_cos.comp (hΘ i))
    (fun i => Real.contDiff_sin.comp (hΘ i))
    (fun i s => by simp only [hk, Real.cos_add_int_mul_two_pi])
    (fun i s => by simp only [hk, Real.sin_add_int_mul_two_pi])
    (fun i s => Real.cos_sq_add_sin_sq _)

/-- The class of the framed unlink with `k i` more twists on the `i`-th circle is the class of
the framed link swept out by the bands twisted by any smooth angles which advance by `k i` full
turns along the `i`-th circle. -/
theorem skeinClass_twist_framedUnlink {n : ℕ} {Θ : Fin n → ℝ → ℝ}
    (hΘ : ∀ i, ContDiff ℝ ∞ (Θ i)) (k : Fin n → ℤ)
    (hk : ∀ i s, Θ i (s + 1) = Θ i s + k i * (2 * Real.pi)) {L : FramedLink 𝓘(ℝ, E3) E3}
    (hL : (L : Set E3) = bandSet fun i : Fin n =>
      twistBand i (fun s => Real.cos (Θ i s)) fun s => Real.sin (Θ i s)) :
    ((framedUnlink n).twist k).skeinClass =
      Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) L := by
  have hb := isBandFamily_twistBand_angle hΘ k hk
  rw [← (isotopic_ofBands_twistBand hΘ k hk hb).skeinClass_eq]
  exact Knot.FramedLink.skeinClass_ofBands _ hb hL

/-! ### The chart about a circle of the standard unlink -/

/-- The chart about the `i`-th circle of the standard unlink: the point `(x, y, z)` goes to the
point at the angle `x / 2`, at the distance `exp (-y / 9)` from the vertical axis through the
centre of the circle and at the height `z / 9`.  The first coordinate axis runs along the circle,
the second one points to its centre and the third one upwards. -/
def unlinkChart (i : ℕ) (q : E3) : E3 :=
  polar (unlinkCentre i) (Real.exp (-(q 1) / 9)) (q 0 / 2) (q 2 / 9)

/-- The chart is smooth. -/
theorem contDiff_unlinkChart (i : ℕ) : ContDiff ℝ ∞ (unlinkChart i) := by
  have h0 : ContDiff ℝ ∞ fun p : E3 => p 0 := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ fun p : E3 => p 1 := contDiff_piLp_apply 2
  have h2 : ContDiff ℝ ∞ fun p : E3 => p 2 := contDiff_piLp_apply 2
  have he : ContDiff ℝ ∞ fun p : E3 => Real.exp (-(p 1) / 9) :=
    Real.contDiff_exp.comp (h1.neg.div_const 9)
  refine contDiff_const.add (contDiff_euclidean.2 fun k => ?_)
  fin_cases k
  · exact he.mul (Real.contDiff_cos.comp (h0.div_const 2))
  · exact he.mul (Real.contDiff_sin.comp (h0.div_const 2))
  · exact h2.div_const 9

/-- The derivative of the chart at `p` in the direction `v`, coordinate by coordinate. -/
theorem fderiv_unlinkChart_apply (i : ℕ) (p v : E3) :
    fderiv ℝ (unlinkChart i) p v =
      !₂[Real.exp (-(p 1) / 9) * (-(v 1) / 9) * Real.cos (p 0 / 2) +
          Real.exp (-(p 1) / 9) * (-Real.sin (p 0 / 2) * (v 0 / 2)),
        Real.exp (-(p 1) / 9) * (-(v 1) / 9) * Real.sin (p 0 / 2) +
          Real.exp (-(p 1) / 9) * (Real.cos (p 0 / 2) * (v 0 / 2)),
        v 2 / 9] := by
  have hd : DifferentiableAt ℝ (unlinkChart i) p :=
    (contDiff_unlinkChart i).differentiable (by simp) p
  have hc : ∀ k : Fin 3, HasDerivAt (fun t : ℝ => p k + t * v k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (p k)
  have hx : HasDerivAt (fun t : ℝ => (p 0 + t * v 0) / 2) (v 0 / 2) 0 := (hc 0).div_const 2
  have hy : HasDerivAt (fun t : ℝ => Real.exp (-(p 1 + t * v 1) / 9))
      (Real.exp (-(p 1) / 9) * (-(v 1) / 9)) 0 := by
    have h := ((hc 1).neg.div_const 9).exp
    simpa using h
  ext k
  fin_cases k
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 0
    simp only [unlinkChart, polar_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 := (hy.mul hx.cos).const_add (unlinkCentre i 0)
    simp only [zero_mul, add_zero] at h2
    simpa using h1.unique h2
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 1
    simp only [unlinkChart, polar_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 := (hy.mul hx.sin).const_add (unlinkCentre i 1)
    simp only [zero_mul, add_zero] at h2
    simpa using h1.unique h2
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 2
    simp only [unlinkChart, polar_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 := ((hc 2).div_const 9).const_add (unlinkCentre i 2)
    simpa using h1.unique h2

/-- The Jacobian determinant of the chart. -/
theorem det_fderiv_unlinkChart (i : ℕ) (p : E3) :
    (fderiv ℝ (unlinkChart i) p).det = Real.exp (-(p 1) / 9) ^ 2 / 162 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, fderiv_unlinkChart_apply]
  simp
  linear_combination (Real.exp (-(p 1) / 9) ^ 2 / 162) * Real.cos_sq_add_sin_sq (p 0 / 2)

/-- The chart preserves the standard orientation of `ℝ³`. -/
theorem preserves_unlinkChart (i : ℕ) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (unlinkChart i) := fun z =>
  Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
    rw [det_fderiv_unlinkChart]
    positivity)

/-- The chart is injective on the slab `|x| ≤ 3`. -/
theorem unlinkChart_injOn (i : ℕ) {p q : E3} (hp : |p 0| ≤ 3) (hq : |q 0| ≤ 3)
    (h : unlinkChart i p = unlinkChart i q) : p = q := by
  obtain ⟨hr, hz, k, hk⟩ := polar_eq_polar (Real.exp_pos _) (Real.exp_pos _) h
  have h1 : p 1 = q 1 := by
    have := Real.exp_injective hr
    linarith
  have h2 : p 2 = q 2 := by linarith
  have hk0 : k = 0 := by
    rw [abs_le] at hp hq
    have hpi := Real.pi_gt_three
    have e : (k : ℝ) * (4 * Real.pi) = q 0 - p 0 := by linarith
    have hlt : (k : ℝ) < 1 := by nlinarith
    have hgt : (-1 : ℝ) < k := by nlinarith
    have hlt' : k < 1 := by exact_mod_cast hlt
    have hgt' : -1 < k := by exact_mod_cast hgt
    omega
  have h0 : p 0 = q 0 := by
    rw [hk0] at hk
    simp only [Int.cast_zero, mul_zero, add_zero] at hk
    linarith
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- A function of period `1` is invariant under integer translations. -/
private theorem apply_add_int {f : ℝ → ℝ} (hf : ∀ s, f (s + 1) = f s) (k : ℤ) (s : ℝ) :
    f (s + k) = f s := by
  have h : Function.Periodic f 1 := hf
  simpa using h.int_mul k s

/-- A twisted band depends on its direction field only through its value at the point. -/
theorem twistBand_congr (i : ℕ) {C S C' S' : ℝ → ℝ} {s : ℝ} (hC : C s = C' s) (hS : S s = S' s)
    (t : ℝ) : twistBand i C S (s, t) = twistBand i C' S' (s, t) := by
  rw [twistBand_apply, twistBand_apply, hC, hS]

/-- A twisted band is invariant under integer translations along the circle. -/
theorem twistBand_add_int (i : ℕ) {C S : ℝ → ℝ} (hCp : ∀ s, C (s + 1) = C s)
    (hSp : ∀ s, S (s + 1) = S s) (k : ℤ) (s t : ℝ) :
    twistBand i C S (s + k, t) = twistBand i C S (s, t) := by
  have e : 2 * Real.pi * (s + k) = 2 * Real.pi * s + k * (2 * Real.pi) := by ring
  rw [twistBand_apply, twistBand_apply, apply_add_int hCp, apply_add_int hSp, e,
    polar_add_int_mul_two_pi]

/-- In the chart the twisted band is the strip over the first coordinate axis whose
cross-section over the point `x` is the segment from `-(C, S) / 4` to `(C, S) / 4`, the
functions `C` and `S` being taken at `x / 4π`. -/
theorem unlinkChart_strip (i : ℕ) (C S : ℝ → ℝ) (x s : ℝ) :
    unlinkChart i !₂[x, s / 4 * C (x / (4 * Real.pi)), s / 4 * S (x / (4 * Real.pi))] =
      twistBand i C S (x / (4 * Real.pi), s) := by
  have e1 : 2 * Real.pi * (x / (4 * Real.pi)) = x / 2 := by
    field_simp
    ring
  have e2 : -(s / 4 * C (x / (4 * Real.pi))) / 9 = -(s * C (x / (4 * Real.pi))) / 36 := by ring
  have e3 : s / 4 * S (x / (4 * Real.pi)) / 9 = s * S (x / (4 * Real.pi)) / 36 := by ring
  rw [twistBand_apply, e1, ← e2, ← e3]
  rfl

/-- The part of a family of twisted bands seen in the chart about the `i`-th circle, where the
second coordinate is at most `3` in absolute value: the strip over the first coordinate axis
whose cross-sections are the segments from `-(C i, S i) / 4` to `(C i, S i) / 4`. -/
theorem unlinkChart_mem_bandSet_iff {n : ℕ} {C S : Fin n → ℝ → ℝ}
    (hCp : ∀ j s, C j (s + 1) = C j s) (hSp : ∀ j s, S j (s + 1) = S j s)
    (hsq : ∀ j s, C j s ^ 2 + S j s ^ 2 = 1) (i : Fin n) {q : E3} (hq : |q 1| ≤ 3) :
    unlinkChart i q ∈ bandSet (fun j : Fin n => twistBand j (C j) (S j)) ↔
      ∃ s : ℝ, |s| ≤ 1 ∧ q 1 = s / 4 * C i (q 0 / (4 * Real.pi)) ∧
        q 2 = s / 4 * S i (q 0 / (4 * Real.pi)) := by
  constructor
  · rintro ⟨j, σ, s, hs, h⟩
    replace h : twistBand j (C j) (S j) (σ, s) = unlinkChart i q := h
    rw [twistBand_apply, unlinkChart] at h
    have b1 : Real.exp (-(s * C j σ) / 36) < 3 / 2 := by
      have := abs_le.1 (abs_mul_le_one hs (hsq j σ))
      exact exp_lt_three_halves (by linarith [this.1])
    have b2 : Real.exp (-(q 1) / 9) < 3 / 2 := by
      have := abs_le.1 hq
      exact exp_lt_three_halves (by linarith [this.1])
    have hji : (j : ℕ) = i :=
      eq_of_polar_unlinkCentre_eq (Real.exp_pos _) (Real.exp_pos _) b1 b2 h
    obtain rfl : j = i := Fin.ext hji
    obtain ⟨hr, hz, k, hk⟩ := polar_eq_polar (Real.exp_pos _) (Real.exp_pos _) h
    have hσ : q 0 / (4 * Real.pi) = σ + k := by
      have hpi := Real.pi_pos
      field_simp
      linarith
    rw [hσ, apply_add_int (hCp j), apply_add_int (hSp j)]
    have hr' := Real.exp_injective hr
    exact ⟨s, hs, by linarith, by linarith⟩
  · rintro ⟨s, hs, e1, e2⟩
    refine ⟨i, q 0 / (4 * Real.pi), s, hs, ?_⟩
    change twistBand i (C i) (S i) (q 0 / (4 * Real.pi), s) = _
    rw [← unlinkChart_strip]
    congr 1
    ext k
    fin_cases k
    · simp
    · simp [e1]
    · simp [e2]

/-- The points of a twisted band over the part of the circle covered by the chart lie in the
image of the standard ball. -/
theorem twistBand_mem_image_unlinkChart (i : ℕ) {C S : ℝ → ℝ} (hCp : ∀ s, C (s + 1) = C s)
    (hSp : ∀ s, S (s + 1) = S s) (hsq : ∀ s, C s ^ 2 + S s ^ 2 = 1) {σ s : ℝ}
    (hσ : |4 * Real.pi * (σ - round σ)| ≤ 3) (hs : |s| ≤ 1) :
    twistBand i C S (σ, s) ∈ unlinkChart i '' standardBall := by
  have hpi := Real.pi_pos
  have e : σ = (σ - round σ) + (round σ : ℤ) := by ring
  have e' : 4 * Real.pi * (σ - round σ) / (4 * Real.pi) = σ - round σ := by
    field_simp
  refine ⟨!₂[4 * Real.pi * (σ - round σ), s / 4 * C (σ - round σ), s / 4 * S (σ - round σ)],
    fun k => ?_, ?_⟩
  · have hs4 : |s / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hq := hsq (σ - round σ)
    have hC : |C (σ - round σ)| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (S (σ - round σ))])
    have hS : |S (σ - round σ)| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (C (σ - round σ))])
    fin_cases k
    · exact hσ
    · change |s / 4 * C (σ - round σ)| ≤ 3
      rw [abs_mul]
      nlinarith [abs_nonneg (s / 4), abs_nonneg (C (σ - round σ))]
    · change |s / 4 * S (σ - round σ)| ≤ 3
      rw [abs_mul]
      nlinarith [abs_nonneg (s / 4), abs_nonneg (S (σ - round σ))]
  · have h := unlinkChart_strip i C S (4 * Real.pi * (σ - round σ)) s
    rw [e'] at h
    rw [h]
    conv_rhs => rw [e]
    rw [twistBand_add_int i hCp hSp]

/-! ### A twist of the framing of a twisted band -/

/-- Outside the image of the standard ball under the chart about the `i`-th circle, a family of
twisted bands lies in every family whose direction fields agree with its own on the other
circles and on the part of the `i`-th circle outside the chart. -/
theorem bandSet_twistBand_diff_subset {n : ℕ} {C S C' S' : Fin n → ℝ → ℝ}
    (hCp : ∀ j s, C j (s + 1) = C j s) (hSp : ∀ j s, S j (s + 1) = S j s)
    (hsq : ∀ j s, C j s ^ 2 + S j s ^ 2 = 1) (i : Fin n)
    (heq : ∀ σ : ℝ, 3 < |4 * Real.pi * (σ - round σ)| → C i σ = C' i σ ∧ S i σ = S' i σ)
    (h4 : ∀ j, j ≠ i → C j = C' j ∧ S j = S' j) :
    bandSet (fun j : Fin n => twistBand j (C j) (S j)) \ unlinkChart i '' standardBall ⊆
      bandSet (fun j : Fin n => twistBand j (C' j) (S' j)) \ unlinkChart i '' standardBall := by
  rintro x ⟨⟨j, σ, s, hs, rfl⟩, hxn⟩
  refine ⟨?_, hxn⟩
  by_cases hj : j = i
  · subst hj
    by_cases hσ : |4 * Real.pi * (σ - round σ)| ≤ 3
    · exact absurd (twistBand_mem_image_unlinkChart j (hCp j) (hSp j) (hsq j) hσ hs) hxn
    · obtain ⟨e1, e2⟩ := heq σ (not_le.1 hσ)
      exact ⟨j, σ, s, hs, (twistBand_congr j e1 e2 s).symm⟩
  · obtain ⟨e1, e2⟩ := h4 j hj
    exact ⟨j, σ, s, hs, (twistBand_congr j (congrFun e1 σ) (congrFun e2 σ) s).symm⟩

/-- **A positive twist of the framing of a twisted band.**  Let two families of twisted bands
about the circles of the standard unlink have the same direction fields, except that over the
part `|s| ≤ 1/4` of the `i`-th circle the first one is flat and the second one makes the full
turn of the twisted strip.  Then the framed links that they sweep out are related by a positive
twist of the framing, in the chart about the `i`-th circle. -/
theorem isFramingTwist_twistBand {n : ℕ} {C S C' S' : Fin n → ℝ → ℝ}
    (hb : IsBandFamily 𝓘(ℝ, E3) fun j : Fin n => twistBand j (C j) (S j))
    (hCp : ∀ j s, C j (s + 1) = C j s) (hSp : ∀ j s, S j (s + 1) = S j s)
    (hCp' : ∀ j s, C' j (s + 1) = C' j s) (hSp' : ∀ j s, S' j (s + 1) = S' j s)
    (hsq : ∀ j s, C j s ^ 2 + S j s ^ 2 = 1) (hsq' : ∀ j s, C' j s ^ 2 + S' j s ^ 2 = 1)
    (i : Fin n) (h1 : ∀ s, |s| ≤ 1 / 4 → C i s = 1 ∧ S i s = 0)
    (h2 : ∀ s, |s| ≤ 1 / 4 → C' i s = Real.cos (twistAngle (4 * Real.pi * s)) ∧
      S' i s = Real.sin (twistAngle (4 * Real.pi * s)))
    (h3 : ∀ s : ℝ, 1 / 4 ≤ |s - round s| → C i s = C' i s ∧ S i s = S' i s)
    (h4 : ∀ j, j ≠ i → C j = C' j ∧ S j = S' j) {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (hL : (L : Set E3) = bandSet fun j : Fin n => twistBand j (C j) (S j))
    (hL' : (L' : Set E3) = bandSet fun j : Fin n => twistBand j (C' j) (S' j)) :
    IsFramingTwist (Manifold.Orientation.euclidean 3) L L' := by
  have hpi := Real.pi_gt_three
  have hwin : ∀ x : ℝ, |x| ≤ 3 → |x / (4 * Real.pi)| ≤ 1 / 4 := fun x hx => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi), div_le_iff₀ (by positivity)]
    linarith
  have hcancel : ∀ x : ℝ, 4 * Real.pi * (x / (4 * Real.pi)) = x := fun x => by
    field_simp
  have heq : ∀ σ : ℝ, 3 < |4 * Real.pi * (σ - round σ)| →
      C i σ = C' i σ ∧ S i σ = S' i σ := by
    intro σ hσ
    by_cases h : 1 / 4 ≤ |σ - round σ|
    · exact h3 σ h
    · rw [not_le] at h
      have e : σ = (σ - round σ) + (round σ : ℤ) := by ring
      have hc := cos_sin_twistAngle_of_one_le (t := 4 * Real.pi * (σ - round σ)) (by linarith)
      obtain ⟨a1, a2⟩ := h1 (σ - round σ) h.le
      obtain ⟨b1, b2⟩ := h2 (σ - round σ) h.le
      rw [e, apply_add_int (hCp i), apply_add_int (hSp i), apply_add_int (hCp' i),
        apply_add_int (hSp' i), a1, a2, b1, b2, hc.1, hc.2]
      exact ⟨rfl, rfl⟩
  refine ⟨unlinkChart i, ⟨(contDiff_unlinkChart i).contMDiff, preserves_unlinkChart i,
      fun p hp q hq h => unlinkChart_injOn i (hp 0) (hq 0) h⟩,
    ⟨n, _, hb, hL, i, 0, 1 / (4 * Real.pi), 1, by positivity, abs_one, fun t ht s hs => ?_⟩,
    ?_, ?_, ?_⟩
  · have ht' : |t| ≤ 3 := abs_le.2 ⟨ht.1, ht.2⟩
    obtain ⟨a1, a2⟩ := h1 (t / (4 * Real.pi)) (hwin t ht')
    have e : (0 : ℝ) + 1 / (4 * Real.pi) * t = t / (4 * Real.pi) := by ring
    rw [e, one_mul]
    change twistBand i (C i) (S i) (t / (4 * Real.pi), s) = _
    rw [← unlinkChart_strip, a1, a2]
    congr 1
    ext k
    fin_cases k <;> simp [flatStrip]
  · rw [hL]
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      obtain ⟨s, hs, e1, e2⟩ := (unlinkChart_mem_bandSet_iff hCp hSp hsq i (hq 1)).1 hx
      obtain ⟨a1, a2⟩ := h1 (q 0 / (4 * Real.pi)) (hwin _ (hq 0))
      rw [a1] at e1
      rw [a2] at e2
      refine ⟨q, ⟨⟨(q 0, s), hs, ?_⟩, hq⟩, rfl⟩
      ext k
      fin_cases k <;> simp [flatStrip, e1, e2]
    · rintro ⟨q, ⟨⟨⟨t, s⟩, hs, rfl⟩, hq⟩, rfl⟩
      have ht : |t| ≤ 3 := by simpa [flatStrip] using hq 0
      obtain ⟨a1, a2⟩ := h1 (t / (4 * Real.pi)) (hwin t ht)
      refine ⟨(unlinkChart_mem_bandSet_iff hCp hSp hsq i (hq 1)).2 ⟨s, hs, ?_, ?_⟩, _, hq, rfl⟩
      · simp [flatStrip, a1]
      · simp [flatStrip, a2]
  · rw [hL']
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      obtain ⟨s, hs, e1, e2⟩ := (unlinkChart_mem_bandSet_iff hCp' hSp' hsq' i (hq 1)).1 hx
      obtain ⟨a1, a2⟩ := h2 (q 0 / (4 * Real.pi)) (hwin _ (hq 0))
      rw [a1, hcancel] at e1
      rw [a2, hcancel] at e2
      refine ⟨q, ⟨⟨(q 0, s), hs, ?_⟩, hq⟩, rfl⟩
      ext k
      fin_cases k <;> simp [twistedStrip, e1, e2]
    · rintro ⟨q, ⟨⟨⟨t, s⟩, hs, rfl⟩, hq⟩, rfl⟩
      have ht : |t| ≤ 3 := by simpa [twistedStrip] using hq 0
      obtain ⟨a1, a2⟩ := h2 (t / (4 * Real.pi)) (hwin t ht)
      rw [hcancel] at a1 a2
      refine ⟨(unlinkChart_mem_bandSet_iff hCp' hSp' hsq' i (hq 1)).2 ⟨s, hs, ?_, ?_⟩, _, hq, rfl⟩
      · simp [twistedStrip, a1]
      · simp [twistedStrip, a2]
  · rw [hL, hL']
    exact Set.Subset.antisymm (bandSet_twistBand_diff_subset hCp hSp hsq i heq h4)
      (bandSet_twistBand_diff_subset hCp' hSp' hsq' i
        (fun σ hσ => ⟨(heq σ hσ).1.symm, (heq σ hσ).2.symm⟩)
        fun j hj => ⟨(h4 j hj).1.symm, (h4 j hj).2.symm⟩)

/-! ### The angles of the twisted bands -/

/-- The step of the twisted strip, in full turns and in the parameter of the bands: a smooth
function equal to `0` for `s ≤ -1/4π` and to `1` for `s ≥ 1/4π`. -/
def twistStep (s : ℝ) : ℝ := Real.smoothTransition ((4 * Real.pi * s + 1) / 2)

/-- The step is the angle of the twisted strip, in full turns. -/
theorem two_pi_mul_twistStep (s : ℝ) : 2 * Real.pi * twistStep s = twistAngle (4 * Real.pi * s) :=
  rfl

/-- The step is `0` before the twist. -/
theorem twistStep_of_le {s : ℝ} (h : s ≤ -(1 / (4 * Real.pi))) : twistStep s = 0 := by
  have hpi := Real.pi_pos
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 4 * Real.pi * s ≤ -1 := by
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    rw [mul_neg, mul_one_div_cancel (by positivity)] at this
    exact this
  linarith

/-- The step is `1` after the twist. -/
theorem twistStep_of_ge {s : ℝ} (h : 1 / (4 * Real.pi) ≤ s) : twistStep s = 1 := by
  have hpi := Real.pi_pos
  refine Real.smoothTransition.one_of_one_le ?_
  have : 1 ≤ 4 * Real.pi * s := by
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    rw [mul_one_div_cancel (by positivity)] at this
    exact this
  linarith

/-- The step is smooth. -/
theorem contDiff_twistStep : ContDiff ℝ ∞ twistStep :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).add contDiff_const).div_const 2)

/-- The width of the step is less than half a period. -/
private theorem one_div_four_pi_lt : 1 / (4 * Real.pi) < 1 / 4 := by
  have hpi := Real.pi_gt_three
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The step minus the identity has the same values at `x - 1` and at `x` away from the step. -/
theorem twistStep_compat (x : ℝ) (h1 : 1 / (4 * Real.pi) ≤ x) (h2 : x ≤ 1 - 1 / (4 * Real.pi)) :
    twistStep (x - 1) - (x - 1) = twistStep x - x := by
  rw [twistStep_of_ge h1, twistStep_of_le (by linarith)]
  ring

/-- The smooth staircase: it rises by `1` near every integer, by the step of the twisted strip,
and is constant elsewhere. -/
def twistStair (s : ℝ) : ℝ := s + (twistStep (s - round s) - (s - round s))

/-- The staircase is smooth. -/
theorem contDiff_twistStair : ContDiff ℝ ∞ twistStair :=
  contDiff_id.add (Real.contDiff_comp_sub_round (f := fun x => twistStep x - x)
    (contDiff_twistStep.sub contDiff_id) (one_div_four_pi_lt.trans (by norm_num))
    twistStep_compat)

/-- The staircase rises by `1` over a period. -/
theorem twistStair_add_one (s : ℝ) : twistStair (s + 1) = twistStair s + 1 := by
  have h := Real.comp_sub_round_add_one (fun x => twistStep x - x) s
  rw [twistStair, h, twistStair]
  ring

/-- Near `0` the staircase is the step. -/
theorem twistStair_eq_twistStep {s : ℝ} (hs : |s| ≤ 1 / 2) : twistStair s = twistStep s := by
  have h := Real.comp_sub_round_eq_self (fun x => twistStep x - x)
    (one_div_four_pi_lt.trans (by norm_num)) twistStep_compat hs
  rw [twistStair, h]
  ring

/-- Away from the integers the staircase takes integer values. -/
theorem exists_twistStair_eq_int {s : ℝ} (hs : 1 / (4 * Real.pi) ≤ |s - round s|) :
    ∃ m : ℤ, twistStair s = m := by
  rcases le_abs'.1 hs with h | h
  · exact ⟨round s, by rw [twistStair, twistStep_of_le h]; ring⟩
  · exact ⟨round s + 1, by rw [twistStair, twistStep_of_ge h]; push_cast; ring⟩

/-- Half a period away from the integers the staircase takes integer values. -/
theorem exists_twistStair_add_half_eq_int {s : ℝ} (hs : |s| ≤ 1 / 4) :
    ∃ m : ℤ, twistStair (s + 1 / 2) = m := by
  refine exists_twistStair_eq_int (one_div_four_pi_lt.le.trans ?_)
  have h1 := abs_le.1 (abs_sub_round (s + 1 / 2))
  have h2 := abs_le.1 hs
  have hlt : ((round (s + 1 / 2) : ℤ) : ℝ) < 2 := by linarith [h1.1, h2.2]
  have hgt : (-1 : ℝ) < ((round (s + 1 / 2) : ℤ) : ℝ) := by linarith [h1.2, h2.1]
  have hlt' : round (s + 1 / 2) < 2 := by exact_mod_cast hlt
  have hgt' : -1 < round (s + 1 / 2) := by exact_mod_cast hgt
  have hcases : round (s + 1 / 2) = 0 ∨ round (s + 1 / 2) = 1 := by omega
  rcases hcases with h | h
  · rw [h, Int.cast_zero, sub_zero, abs_of_nonneg (by linarith [h2.1])]
    linarith [h2.1]
  · rw [h, Int.cast_one, abs_of_nonpos (by linarith [h2.2])]
    linarith [h2.2]

/-- **One more twist on a circle of the framed unlink is a positive twist of the framing.**  The
classes of the framed unlink with `k` twists and with one more twist on the `i`-th circle contain
framed links related by a positive twist of the framing. -/
theorem exists_isFramingTwist_twist {n : ℕ} (k : Fin n → ℤ) (i : Fin n) :
    ∃ L L' : FramedLink 𝓘(ℝ, E3) E3,
      ((framedUnlink n).twist k).skeinClass =
        Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) L ∧
      ((framedUnlink n).twist (k + Pi.single i 1)).skeinClass =
        Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) L' ∧
      IsFramingTwist (Manifold.Orientation.euclidean 3) L L' := by
  -- the angles of the two families
  set Θ : Fin n → ℝ → ℝ := fun j s => k j * (2 * Real.pi * twistStair (s + 1 / 2)) with hΘdef
  set Θ' : Fin n → ℝ → ℝ := fun j s =>
    Θ j s + ((Pi.single i 1 : Fin n → ℤ) j : ℝ) * (2 * Real.pi * twistStair s) with hΘ'def
  have hΘ : ∀ j, ContDiff ℝ ∞ (Θ j) := fun j =>
    contDiff_const.mul
      (contDiff_const.mul (contDiff_twistStair.comp (contDiff_id.add contDiff_const)))
  have hΘ' : ∀ j, ContDiff ℝ ∞ (Θ' j) := fun j =>
    (hΘ j).add (contDiff_const.mul (contDiff_const.mul contDiff_twistStair))
  have hk : ∀ j s, Θ j (s + 1) = Θ j s + k j * (2 * Real.pi) := fun j s => by
    simp only [hΘdef]
    rw [show s + 1 + 1 / 2 = s + 1 / 2 + 1 by ring, twistStair_add_one]
    ring
  have hk' : ∀ j s, Θ' j (s + 1) =
      Θ' j s + (((k + Pi.single i 1 : Fin n → ℤ) j : ℤ) : ℝ) * (2 * Real.pi) :=
    fun j s => by
      simp only [hΘ'def, hk, twistStair_add_one, Pi.add_apply]
      push_cast
      ring
  have hb := isBandFamily_twistBand_angle hΘ k hk
  have hb' := isBandFamily_twistBand_angle hΘ' _ hk'
  -- the values of the angles
  have hflat : ∀ j (s : ℝ), |s| ≤ 1 / 4 → ∃ m : ℤ, Θ j s = m * (2 * Real.pi) := fun j s hs => by
    obtain ⟨m, hm⟩ := exists_twistStair_add_half_eq_int hs
    exact ⟨k j * m, by simp only [hΘdef, hm]; push_cast; ring⟩
  have hself : ∀ s, Θ' i s = Θ i s + 2 * Real.pi * twistStair s := fun s => by
    simp only [hΘ'def, Pi.single_eq_same]
    push_cast
    ring
  refine ⟨⟨_, n, _, hb, rfl⟩, ⟨_, n, _, hb', rfl⟩, skeinClass_twist_framedUnlink hΘ k hk rfl,
    skeinClass_twist_framedUnlink hΘ' _ hk' rfl,
    isFramingTwist_twistBand hb
      (fun j s => by simp only [hk, Real.cos_add_int_mul_two_pi])
      (fun j s => by simp only [hk, Real.sin_add_int_mul_two_pi])
      (fun j s => by simp only [hk', Real.cos_add_int_mul_two_pi])
      (fun j s => by simp only [hk', Real.sin_add_int_mul_two_pi])
      (fun j s => Real.cos_sq_add_sin_sq _) (fun j s => Real.cos_sq_add_sin_sq _) i
      (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun j hj => ?_) rfl rfl⟩
  · obtain ⟨m, hm⟩ := hflat i s hs
    rw [hm, ← zero_add ((m : ℝ) * (2 * Real.pi)), Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi, Real.cos_zero, Real.sin_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨m, hm⟩ := hflat i s hs
    have hs' : |s| ≤ 1 / 2 := hs.trans (by norm_num)
    have e : Θ' i s = twistAngle (4 * Real.pi * s) + m * (2 * Real.pi) := by
      rw [hself, hm, twistStair_eq_twistStep hs', two_pi_mul_twistStep]
      ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  · obtain ⟨m, hm⟩ := exists_twistStair_eq_int (one_div_four_pi_lt.le.trans hs)
    have e : Θ' i s = Θ i s + m * (2 * Real.pi) := by
      rw [hself, hm]
      ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  · have e : Θ' j = Θ j := by
      funext s
      simp only [hΘ'def, Pi.single_eq_of_ne hj]
      push_cast
      ring
    rw [e]
    exact ⟨rfl, rfl⟩

/-! ### The flat annuli about the circles of the standard unlink -/

/-- The distance from the axis across a flat annulus: it decreases from `7/6` to `7/12` on
`[-1, 1]` and is `1` at `0`. -/
def annulusRadius (t : ℝ) : ℝ := 1 - 7 * t / 24 - t ^ 2 / 8

/-- The flat annulus about the `i`-th circle of the standard unlink, between the radii `7/12`
and `7/6`, with the circle as its core. -/
def annulusBand (i : ℕ) : ℝ × ℝ → E3 :=
  polarBand (unlinkCentre i) (fun p => annulusRadius p.2) fun _ => 0

/-- The points of a flat annulus. -/
theorem annulusBand_apply (i : ℕ) (s t : ℝ) :
    annulusBand i (s, t) = polar (unlinkCentre i) (annulusRadius t) (2 * Real.pi * s) 0 :=
  rfl

/-- The radial profile of the flat annuli is smooth. -/
theorem contDiff_annulusRadius : ContDiff ℝ ∞ fun p : ℝ × ℝ => annulusRadius p.2 :=
  (contDiff_const.sub ((contDiff_const.mul contDiff_snd).div_const 24)).sub
    ((contDiff_snd.pow 2).div_const 8)

/-- The radial profile of the flat annuli takes its values in `[7/12, 7/6]`. -/
theorem annulusRadius_mem {t : ℝ} (ht : |t| ≤ 1) :
    7 / 12 ≤ annulusRadius t ∧ annulusRadius t ≤ 7 / 6 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  unfold annulusRadius
  constructor <;> nlinarith

/-- The derivative of the radial profile of the flat annuli. -/
theorem hasDerivAt_annulusRadius (t : ℝ) : HasDerivAt annulusRadius (-7 / 24 - t / 4) t := by
  have h := ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).const_mul 7).div_const 24)).sub
    (((hasDerivAt_id t).pow 2).div_const 8)
  refine h.congr_deriv ?_
  simp
  ring

/-- The flat annuli about the circles of the standard unlink form a family of pairwise disjoint
embedded annuli. -/
theorem isBandFamily_annulusBand (n : ℕ) :
    IsBandFamily 𝓘(ℝ, E3) fun i : Fin n => annulusBand i := by
  refine isBandFamily_polarBand (R := fun _ p => annulusRadius p.2) (Z := fun _ _ => 0)
    (fun _ => contDiff_annulusRadius) (fun _ => contDiff_const) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun i s t ht => by linarith [(annulusRadius_mem ht).1])
    (fun i s t ht => by linarith [(annulusRadius_mem ht).2]) (fun i s t t' ht ht' h _ => ?_)
    (fun i s t ht => ⟨-7 / 24 - t / 4, 0, hasDerivAt_annulusRadius t, hasDerivAt_const t _,
      Or.inl ?_⟩)
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    obtain ⟨h1', h2'⟩ := abs_le.1 ht'
    simp only [annulusRadius] at h
    have h3 : (t - t') * (7 / 24 + (t + t') / 8) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith
  · have := (abs_le.1 ht).1
    linarith

/-- The framed link of the first `m` flat annuli about the circles of the standard unlink. -/
def annulusLink (m : ℕ) : FramedLink 𝓘(ℝ, E3) E3 :=
  ⟨bandSet fun i : Fin m => annulusBand i, m, _, isBandFamily_annulusBand m, rfl⟩

/-- The first zero flat annuli form the empty link. -/
theorem annulusLink_zero : annulusLink 0 = ∅ := by
  apply FramedLink.ext
  ext x
  simp only [FramedLink.coe_empty, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, -⟩
  exact i.elim0

/-- The similarity of ratio `7/12` which carries the standard flat annulus to the flat annulus
about the `m`-th circle of the standard unlink. -/
def annulusChart (m : ℕ) (p : E3) : E3 := unlinkCentre m + (7 / 12 : ℝ) • p

/-- The similarity is an oriented coordinate ball. -/
theorem isOrientedBall_annulusChart (m : ℕ) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (annulusChart m) := by
  have hc : ContDiff ℝ ∞ (annulusChart m) := contDiff_const.add (contDiff_id.const_smul _)
  refine ⟨hc.contMDiff, fun z => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_,
    fun p _ q _ h => ?_⟩
  · have hf : fderiv ℝ (annulusChart m) z = (7 / 12 : ℝ) • ContinuousLinearMap.id ℝ E3 :=
      (((hasFDerivAt_id z).const_smul (7 / 12 : ℝ)).const_add (unlinkCentre m)).fderiv
    rw [hf, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  · have h' : (7 / 12 : ℝ) • p = (7 / 12 : ℝ) • q := add_left_cancel h
    exact smul_right_injective E3 (by norm_num : (7 / 12 : ℝ) ≠ 0) h'

/-- The flat annulus about the `m`-th circle of the standard unlink is the image of the standard
flat annulus under the similarity. -/
theorem annulusBand_image (m : ℕ) :
    {x | ∃ s t : ℝ, |t| ≤ 1 ∧ annulusBand m (s, t) = x} = annulusChart m '' standardAnnulus := by
  ext x
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := annulusRadius_mem ht
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    set q : E3 := !₂[12 / 7 * annulusRadius t * Real.cos (2 * Real.pi * s),
      12 / 7 * annulusRadius t * Real.sin (2 * Real.pi * s), 0] with hq
    have e : q 0 * q 0 + q 1 * q 1 = (12 / 7 * annulusRadius t) ^ 2 := by
      simp only [hq]
      simp
      linear_combination (12 / 7 * annulusRadius t) ^ 2 * hcs
    refine ⟨q, ⟨by simp [hq], ?_, ?_⟩, ?_⟩
    · rw [e]
      nlinarith
    · rw [e]
      nlinarith
    · rw [annulusBand_apply, annulusChart, polar]
      congr 1
      ext k
      fin_cases k <;> simp [hq] <;> ring
  · rintro ⟨q, ⟨hq2, hq1, hq4⟩, rfl⟩
    set r : ℝ := Real.sqrt (q 0 * q 0 + q 1 * q 1) with hr
    have hnn : 0 ≤ q 0 * q 0 + q 1 * q 1 := by
      nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1)]
    have hrsq : r ^ 2 = q 0 * q 0 + q 1 * q 1 := Real.sq_sqrt hnn
    have hr1 : 1 ≤ r := by
      rw [hr]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hr2 : r ≤ 2 := by
      rw [hr]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have hr0 : 0 < r := by linarith
    have hunit : (q 0 / r) ^ 2 + (q 1 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hrsq]
      have : q 0 ^ 2 + q 1 ^ 2 = q 0 * q 0 + q 1 * q 1 := by ring
      rw [this]
      exact div_self (by rw [← hrsq]; positivity)
    obtain ⟨θ, hc, hs⟩ := Knot.exists_cos_sin_of_sq_add_sq_eq_one hunit
    have hcont : ContinuousOn annulusRadius (Set.Icc (-1 : ℝ) 1) := by
      unfold annulusRadius
      fun_prop
    have hmem : 7 / 12 * r ∈ Set.Icc (annulusRadius 1) (annulusRadius (-1)) := by
      constructor <;> (unfold annulusRadius; norm_num; linarith)
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hcont hmem
    refine ⟨θ / (2 * Real.pi), t, abs_le.2 ⟨ht.1, ht.2⟩, ?_⟩
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    rw [annulusBand_apply, e, htr, annulusChart, polar, hc, hs]
    congr 1
    ext k
    fin_cases k
    · simp
      field_simp
    · simp
      field_simp
    · simp [hq2]

/-- **The flat annuli are trivial components.**  The first `m + 1` flat annuli about the circles
of the standard unlink are the disjoint union of the first `m` ones and a trivial framed
knot. -/
theorem isTrivialUnion_annulusLink (m : ℕ) :
    IsTrivialUnion (Manifold.Orientation.euclidean 3) (annulusLink m) (annulusLink (m + 1)) := by
  refine ⟨annulusChart m, isOrientedBall_annulusChart m, Set.disjoint_left.2 ?_, ?_⟩
  · rintro x ⟨p, hp, rfl⟩ ⟨j, s, t, ht, h⟩
    replace h : annulusBand j (s, t) = annulusChart m p := h
    have h0 := congrArg (fun v : E3 => v 0) h
    simp only [annulusBand_apply, polar_apply_zero, annulusChart, unlinkCentre, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at h0
    simp only [Matrix.cons_val_zero] at h0
    have hj : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
    obtain ⟨h1, h2⟩ := annulusRadius_mem ht
    have c1 := Real.neg_one_le_cos (2 * Real.pi * s)
    have c2 := Real.cos_le_one (2 * Real.pi * s)
    have hp0 := abs_le.1 (hp 0)
    nlinarith
  · ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact Or.inl ⟨j, s, t, ht, rfl⟩
      · refine Or.inr ?_
        rw [← annulusBand_image]
        exact ⟨s, t, ht, by simp⟩
    · rintro (⟨j, s, t, ht, rfl⟩ | hx)
      · exact ⟨j.castSucc, s, t, ht, rfl⟩
      · rw [← annulusBand_image] at hx
        obtain ⟨s, t, ht, rfl⟩ := hx
        exact ⟨Fin.last m, s, t, ht, by simp⟩

/-- The value on the first `m` flat annuli of a function of framed links which a union with a
trivial framed knot multiplies by `d`: the `m`-th power of `d` times the value on the empty
link. -/
theorem apply_annulusLink {R : Type*} [Semiring R] {N : Type*} [AddCommMonoid N] [Module R N]
    (f : FramedLink 𝓘(ℝ, E3) E3 → N) (d : R)
    (htriv : ∀ L L', IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' → f L' = d • f L)
    (m : ℕ) : f (annulusLink m) = d ^ m • f ∅ := by
  induction m with
  | zero => rw [annulusLink_zero, pow_zero, one_smul]
  | succ m ih => rw [htriv _ _ (isTrivialUnion_annulusLink m), ih, smul_smul, pow_succ']

/-- The flat annuli sweep out a framed link in the class of the framed unlink without twists. -/
theorem skeinClass_twist_zero_framedUnlink (n : ℕ) :
    ((framedUnlink n).twist 0).skeinClass =
      Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) (annulusLink n) := by
  have hb := isBandFamily_annulusBand n
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hcore : ∀ (i : Fin n) (θ : ℝ), (Knot.FramedLink.ofBands _ hb).toFun i θ =
      Knot.unlinkCurve i θ := fun i θ => by
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    rw [Knot.FramedLink.ofBands_toFun, annulusBand_apply, e]
    ext k
    fin_cases k <;> simp [Knot.unlinkCurve, unlinkCentre, annulusRadius]
  have hiso : (Knot.FramedLink.ofBands _ hb).IsotopicB (framedUnlink n) := by
    refine Knot.FramedLink.isotopic_of_framing_segment _ _
      (fun i θ => (hcore i θ).trans (framedUnlink_toFun n i θ).symm) fun u hu i θ c hcon => ?_
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
      field_simp
    have hd : deriv ((Knot.FramedLink.ofBands _ hb).toFun i) θ =
        !₂[-Real.sin θ, Real.cos θ, 0] := by
      have h : (Knot.FramedLink.ofBands _ hb).toFun i = Knot.xyCircle (3 * ((i : ℕ) : ℝ)) :=
        funext fun θ => hcore i θ
      rw [h, (Knot.hasDerivAt_xyCircle _ θ).deriv]
    have hf : (Knot.FramedLink.ofBands _ hb).framing i θ =
        !₂[-7 / 24 * Real.cos θ, -7 / 24 * Real.sin θ, 0] := by
      rw [Knot.FramedLink.ofBands_framing]
      have h := fderiv_polarBand_snd (unlinkCentre i) contDiff_annulusRadius
        (contDiff_const (c := (0 : ℝ))) (s := θ / (2 * Real.pi))
        (by simpa using hasDerivAt_annulusRadius 0) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      rw [e] at h
      exact h
    rw [hd, hf, framedUnlink_framing] at hcon
    have h0 := congrArg (fun v : E3 => v 0) hcon
    have h1 := congrArg (fun v : E3 => v 1) hcon
    simp at h0 h1
    have ha : (1 - u) * (7 / 24) + u / 36 = 0 := by
      linear_combination (-Real.cos θ) * h0 - Real.sin θ * h1 -
        ((1 - u) * (7 / 24) + u / 36) * (Real.cos_sq_add_sin_sq θ)
    nlinarith [hu.1, hu.2]
  rw [← ((hiso.trans (framedUnlink n).isotopic_twist_zero)).skeinClass_eq]
  exact Knot.FramedLink.skeinClass_ofBands _ hb rfl

/-! ### The class of a framed link whose cores form a trivial link -/

/-- A property of families of integers which holds for the zero family and is invariant under
adding `1` to one integer of the family holds for every family. -/
private theorem forall_of_add_single {n : ℕ} {P : (Fin n → ℤ) → Prop} (h0 : P 0)
    (h : ∀ k i, P k ↔ P (k + Pi.single i 1)) (k : Fin n → ℤ) : P k := by
  have hm : ∀ (l : Fin n → ℤ) (i : Fin n) (m : ℤ), P l → P (l + Pi.single i m) := by
    intro l i m hl
    induction m using Int.induction_on with
    | zero => simpa using hl
    | succ m ih =>
      have e : l + Pi.single i ((m : ℤ) + 1) = l + Pi.single i (m : ℤ) + Pi.single i 1 := by
        rw [Pi.single_add, add_assoc]
      rw [e]
      exact (h _ i).1 ih
    | pred m ih =>
      have e : l + Pi.single i (-(m : ℤ) - 1) + Pi.single i 1 = l + Pi.single i (-(m : ℤ)) := by
        rw [add_assoc, ← Pi.single_add, sub_add_cancel]
      exact (h _ i).2 (e ▸ ih)
  have hs : ∀ s : Finset (Fin n), P (∑ i ∈ s, Pi.single i (k i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm]
      exact hm _ i _ ih
  have := hs Finset.univ
  rwa [Finset.univ_sum_single] at this

/-- **The twisted unlinks are unit multiples of the flat annuli.**  Let `f` be a function of framed
links of `ℝ³` with values in a module which is constant on isotopy classes and which a positive
twist of the framing multiplies by the unit `a`.  Then the value of `f` on a framed link in the
class of the framed unlink with any twists lies in a submodule if and only if its value on the
flat annuli does: the twists are removed by the twists of the framing. -/
theorem mem_iff_of_skeinClass_twist {R : Type*} [Semiring R] {N : Type*} [AddCommMonoid N]
    [Module R N] (f : FramedLink 𝓘(ℝ, E3) E3 → N) (a : Rˣ) (S : Submodule R N)
    (hiso : ∀ L L', L.IsotopicB L' → f L = f L')
    (htw : ∀ L L', IsFramingTwist (Manifold.Orientation.euclidean 3) L L' → f L' = (a : R) • f L)
    {n : ℕ} (k : Fin n → ℤ) {L : FramedLink 𝓘(ℝ, E3) E3}
    (hL : ((framedUnlink n).twist k).skeinClass =
      Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) L) :
    f L ∈ S ↔ f (annulusLink n) ∈ S := by
  revert L
  refine forall_of_add_single (P := fun k => ∀ {L : FramedLink 𝓘(ℝ, E3) E3},
    ((framedUnlink n).twist k).skeinClass =
      Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) L →
        (f L ∈ S ↔ f (annulusLink n) ∈ S)) ?_ ?_ k
  · intro L hL
    rw [hiso L (annulusLink n)
      (Quotient.exact (hL.symm.trans (skeinClass_twist_zero_framedUnlink n)))]
  · intro k i
    obtain ⟨L₁, L₂, h1, h2, h12⟩ := exists_isFramingTwist_twist k i
    have e12 : f L₂ ∈ S ↔ f L₁ ∈ S := by
      rw [htw L₁ L₂ h12]
      refine ⟨fun h => ?_, S.smul_mem _⟩
      have h' := S.smul_mem ((a⁻¹ : Rˣ) : R) h
      rwa [smul_smul, Units.inv_mul, one_smul] at h'
    constructor
    · intro hP L hL
      rw [hiso L L₂ (Quotient.exact (hL.symm.trans h2)), e12]
      exact hP h1
    · intro hP L hL
      rw [hiso L L₁ (Quotient.exact (hL.symm.trans h1)), ← e12]
      exact hP h2

/-- **The twisted unlinks are multiples of the empty link.**  Let `f` be a function of framed
links of `ℝ³` with values in a module which is constant on isotopy classes, which a positive
twist of the framing multiplies by the unit `a` and a union with a trivial framed knot by `d`.
Then the value of `f` on a framed link in the class of the framed unlink with any twists lies in
the span of its value on the empty link: the twists are removed by the twists of the framing and
the flat annuli as trivial components. -/
theorem mem_span_of_skeinClass_twist {R : Type*} [Semiring R] {N : Type*} [AddCommMonoid N]
    [Module R N] (f : FramedLink 𝓘(ℝ, E3) E3 → N) (a : Rˣ) (d : R)
    (hiso : ∀ L L', L.IsotopicB L' → f L = f L')
    (htw : ∀ L L', IsFramingTwist (Manifold.Orientation.euclidean 3) L L' → f L' = (a : R) • f L)
    (htriv : ∀ L L', IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' → f L' = d • f L)
    {n : ℕ} (k : Fin n → ℤ) {L : FramedLink 𝓘(ℝ, E3) E3}
    (hL : ((framedUnlink n).twist k).skeinClass =
      Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) L) :
    f L ∈ Submodule.span R {f ∅} := by
  rw [mem_iff_of_skeinClass_twist f a _ hiso htw k hL, apply_annulusLink f d htriv]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Unlink

open Unlink in
/-- **A framed link whose cores form a trivial link is a unit multiple of the flat annuli.**  Let
`f` be a function of framed links of `ℝ³` with values in a module which is constant on isotopy
classes and which a positive twist of the framing multiplies by the unit `a`.  Then the value of
`f` on a framed link whose cores form a link isotopic to the standard unlink with `n` components
lies in a submodule if and only if its value on the `n` flat annuli does. -/
theorem mem_iff_of_isotopic_unlink {R : Type*} [Semiring R] {N : Type*} [AddCommMonoid N]
    [Module R N] (f : FramedLink 𝓘(ℝ, E3) E3 → N) (a : Rˣ) (S : Submodule R N)
    (hiso : ∀ L L', L.IsotopicB L' → f L = f L')
    (htw : ∀ L L', IsFramingTwist (Manifold.Orientation.euclidean 3) L L' → f L' = (a : R) • f L)
    {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) {L : FramedLink 𝓘(ℝ, E3) E3}
    (hL : (L : Set E3) = bandSet b) (h : (coreLink b hb).IsotopicB (Knot.unlink n)) :
    f L ∈ S ↔ f (annulusLink n) ∈ S := by
  obtain ⟨K', hK', hKiso⟩ := (Knot.FramedLink.ofBands b hb).exists_isotopic_of_link_isotopic h
  obtain ⟨k, hk⟩ := K'.exists_isotopic_twist (framedUnlink n) fun i t => by
    rw [framedUnlink_toFun]
    exact congrArg (fun K : Knot.Link 𝓘(ℝ, E3) E3 n => K i t) hK'
  refine mem_iff_of_skeinClass_twist f a S hiso htw k ?_
  rw [← (hKiso.trans hk).skeinClass_eq]
  exact Knot.FramedLink.skeinClass_ofBands b hb hL

open Unlink in
/-- **A function of framed links on a framed link whose cores form a trivial link.**  Let `f` be
a function of framed links of `ℝ³` with values in a module which is constant on isotopy classes,
which a positive twist of the framing multiplies by the unit `a` and a union with a trivial
framed knot by `d`.  Then the value of `f` on a framed link whose cores form a link isotopic to
the standard unlink lies in the span of its value on the empty link. -/
theorem mem_span_of_isotopic_unlink {R : Type*} [Semiring R] {N : Type*} [AddCommMonoid N]
    [Module R N] (f : FramedLink 𝓘(ℝ, E3) E3 → N) (a : Rˣ) (d : R)
    (hiso : ∀ L L', L.IsotopicB L' → f L = f L')
    (htw : ∀ L L', IsFramingTwist (Manifold.Orientation.euclidean 3) L L' → f L' = (a : R) • f L)
    (htriv : ∀ L L', IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' → f L' = d • f L)
    {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) {L : FramedLink 𝓘(ℝ, E3) E3}
    (hL : (L : Set E3) = bandSet b) (h : (coreLink b hb).IsotopicB (Knot.unlink n)) :
    f L ∈ Submodule.span R {f ∅} := by
  rw [mem_iff_of_isotopic_unlink f a _ hiso htw hb hL h, apply_annulusLink f d htriv]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- (UL) **A framed link whose cores form a trivial link is a multiple of the empty link**: its
class in the module of the skein and framing relations of `ℝ³`, modulo the relations removing a
trivial component, lies in the span of the class of the empty link. -/
theorem mkQ_mem_span_of_isotopic_unlink {R : Type*} [CommRing R] (a x : Rˣ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) {L : FramedLink 𝓘(ℝ, E3) E3}
    (hL : (L : Set E3) = bandSet b) (h : (coreLink b hb).IsotopicB (Knot.unlink n)) :
    (KauffmanLinkModule.trivialComponentRelations (Manifold.Orientation.euclidean 3) R a x).mkQ
        (KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x L) ∈
      Submodule.span R
        {(KauffmanLinkModule.trivialComponentRelations (Manifold.Orientation.euclidean 3)
            R a x).mkQ (KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x ∅)} :=
  mem_span_of_isotopic_unlink
    (fun L => (KauffmanLinkModule.trivialComponentRelations (Manifold.Orientation.euclidean 3)
      R a x).mkQ (KauffmanLinkModule.mk (Manifold.Orientation.euclidean 3) R a x L))
    a (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1)
    (fun _ _ hLL' => by rw [KauffmanLinkModule.mk_eq_mk_of_isotopic _ R a x hLL'])
    (fun _ _ hLL' => by rw [KauffmanLinkModule.mk_eq_smul_mk _ R a x hLL', map_smul])
    (fun _ _ hLL' => KauffmanLinkModule.mkQ_mk_eq_of_isTrivialUnion _ R a x hLL') hb hL h

end KauffmanSphere

end Skein

