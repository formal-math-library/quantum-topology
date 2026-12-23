/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Skein.Wall.AffineWindow
import Canon.Lemmas.Skein.Wall.CupDefs
import Canon.Lemmas.Skein.Wall.FramedImplant

/-!
# From a full turn to a curl: the four families of framed curves

A band over a straight segment whose transversal makes a full turn about the core is deformed
into the vertical ribbon over a curl in four steps, each a family of framed curves
(`Skein.KRel.IsFramedFamily`).  Let `(X, Y, Z)` be a curl whose loop hangs below the axis and
whose height increases between the turning points `sE < sW`; let `ϖ` be the angle
`Skein.KRel.curlTiltAngle`, which is `π / 2` between the turning points and `0` outside the curl,
and `β` the angle `Skein.KRel.curlTwistAngle`, which increases from `0` to `π` before the first
turning point and from `π` to `2π` between the two.  With the field
`Skein.KRel.curlField X Y r = (-sin r Y', sin r X', cos r)` of the curl, horizontal and normal
to the shadow for `r = π / 2` and vertical for `r = 0`, the four families are:

1. on the straight core, the heights of the curl are switched on and the given full turn is
   replaced by the turn with the angle `β`;
2. on the straight core with the heights of the curl, the turning field is replaced by the
   field of the curl of angle `ϖ` along a segment;
3. the core is unfolded into the curl by a segment, with the field of angle `ϖ`;
4. on the curl, the angle of the field is scaled down to `0`: the field becomes vertical.

## Main definitions

* `Skein.KRel.curlTiltAngle`, `Skein.KRel.curlTwistAngle`: the two angle profiles.
* `Skein.KRel.unfoldCore`, `Skein.KRel.unfoldVel`: the curves between the straight core and the
  curl, and their velocities.
* `Skein.KRel.angleField`, `Skein.KRel.curlField`: the turning field and the field of the curl.

## Main results

* `Skein.KRel.IsCurl.isFramedFamily_twist`, `Skein.KRel.IsCurl.isFramedFamily_mix`,
  `Skein.KRel.IsCurl.isFramedFamily_unfold`, `Skein.KRel.IsCurl.isFramedFamily_turn`: the four
  families.
-/

open scoped ContDiff
open Set Function Real

noncomputable section

namespace Skein.KRel

/-! ### The two angle profiles -/

/-- The angle of the field of a curl with the turning points `sE < sW`: it is `π / 2` between
the turning points and `0` outside `(-2, 2)`. -/
def curlTiltAngle (sE sW s : ℝ) : ℝ :=
  π / 2 * (smoothTransition ((s + 2) / (sE + 2)) * smoothTransition ((2 - s) / (2 - sW)))

/-- The angle of the full turn which a curl with the turning points `sE < sW` unfolds to: it is
`0` up to `-2`, `π` at the first turning point and `2π` from the second turning point on. -/
def curlTwistAngle (sE sW s : ℝ) : ℝ :=
  π * smoothTransition ((s + 2) / (sE + 2)) + π * smoothTransition ((s - sE) / (sW - sE))

/-- The angle of the field of a curl is smooth. -/
theorem contDiff_curlTiltAngle (sE sW : ℝ) : ContDiff ℝ ∞ (curlTiltAngle sE sW) :=
  contDiff_const.mul
    ((smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))

/-- The angle of the field of a curl lies between `0` and `π / 2`. -/
theorem curlTiltAngle_mem_Icc (sE sW s : ℝ) : curlTiltAngle sE sW s ∈ Icc 0 (π / 2) := by
  have h1 := smoothTransition.nonneg ((s + 2) / (sE + 2))
  have h1' := smoothTransition.le_one ((s + 2) / (sE + 2))
  have h2 := smoothTransition.nonneg ((2 - s) / (2 - sW))
  have h2' := smoothTransition.le_one ((2 - s) / (2 - sW))
  have hp := pi_pos
  unfold curlTiltAngle
  constructor
  · positivity
  · nlinarith [mul_le_one₀ h1' h2 h2', mul_nonneg h1 h2]

/-- Between the turning points the angle of the field of a curl is `π / 2`. -/
theorem curlTiltAngle_of_mem_Icc {sE sW s : ℝ} (hE : -2 < sE) (hW : sW < 2) (hs : s ∈ Icc sE sW) :
    curlTiltAngle sE sW s = π / 2 := by
  unfold curlTiltAngle
  rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by linarith)]
    linarith [hs.2]
  · rw [le_div_iff₀ (by linarith)]
    linarith [hs.1]

/-- Outside `(-2, 2)` the angle of the field of a curl is `0`. -/
theorem curlTiltAngle_of_two_le_abs {sE sW s : ℝ} (hE : -2 < sE) (hW : sW < 2) (hs : 2 ≤ |s|) :
    curlTiltAngle sE sW s = 0 := by
  unfold curlTiltAngle
  rcases le_abs'.1 hs with h | h
  · rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring
  · rw [smoothTransition.zero_of_nonpos (x := (2 - s) / (2 - sW))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring

/-- The angle of the full turn is smooth. -/
theorem contDiff_curlTwistAngle (sE sW : ℝ) : ContDiff ℝ ∞ (curlTwistAngle sE sW) :=
  (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _))).add
    (contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- Before the first turning point the angle of the full turn lies in `[0, π)`. -/
theorem curlTwistAngle_mem_Ico {sE sW s : ℝ} (hE : -2 < sE) (hEW : sE < sW) (hs : s < sE) :
    curlTwistAngle sE sW s ∈ Ico 0 π := by
  have h1 := smoothTransition.nonneg ((s + 2) / (sE + 2))
  have h1' : smoothTransition ((s + 2) / (sE + 2)) < 1 :=
    smoothTransition.lt_one_of_lt_one (by rw [div_lt_one (by linarith)]; linarith)
  have h2 : smoothTransition ((s - sE) / (sW - sE)) = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hp := pi_pos
  unfold curlTwistAngle
  rw [h2, mul_zero, add_zero]
  exact ⟨by positivity, by nlinarith⟩

/-- At the first turning point the angle of the full turn is `π`. -/
theorem curlTwistAngle_fst {sE sW : ℝ} (hE : -2 < sE) : curlTwistAngle sE sW sE = π := by
  unfold curlTwistAngle
  rw [div_self (by linarith), smoothTransition.one, sub_self, zero_div, smoothTransition.zero]
  ring

/-- Between the turning points the angle of the full turn lies in `(π, 2π)`. -/
theorem curlTwistAngle_mem_Ioo {sE sW s : ℝ} (hE : -2 < sE) (hs : s ∈ Ioo sE sW) :
    curlTwistAngle sE sW s ∈ Ioo π (2 * π) := by
  have hEW : sE < sW := hs.1.trans hs.2
  have h1 : smoothTransition ((s + 2) / (sE + 2)) = 1 :=
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith [hs.1])
  have h2 : 0 < smoothTransition ((s - sE) / (sW - sE)) :=
    smoothTransition.pos_of_pos (div_pos (by linarith [hs.1]) (by linarith))
  have h2' : smoothTransition ((s - sE) / (sW - sE)) < 1 :=
    smoothTransition.lt_one_of_lt_one (by rw [div_lt_one (by linarith)]; linarith [hs.2])
  have hp := pi_pos
  unfold curlTwistAngle
  rw [h1, mul_one]
  exact ⟨by nlinarith, by nlinarith⟩

/-- From the second turning point on the angle of the full turn is `2π`. -/
theorem curlTwistAngle_of_le {sE sW s : ℝ} (hE : -2 < sE) (hEW : sE < sW) (hs : sW ≤ s) :
    curlTwistAngle sE sW s = 2 * π := by
  unfold curlTwistAngle
  rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [le_div_iff₀ (by linarith)]
    linarith

/-- Up to `-2` the angle of the full turn is `0`. -/
theorem curlTwistAngle_of_le_neg_two {sE sW s : ℝ} (hE : -2 < sE) (hEW : sE < sW)
    (hs : s ≤ -2) : curlTwistAngle sE sW s = 0 := by
  unfold curlTwistAngle
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    smoothTransition.zero_of_nonpos (x := (s - sE) / (sW - sE))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

/-! ### The two fields -/

/-- The field `(0, ν sin θ, cos θ)` of a band turned by the angle `θ` about the first axis. -/
def angleField (ν θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, ν * sin θ, cos θ]

/-- The field `cos r e_z + sin r n` along the curve with the shadow `(X, Y)`, at the parameter
`s`: `n = (-Y' s, X' s, 0)` is the horizontal normal of the shadow. -/
def curlField (X Y : ℝ → ℝ) (r s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(sin r * deriv Y s), sin r * deriv X s, cos r]

/-- The turning field is vertical where the sine of the angle vanishes and its cosine is `1`. -/
theorem angleField_of_sin_eq_zero (ν : ℝ) {θ : ℝ} (hs : sin θ = 0) (hc : cos θ = 1) :
    angleField ν θ = EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [angleField, hs, hc]

/-- The turning field does not vanish. -/
theorem angleField_ne_zero {ν : ℝ} (hν : ν ≠ 0) (θ : ℝ) : angleField ν θ ≠ 0 := by
  intro h
  have h1 : ν * sin θ = 0 := by
    simpa [angleField] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : cos θ = 0 := by
    simpa [angleField] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have h3 : sin θ = 0 := (mul_eq_zero.1 h1).resolve_left hν
  have := sin_sq_add_cos_sq θ
  rw [h2, h3] at this
  norm_num at this

/-- The field of the curl of angle `0` is vertical. -/
theorem curlField_zero (X Y : ℝ → ℝ) (s : ℝ) : curlField X Y 0 s = EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [curlField]

/-- The turning field with smooth data is smooth. -/
theorem _root_.ContDiff.angleField {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ν θ : P → ℝ} (hν : ContDiff ℝ ∞ ν) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun w => angleField (ν w) (θ w) :=
  contDiff_vec3 contDiff_const (hν.mul (contDiff_sin.comp hθ)) (contDiff_cos.comp hθ)

/-- The field of a smooth curve with smooth data is smooth. -/
theorem _root_.ContDiff.curlField {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X Y : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) {r s : P → ℝ}
    (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ fun w => curlField X Y (r w) (s w) := by
  have hX' : ContDiff ℝ ∞ (deriv X) := (contDiff_infty_iff_deriv.1 hX).2
  have hY' : ContDiff ℝ ∞ (deriv Y) := (contDiff_infty_iff_deriv.1 hY).2
  exact contDiff_vec3 ((contDiff_sin.comp hr).mul (hY'.comp hs)).neg
    ((contDiff_sin.comp hr).mul (hX'.comp hs)) (contDiff_cos.comp hr)

/-! ### The curves between the straight core and the curl -/

/-- The curve `x ↦ (d + (1 - p) s + p X s, p Y s, z₀ + q Z s)`, `s = x - d`: the straight core
at the height `z₀` for `p = q = 0`, the curve `(X, Y, Z)` placed at `d` for `p = q = 1`. -/
def unfoldCore (X Y Z : ℝ → ℝ) (z₀ d p q x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[d + ((1 - p) * (x - d) + p * X (x - d)), p * Y (x - d), z₀ + q * Z (x - d)]

/-- The velocity of the curve `Skein.KRel.unfoldCore`. -/
def unfoldVel (X Y Z : ℝ → ℝ) (d p q x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 - p + p * deriv X (x - d), p * deriv Y (x - d), q * deriv Z (x - d)]

variable {X Y Z : ℝ → ℝ}

/-- The velocity of the curves between the straight core and the curl. -/
theorem hasDerivAt_unfoldCore (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (z₀ d p q x : ℝ) : HasDerivAt (unfoldCore X Y Z z₀ d p q) (unfoldVel X Y Z d p q x) x := by
  have hs : HasDerivAt (fun x : ℝ => x - d) 1 x := (hasDerivAt_id x).sub_const d
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun x => f (x - d)) (deriv f (x - d)) x := fun {f} hf => by
    have h1 : HasDerivAt f (deriv f (x - d)) (x - d) :=
      (hf.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 := h1.comp x hs
    rw [mul_one] at h2
    exact h2
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa [unfoldCore, unfoldVel] using
      ((hs.const_mul (1 - p)).add ((hd hX).const_mul p)).const_add d
  · simpa [unfoldCore, unfoldVel] using (hd hY).const_mul p
  · simpa [unfoldCore, unfoldVel] using ((hd hZ).const_mul q).const_add z₀

/-- The curves between the straight core and the curl depend smoothly on their data. -/
theorem contDiff_unfoldCore (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (z₀ d : ℝ) {p q : ℝ × ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun w : ℝ × ℝ => unfoldCore X Y Z z₀ d (p w) (q w) w.2 := by
  have hs : ContDiff ℝ ∞ fun w : ℝ × ℝ => w.2 - d := _root_.contDiff_snd.sub contDiff_const
  exact contDiff_vec3
    (contDiff_const.add (((contDiff_const.sub hp).mul hs).add (hp.mul (hX.comp hs))))
    (hp.mul (hY.comp hs)) (contDiff_const.add (hq.mul (hZ.comp hs)))

/-- For `p = 0` the curve is a graph over the first axis: it is injective. -/
theorem injective_unfoldCore_zero (X Y Z : ℝ → ℝ) (z₀ d q : ℝ) :
    Injective (unfoldCore X Y Z z₀ d 0 q) := by
  intro x x' h
  simpa [unfoldCore] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h

variable {sE sW ρ : ℝ}

/-- The turning points of a curl lie in `(-2, 2)`, the first one before the second one. -/
theorem IsCurl.lt_and_lt_and_lt (h : IsCurl X Y Z sE sW ρ) : -2 < sE ∧ sE < sW ∧ sW < 2 := by
  obtain ⟨h1, h2, h3⟩ := h.zones
  have := h.radius_pos
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A parameter which is not in `(d - 2, d + 2)` is outside the curl placed at `d`. -/
theorem two_le_abs_sub_of_notMem {d x : ℝ} (hx : x ∉ Ioo (d - 2) (d + 2)) : 2 ≤ |x - d| := by
  rw [le_abs']
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  exact hx ⟨by linarith [hcon.1], by linarith [hcon.2]⟩

/-- Outside the curl the curves between the straight core and the curl are the straight
core. -/
theorem IsCurl.unfoldCore_of_notMem (h : IsCurl X Y Z sE sW ρ) (z₀ d p q : ℝ) {x : ℝ}
    (hx : x ∉ Ioo (d - 2) (d + 2)) : unfoldCore X Y Z z₀ d p q x = !₂[x, 0, z₀] := by
  obtain ⟨h1, h2, h3⟩ := h.eq_of_two_le_abs (x - d) (two_le_abs_sub_of_notMem hx)
  ext i
  fin_cases i
  · simp only [unfoldCore, h1]
    simp
    ring
  · simp [unfoldCore, h2]
  · simp [unfoldCore, h3]

/-- The curves between the straight core and a curl of heights at most `η < H` stay in the box
of height `H` over the interval of the curl. -/
theorem IsCurl.unfoldCore_mem_box (h : IsCurl X Y Z sE sW ρ) {η H : ℝ} (hη : ∀ s, |Z s| ≤ η)
    (hηH : η < H) (z₀ d : ℝ) {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Icc (d - 2) (d + 2)) :
    unfoldCore X Y Z z₀ d p q x 0 ∈ Icc (d - 2) (d + 2) ∧ |unfoldCore X Y Z z₀ d p q x 1| < 2 ∧
      |unfoldCore X Y Z z₀ d p q x 2 - z₀| < H := by
  have hs : |x - d| ≤ 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hX := abs_le.1 (h.abs_fst_le (x - d) hs)
  have hs' := abs_le.1 hs
  have hY := abs_le.1 (h.abs_snd_le (x - d))
  have hZ := abs_le.1 (hη (x - d))
  have h0 : (unfoldCore X Y Z z₀ d p q x) 0 = d + ((1 - p) * (x - d) + p * X (x - d)) := rfl
  have h1 : (unfoldCore X Y Z z₀ d p q x) 1 = p * Y (x - d) := rfl
  have h2 : (unfoldCore X Y Z z₀ d p q x) 2 = z₀ + q * Z (x - d) := rfl
  rw [h0, h1, h2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [hp.1, hp.2, hX.1, hs'.1]
  · nlinarith [hp.1, hp.2, hX.2, hs'.2]
  · rw [abs_lt]
    constructor <;> nlinarith [hp.1, hp.2, hY.1, hY.2]
  · rw [add_sub_cancel_left, abs_lt]
    constructor <;> nlinarith [hq.1, hq.2, hZ.1, hZ.2]

/-- The curves between the straight core with the heights of a curl and the curl are
injective. -/
theorem IsCurl.injective_unfoldCore (h : IsCurl X Y Z sE sW ρ) (z₀ d : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : Injective (unfoldCore X Y Z z₀ d p 1) := by
  intro x x' hxx
  have h0 : d + ((1 - p) * (x - d) + p * X (x - d)) = d + ((1 - p) * (x' - d) + p * X (x' - d)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hxx
  have h2 : z₀ + 1 * Z (x - d) = z₀ + 1 * Z (x' - d) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hxx
  have := h.eq_of_unfold_eq hp (s := x - d) (s' := x' - d) (by linarith) (by linarith)
  linarith

/-! ### The four families -/

variable {η H : ℝ}

/-- **First family.**  On the straight core the heights of the curl are switched on, while the
band turned by the angle `θ`, from `0` to `2π`, with the transversal `(0, ν sin θ, cos θ)`, is
replaced by the band turned by the angle `Skein.KRel.curlTwistAngle`. -/
theorem IsCurl.isFramedFamily_twist (h : IsCurl X Y Z sE sW ρ) (hη : ∀ s, |Z s| ≤ η)
    (hηH : η < H) (z₀ d : ℝ) {ν : ℝ} (hν : 0 < ν) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ0 : ∀ x, x ≤ d - 2 → θ x = 0) (hθ1 : ∀ x, d + 2 ≤ x → θ x = 2 * π) :
    IsFramedFamily (d - 2) (d + 2) z₀ H (fun u x => unfoldCore X Y Z z₀ d 0 u x)
      (fun u x => angleField ((1 - u) * ν + u)
        ((1 - u) * θ x + u * curlTwistAngle sE sW (x - d)))
      (fun u x => unfoldVel X Y Z d 0 u x) := by
  obtain ⟨hE, hEW, hW⟩ := h.lt_and_lt_and_lt
  have h1u : ContDiff ℝ ∞ fun w : ℝ × ℝ => 1 - w.1 := contDiff_const.sub _root_.contDiff_fst
  refine ⟨contDiff_unfoldCore h.contDiff_fst h.contDiff_snd h.contDiff_height z₀ d
    contDiff_const _root_.contDiff_fst, ?_, fun u x => hasDerivAt_unfoldCore h.contDiff_fst
    h.contDiff_snd h.contDiff_height z₀ d 0 u x, fun u x hx => h.unfoldCore_of_notMem z₀ d 0 u hx,
    fun u x hx => ?_, fun u hu x => ?_, fun u _ => injective_unfoldCore_zero X Y Z z₀ d u,
    fun u hu x hx => h.unfoldCore_mem_box hη hηH z₀ d ⟨le_rfl, zero_le_one⟩ hu hx⟩
  · exact ContDiff.angleField ((h1u.mul contDiff_const).add _root_.contDiff_fst)
      ((h1u.mul (hθ.comp _root_.contDiff_snd)).add (_root_.contDiff_fst.mul
        ((contDiff_curlTwistAngle sE sW).comp (_root_.contDiff_snd.sub contDiff_const))))
  · rcases le_abs'.1 (two_le_abs_sub_of_notMem hx) with h' | h'
    · rw [hθ0 x (by linarith), curlTwistAngle_of_le_neg_two hE hEW h']
      exact angleField_of_sin_eq_zero _ (by simp) (by simp)
    · rw [hθ1 x (by linarith), curlTwistAngle_of_le hE hEW (by linarith)]
      have e : (1 - u) * (2 * π) + u * (2 * π) = 2 * π := by ring
      rw [e]
      exact angleField_of_sin_eq_zero _ sin_two_pi cos_two_pi
  · have hνu : (1 - u) * ν + u ≠ 0 := by
      rcases eq_or_lt_of_le hu.2 with h1 | h1
      · rw [h1]
        norm_num
      · have := mul_pos (sub_pos.2 h1) hν
        linarith [hu.1]
    refine linearIndependent_pair_of_apply_zero ?_ rfl (angleField_ne_zero hνu _)
    simp [unfoldVel]

/-- **Second family.**  On the straight core with the heights of a curl whose loop hangs below
the axis, the field of the band turned by the angle `Skein.KRel.curlTwistAngle` is replaced, along
a segment, by the field of the curl of angle `Skein.KRel.curlTiltAngle`. -/
theorem IsCurl.isFramedFamily_mix (h : IsCurl X Y Z sE sW ρ) (hη : ∀ s, |Z s| ≤ η)
    (hηH : η < H) (hYE : deriv Y sE < 0) (hYW : 0 < deriv Y sW) (z₀ d : ℝ) :
    IsFramedFamily (d - 2) (d + 2) z₀ H (fun _ x => unfoldCore X Y Z z₀ d 0 1 x)
      (fun u x => (1 - u) • angleField 1 (curlTwistAngle sE sW (x - d)) +
        u • curlField X Y (curlTiltAngle sE sW (x - d)) (x - d))
      (fun _ x => unfoldVel X Y Z d 0 1 x) := by
  obtain ⟨hE, hEW, hW⟩ := h.lt_and_lt_and_lt
  have hsd : ContDiff ℝ ∞ fun w : ℝ × ℝ => w.2 - d := _root_.contDiff_snd.sub contDiff_const
  refine ⟨contDiff_unfoldCore h.contDiff_fst h.contDiff_snd h.contDiff_height z₀ d
    contDiff_const contDiff_const, ?_, fun u x => hasDerivAt_unfoldCore h.contDiff_fst
    h.contDiff_snd h.contDiff_height z₀ d 0 1 x, fun u x hx => h.unfoldCore_of_notMem z₀ d 0 1 hx,
    fun u x hx => ?_, fun u hu x => ?_, fun u _ => injective_unfoldCore_zero X Y Z z₀ d 1,
    fun u hu x hx => h.unfoldCore_mem_box hη hηH z₀ d ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ hx⟩
  · exact ((contDiff_const.sub _root_.contDiff_fst).smul (ContDiff.angleField contDiff_const
      ((contDiff_curlTwistAngle sE sW).comp hsd))).add (_root_.contDiff_fst.smul
        (ContDiff.curlField h.contDiff_fst h.contDiff_snd ((contDiff_curlTiltAngle sE sW).comp hsd)
          hsd))
  · have h2 := two_le_abs_sub_of_notMem hx
    rw [curlTiltAngle_of_two_le_abs hE hW h2, curlField_zero]
    have hβ : angleField 1 (curlTwistAngle sE sW (x - d)) = EuclideanSpace.single 2 1 := by
      rcases le_abs'.1 h2 with h' | h'
      · rw [curlTwistAngle_of_le_neg_two hE hEW h']
        exact angleField_of_sin_eq_zero _ (by simp) (by simp)
      · rw [curlTwistAngle_of_le hE hEW (by linarith)]
        exact angleField_of_sin_eq_zero _ sin_two_pi cos_two_pi
    rw [hβ, ← add_smul]
    simp
  · -- modulo the velocity `(1, 0, Z')` the field is the vector of `straight_mix_ne_zero`
    set v : EuclideanSpace ℝ (Fin 3) := unfoldVel X Y Z d 0 1 x with hv
    set G : EuclideanSpace ℝ (Fin 3) := (1 - u) • angleField 1 (curlTwistAngle sE sW (x - d)) +
      u • curlField X Y (curlTiltAngle sE sW (x - d)) (x - d) with hG
    have hv0 : v 0 = 1 := by simp [hv, unfoldVel]
    have hv1 : v 1 = 0 := by simp [hv, unfoldVel]
    have hv2 : v 2 = deriv Z (x - d) := by simp [hv, unfoldVel]
    have hG0 : G 0 = -(u * (sin (curlTiltAngle sE sW (x - d)) * deriv Y (x - d))) := by
      simp [hG, angleField, curlField]
    have hG1 : G 1 = (1 - u) * sin (curlTwistAngle sE sW (x - d)) +
        u * (sin (curlTiltAngle sE sW (x - d)) * deriv X (x - d)) := by
      simp [hG, angleField, curlField]
    have hG2 : G 2 = (1 - u) * cos (curlTwistAngle sE sW (x - d)) +
        u * cos (curlTiltAngle sE sW (x - d)) := by
      simp [hG, angleField, curlField]
    have hb0 : (G - G 0 • v) 0 = 0 := by
      simp [hv0]
    have hbne : G - G 0 • v ≠ 0 := by
      intro hzero
      have e1 : (G - G 0 • v) 1 = 0 := by rw [hzero]; rfl
      have e2 : (G - G 0 • v) 2 = 0 := by rw [hzero]; rfl
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hv1, hv2, mul_zero, sub_zero]
        at e1 e2
      rcases h.straight_mix_ne_zero hYE hYW (ϖ := curlTiltAngle sE sW) (β := curlTwistAngle sE sW)
        (curlTiltAngle_mem_Icc sE sW) (fun s hs => curlTiltAngle_of_mem_Icc hE hW hs)
        (fun s hs => curlTwistAngle_mem_Ico hE hEW hs) (curlTwistAngle_fst hE)
        (fun s hs => curlTwistAngle_mem_Ioo hE hs) (fun s hs => curlTwistAngle_of_le hE hEW hs)
        hu (x - d) with h' | h'
      · exact h' (by rw [← hG1]; exact e1)
      · apply h'
        rw [hG0, hG2] at e2
        linarith
    have hlin := linearIndependent_pair_add_smul
      (linearIndependent_pair_of_apply_zero (v := v) (by rw [hv0]; exact one_ne_zero) hb0 hbne)
      (G 0)
    rwa [sub_add_cancel] at hlin

/-- **Third family.**  The straight core with the heights of a curl is unfolded into the curl
along a segment; the field is the field of the curl of angle `Skein.KRel.curlTiltAngle`. -/
theorem IsCurl.isFramedFamily_unfold (h : IsCurl X Y Z sE sW ρ) (hη : ∀ s, |Z s| ≤ η)
    (hηH : η < H) (hZ : ∀ s ∈ Icc sE sW, 0 < deriv Z s) (z₀ d : ℝ) :
    IsFramedFamily (d - 2) (d + 2) z₀ H (fun u x => unfoldCore X Y Z z₀ d u 1 x)
      (fun _ x => curlField X Y (curlTiltAngle sE sW (x - d)) (x - d))
      (fun u x => unfoldVel X Y Z d u 1 x) := by
  obtain ⟨hE, hEW, hW⟩ := h.lt_and_lt_and_lt
  have hsd : ContDiff ℝ ∞ fun w : ℝ × ℝ => w.2 - d := _root_.contDiff_snd.sub contDiff_const
  refine ⟨contDiff_unfoldCore h.contDiff_fst h.contDiff_snd h.contDiff_height z₀ d
    _root_.contDiff_fst contDiff_const, ContDiff.curlField h.contDiff_fst h.contDiff_snd
    ((contDiff_curlTiltAngle sE sW).comp hsd) hsd, fun u x => hasDerivAt_unfoldCore h.contDiff_fst
    h.contDiff_snd h.contDiff_height z₀ d u 1 x, fun u x hx => h.unfoldCore_of_notMem z₀ d u 1 hx,
    fun u x hx => ?_, fun u hu x => ?_, fun u hu => h.injective_unfoldCore z₀ d hu,
    fun u hu x hx => h.unfoldCore_mem_box hη hηH z₀ d hu ⟨zero_le_one, le_rfl⟩ hx⟩
  · rw [curlTiltAngle_of_two_le_abs hE hW (two_le_abs_sub_of_notMem hx), curlField_zero]
  · have := h.linearIndependent_unfold hZ (ϖ := curlTiltAngle sE sW)
      (fun s hs => curlTiltAngle_of_mem_Icc hE hW hs) hu (x - d)
    simpa [unfoldVel, curlField] using this

/-- **Fourth family.**  On the curl the angle of the field of the curl is scaled down to `0`:
the field becomes vertical. -/
theorem IsCurl.isFramedFamily_turn (h : IsCurl X Y Z sE sW ρ) (hη : ∀ s, |Z s| ≤ η)
    (hηH : η < H) (z₀ d : ℝ) :
    IsFramedFamily (d - 2) (d + 2) z₀ H (fun _ x => unfoldCore X Y Z z₀ d 1 1 x)
      (fun u x => curlField X Y ((1 - u) * curlTiltAngle sE sW (x - d)) (x - d))
      (fun _ x => unfoldVel X Y Z d 1 1 x) := by
  obtain ⟨hE, hEW, hW⟩ := h.lt_and_lt_and_lt
  have hsd : ContDiff ℝ ∞ fun w : ℝ × ℝ => w.2 - d := _root_.contDiff_snd.sub contDiff_const
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨contDiff_unfoldCore h.contDiff_fst h.contDiff_snd h.contDiff_height z₀ d
    contDiff_const contDiff_const, ContDiff.curlField h.contDiff_fst h.contDiff_snd
    ((contDiff_const.sub _root_.contDiff_fst).mul ((contDiff_curlTiltAngle sE sW).comp hsd)) hsd,
    fun u x => hasDerivAt_unfoldCore h.contDiff_fst h.contDiff_snd h.contDiff_height z₀ d 1 1 x,
    fun u x hx => h.unfoldCore_of_notMem z₀ d 1 1 hx, fun u x hx => ?_, fun u hu x => ?_,
    fun u _ => h.injective_unfoldCore z₀ d h11,
    fun u hu x hx => h.unfoldCore_mem_box hη hηH z₀ d h11 h11 hx⟩
  · rw [curlTiltAngle_of_two_le_abs hE hW (two_le_abs_sub_of_notMem hx), mul_zero, curlField_zero]
  · have := h.linearIndependent_turn ((1 - u) * curlTiltAngle sE sW (x - d)) (x - d)
    simpa [unfoldVel, curlField] using this

end Skein.KRel
