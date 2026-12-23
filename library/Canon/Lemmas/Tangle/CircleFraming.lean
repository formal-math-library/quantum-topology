/-
Framings of the closed components of a fixed tangle: two framings of a closed component are
joined by a deformation through framings if and only if they have the same self-linking number.
-/
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Knot.FrameTwist
import Canon.Lemmas.Analysis.GaussLinking.Symmetry

/-!
# Framings of a closed component of a fixed tangle

A framing of a closed curve is a field of vectors of the same period that is nowhere tangent to
the curve.  In the frame made of the velocity `γ'`, a first framing `ν` and the cross product
`γ' × ν`, a second framing has two coordinates that do not vanish together; the complex number
they form winds `k` times around the origin over a period, and the second framing is a
deformation of the first one turned by `k` full turns.  The number `k` is the difference of the
self-linking numbers, because every full turn adds `1` to the self-linking number.  This is the
analogue for closed components of the classification of the framings of the arcs in
`Canon.Lemmas.Tangle.FramingClass`.

* `TangleB.Curve.exists_periodic_frame_homotopy`: a periodic field along a closed curve is
  deformed, through periodic fields that are nowhere tangent, to a given one turned by an integer
  number of full turns.
* `GaussLinking.exists_pos_forall_closed_tube`: a tube around a closed curve.
* `GaussLinking.exists_pos_forall_gaussLinking_turns`: `k` full turns of the field of a framed
  closed curve add `4 π k` to the Gauss linking integral with the small push-offs; each turn is
  made in a family of displaced curves that passes once through the curve, where the Gauss
  linking integral jumps.
* `FramedTangleB.exists_circleFrame_homotopy`: two framings of a tangle with the same self-linking
  number along a closed component are joined, along this component, by a deformation through
  framings.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB.Curve

open GaussLinking

/-- **Deforming a periodic field to a turned field.** Let `τ`, `v`, `M` be smooth vector fields of
period `1` along a closed curve that are linearly independent at all parameters, and let `w` be a
smooth field of period `1` that is nowhere a multiple of `τ`.  Then there are an integer `k` and a
smooth family `G s` of fields of period `1`, all nowhere a multiple of `τ`, that starts as `w` and
ends as the field `cos (2πkt) v + sin (2πkt) M`, which makes `k` turns from `v` towards `M`. -/
theorem exists_periodic_frame_homotopy {τ v M w : ℝ → ℝ × ℝ × ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M) (hw : ContDiff ℝ ∞ w)
    (hτp : Function.Periodic τ 1) (hvp : Function.Periodic v 1) (hMp : Function.Periodic M 1)
    (hwp : Function.Periodic w 1) (hD : ∀ t, det3 (τ t) (v t) (M t) ≠ 0)
    (hwτ : ∀ (t r : ℝ), w t ≠ r • τ t) :
    ∃ (k : ℤ) (G : ℝ → ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) ∧
      (∀ s, Function.Periodic (G s) 1) ∧ (∀ t, G 0 t = w t) ∧
      (∀ t, G 1 t =
        Real.cos (2 * Real.pi * k * t) • v t + Real.sin (2 * Real.pi * k * t) • M t) ∧
      ∀ (s t r : ℝ), G s t ≠ r • τ t := by
  set A : ℝ → ℝ := fun t => det3 (τ t) (w t) (M t) with hA
  set B : ℝ → ℝ := fun t => det3 (τ t) (v t) (w t) with hB
  set Λ : ℝ → ℝ := fun t => det3 (w t) (v t) (M t) with hΛ
  set D : ℝ → ℝ := fun t => det3 (τ t) (v t) (M t) with hDdef
  have hAs : ContDiff ℝ ∞ A := contDiff_det3 hτ hw hM
  have hBs : ContDiff ℝ ∞ B := contDiff_det3 hτ hv hw
  have hΛs : ContDiff ℝ ∞ Λ := contDiff_det3 hw hv hM
  have hDs : ContDiff ℝ ∞ D := contDiff_det3 hτ hv hM
  have hcramer : ∀ t, D t • w t = Λ t • τ t + A t • v t + B t • M t := fun t =>
    det3_smul_eq (τ t) (v t) (M t) (w t)
  have hAB : ∀ t, A t ≠ 0 ∨ B t ≠ 0 := by
    intro t
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    refine hwτ t (Λ t / D t) ?_
    have key : D t • w t = Λ t • τ t := by
      rw [hcramer t, hcon.1, hcon.2, zero_smul, zero_smul, add_zero, add_zero]
    rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ (hD t), one_smul]
  set a : ℝ → ℝ := fun t => A t / D t with ha
  set b : ℝ → ℝ := fun t => B t / D t with hb
  set l : ℝ → ℝ := fun t => Λ t / D t with hl
  have has : ContDiff ℝ ∞ a := hAs.div hDs hD
  have hbs : ContDiff ℝ ∞ b := hBs.div hDs hD
  have hls : ContDiff ℝ ∞ l := hΛs.div hDs hD
  have hap : ∀ t, a (t + 1) = a t := fun t => by
    simp only [ha, hA, hDdef, hτp t, hvp t, hMp t, hwp t]
  have hbp : ∀ t, b (t + 1) = b t := fun t => by
    simp only [hb, hB, hDdef, hτp t, hvp t, hMp t, hwp t]
  have hlp : ∀ t, l (t + 1) = l t := fun t => by
    simp only [hl, hΛ, hDdef, hτp t, hvp t, hMp t, hwp t]
  set ζ : ℝ → ℂ := fun t => (a t : ℂ) + (b t : ℂ) * Complex.I with hζ
  have hζs : ContDiff ℝ ∞ ζ :=
    (Complex.ofRealCLM.contDiff.comp has).add
      ((Complex.ofRealCLM.contDiff.comp hbs).mul contDiff_const)
  have hζre : ∀ t, (ζ t).re = a t := fun t => by simp [hζ]
  have hζim : ∀ t, (ζ t).im = b t := fun t => by simp [hζ]
  have hζ0 : ∀ t, ζ t ≠ 0 := by
    intro t hz
    have hre : a t = 0 := by rw [← hζre t, hz, Complex.zero_re]
    have him : b t = 0 := by rw [← hζim t, hz, Complex.zero_im]
    rcases hAB t with h | h
    · exact h ((div_eq_zero_iff.1 hre).resolve_right (hD t))
    · exact h ((div_eq_zero_iff.1 him).resolve_right (hD t))
  have hζp : ∀ t, ζ (t + 1) = ζ t := fun t => by simp only [hζ, hap t, hbp t]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨k, g, hgs, hgp, hgz⟩ := Knot.exists_periodic_log
    (a := fun s : ℝ => ζ (s / (2 * Real.pi))) (hζs.comp (contDiff_id.div_const _))
    (fun s => hζ0 _) (fun s => by
      have e : (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := by field_simp
      simp only [e, hζp])
  have hgz' : ∀ t, ζ t = Complex.exp (g (2 * Real.pi * t)) *
      Complex.exp (((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I) := by
    intro t
    have h := hgz (2 * Real.pi * t)
    simp only [mul_div_cancel_left₀ t hpi] at h
    rw [h]
    congr 2
    push_cast
    ring
  set E : ℝ → ℝ → ℂ := fun s t => Complex.exp ((1 - (s : ℂ)) * g (2 * Real.pi * t) +
    ((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I) with hE
  have hEne : ∀ s t, (E s t).re ≠ 0 ∨ (E s t).im ≠ 0 := by
    intro s t
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact Complex.exp_ne_zero _ (Complex.ext hcon.1 hcon.2)
  have hEs : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2 := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((2 * Real.pi * k * p.2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
    exact Complex.contDiff_exp.comp (((contDiff_const.sub hs).mul
      (hgs.comp (contDiff_const.mul contDiff_snd))).add (hθ.mul contDiff_const))
  have hEp : ∀ s t, E s (t + 1) = E s t := by
    intro s t
    have e1 : g (2 * Real.pi * (t + 1)) = g (2 * Real.pi * t) := by
      rw [mul_add, mul_one, hgp]
    have e2 : ((2 * Real.pi * k * (t + 1) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    simp only [hE]
    rw [e1, e2, ← add_assoc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨k, fun s t => ((1 - s) * l t) • τ t + (E s t).re • v t + (E s t).im • M t,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((contDiff_const.sub contDiff_fst).mul (hls.comp contDiff_snd)).smul
      (hτ.comp contDiff_snd)).add ((Complex.reCLM.contDiff.comp hEs).smul
        (hv.comp contDiff_snd))).add ((Complex.imCLM.contDiff.comp hEs).smul
          (hM.comp contDiff_snd))
  · intro s t
    show ((1 - s) * l (t + 1)) • τ (t + 1) + (E s (t + 1)).re • v (t + 1) +
      (E s (t + 1)).im • M (t + 1) = _
    rw [hEp, hlp, hτp t, hvp t, hMp t]
  · intro t
    have hE0 : E 0 t = ζ t := by
      simp only [hE, Complex.ofReal_zero, sub_zero, one_mul]
      rw [hgz' t, Complex.exp_add]
    have hDt := hD t
    show ((1 - 0) * l t) • τ t + (E 0 t).re • v t + (E 0 t).im • M t = w t
    rw [hE0, hζre, hζim]
    simp only [ha, hb, hl, sub_zero, one_mul]
    have e : w t = (D t)⁻¹ • (D t • w t) := by
      rw [smul_smul, inv_mul_cancel₀ hDt, one_smul]
    rw [e, hcramer t, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    simp only [div_eq_inv_mul]
  · intro t
    have hE1 : E 1 t = Complex.exp (((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I) := by
      simp only [hE, Complex.ofReal_one, sub_self, zero_mul, zero_add]
    show ((1 - 1) * l t) • τ t + (E 1 t).re • v t + (E 1 t).im • M t = _
    rw [hE1, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_self, zero_mul,
      zero_smul, zero_add]
  · intro s t r
    exact combo_ne_smul (hD t) (hEne s t) _ r

end TangleB.Curve

namespace GaussLinking

/-- **A tube around a closed curve.** Let `γ` be a closed curve of period `1`, injective on a
period, and `v`, `M` fields of period `1` along it such that the velocity of `γ`, `v` and `M`
are linearly independent at all parameters.  Then the points `γ t + x v t + y M t` with `(x, y)`
in a small disc around the origin do not lie on the curve, except for `x = y = 0`. -/
theorem exists_pos_forall_closed_tube {γ v M : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ 2 γ)
    (hv : Continuous v) (hM : Continuous M) (hγp : Function.Periodic γ 1)
    (hvp : Function.Periodic v 1) (hMp : Function.Periodic M 1)
    (hinj : ∀ t t', γ t = γ t' → ∃ n : ℤ, t' - t = n)
    (hD : ∀ t, det3 (deriv γ t) (v t) (M t) ≠ 0) :
    ∃ ε₀ > 0, ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ ε₀ ^ 2 → ∀ t t',
      γ t + x • v t + y • M t = γ t' → x = 0 ∧ y = 0 := by
  have hpi := Real.pi_pos
  obtain ⟨ε₀, hε₀, h⟩ := FramedTangleB.exists_forall_pushOff_ne (γ := fun _ => γ)
    (ν := fun u t => Real.cos (Real.pi * u) • v t + Real.sin (Real.pi * u) • M t)
    (a := -1) (b := 1) (hγ.comp contDiff_snd) (by fun_prop) (fun _ => hγp)
    (fun u t => by simp only [hvp t, hMp t])
    (fun _ _ t h0 => hD t (by simp [h0, det3]))
    (fun _ _ => hinj)
    (fun u _ t r => by
      have hcs : Real.cos (Real.pi * u) ≠ 0 ∨ Real.sin (Real.pi * u) ≠ 0 := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        have := Real.sin_sq_add_cos_sq (Real.pi * u)
        rw [hcon.1, hcon.2] at this
        norm_num at this
      have := TangleB.Curve.combo_ne_smul (hD t) hcs 0 r
      simpa using this)
  refine ⟨ε₀, hε₀, fun x y hxy t t' heq => ?_⟩
  by_contra hcon
  set z : ℂ := ⟨x, y⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h0
    apply hcon
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    exact ⟨h1, h2⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hr2 : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hrle : ‖z‖ ≤ ε₀ := by
    refine (pow_le_pow_iff_left₀ hr.le hε₀.le two_ne_zero).1 ?_
    rw [hr2]
    exact hxy
  have hu : Complex.arg z / Real.pi ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ hpi]
      linarith [Complex.neg_pi_lt_arg z]
    · rw [div_le_iff₀ hpi]
      linarith [Complex.arg_le_pi z]
  refine h _ hu ‖z‖ ⟨hr, hrle⟩ t t' ?_
  have e1 : Real.pi * (Complex.arg z / Real.pi) = Complex.arg z := by field_simp
  have hx : ‖z‖ * Real.cos (Complex.arg z) = x := Complex.norm_mul_cos_arg z
  have hy : ‖z‖ * Real.sin (Complex.arg z) = y := Complex.norm_mul_sin_arg z
  simp only [e1]
  rw [← heq, smul_add, smul_smul, smul_smul, hx, hy, add_assoc]

/-- The cosine and the sine of a multiple of a full turn, in either sense, have period `1`. -/
theorem cos_sin_turn_sub_int {e : ℝ} (he : e = 1 ∨ e = -1) (t : ℝ) (n : ℤ) :
    Real.cos (2 * Real.pi * e * (t - n)) = Real.cos (2 * Real.pi * e * t) ∧
      Real.sin (2 * Real.pi * e * (t - n)) = Real.sin (2 * Real.pi * e * t) := by
  rcases he with rfl | rfl
  · rw [show 2 * Real.pi * 1 * (t - n) = 2 * Real.pi * 1 * t - n * (2 * Real.pi) by ring]
    exact ⟨Real.cos_sub_int_mul_two_pi _ _, Real.sin_sub_int_mul_two_pi _ _⟩
  · rw [show 2 * Real.pi * (-1) * (t - n) = 2 * Real.pi * (-1) * t + n * (2 * Real.pi) by ring]
    exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

/-- The circle of radius `u` around the point `(1 - u, 0)`, run in either sense from the point
`(1, 0)` with period `1`, passes through the origin only for `u = 1/2`, and then at the
parameters `1/2 + n`. -/
theorem eq_one_half_of_turn_eq_zero_of_real {e : ℝ} (he : e = 1 ∨ e = -1) {u t : ℝ}
    (hx : (1 - u) + u * Real.cos (2 * Real.pi * e * t) = 0)
    (hy : u * Real.sin (2 * Real.pi * e * t) = 0) : u = 1 / 2 ∧ ∃ n : ℤ, t = 1 / 2 + n := by
  obtain ⟨hc, hs⟩ := cos_sin_turn_sub_int he t ⌊t⌋
  rw [← hc] at hx
  rw [← hs] at hy
  have hp : t - ⌊t⌋ ∈ Icc (0 : ℝ) 1 := by
    rw [Int.self_sub_floor]
    exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  obtain ⟨hu, hp2⟩ := eq_one_half_of_turn_eq_zero he hp hx hy
  exact ⟨hu, ⌊t⌋, by linarith⟩

/-- **One more turn of the field of a closed curve.** Let `γ` be a closed curve of period `1`,
injective on a period, with a field `v` and a second field `M` along it, both of period `1`, such
that the velocity of `γ`, `v` and `M` form a positively oriented basis at all parameters, all
twice continuously differentiable.  Turning the field once more around the curve, from `v`
towards `M` for `e = 1` and from `v` towards `-M` for `e = -1`, changes the Gauss linking
integral of the curve with its small push-offs by `4 π e`: in the family of the curves
`γ + ε ((1 - u) + u cos θ) v + ε u (sin θ) M`, `θ = 2 π e t`, the displaced curve passes once
through the curve, for `u = 1/2` at the parameter `1/2`. -/
theorem exists_pos_forall_gaussLinking_turn {γ v M : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ 2 γ)
    (hv : ContDiff ℝ 2 v) (hM : ContDiff ℝ 2 M) (hγp : Function.Periodic γ 1)
    (hvp : Function.Periodic v 1) (hMp : Function.Periodic M 1)
    (hinj : ∀ t t', γ t = γ t' → ∃ n : ℤ, t' - t = n)
    (hD : ∀ t, 0 < det3 (deriv γ t) (v t) (M t)) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀,
      gaussLinking 1 γ (fun t => γ t + ε • (Real.cos (2 * Real.pi * e * t) • v t +
        Real.sin (2 * Real.pi * e * t) • M t)) =
      gaussLinking 1 γ (fun t => γ t + ε • v t) + 4 * Real.pi * e := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hM1 : ContDiff ℝ 1 M := hM.of_le (by norm_num)
  obtain ⟨ε₀, hε₀, htube⟩ := exists_pos_forall_closed_tube hγ hv.continuous hM.continuous hγp
    hvp hMp hinj fun t => (hD t).ne'
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨hch, hsh⟩ := cos_sin_half_turn he
  set x : ℝ → ℝ → ℝ := fun u t => ε * ((1 - u) + u * Real.cos (2 * Real.pi * e * t)) with hx
  set y : ℝ → ℝ → ℝ := fun u t => ε * (u * Real.sin (2 * Real.pi * e * t)) with hy
  set G : ℝ → ℝ → ℝ × ℝ × ℝ := fun u t => γ t + x u t • v t + y u t • M t with hG
  -- the coefficients stay in the disc of the tube
  have hbound : ∀ u ∈ Icc (0:ℝ) 1, ∀ t, x u t ^ 2 + y u t ^ 2 ≤ ε₀ ^ 2 := by
    intro u hu t
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * e * t)
    have hc1 := Real.cos_le_one (2 * Real.pi * e * t)
    have e1 : x u t ^ 2 + y u t ^ 2 = ε ^ 2 * (1 - 2 * (u * (1 - u)) *
        (1 - Real.cos (2 * Real.pi * e * t))) := by
      have e2 : x u t ^ 2 + y u t ^ 2 = ε ^ 2 * ((1 - u) ^ 2 +
          2 * (u * (1 - u)) * Real.cos (2 * Real.pi * e * t) +
          u ^ 2 * (Real.sin (2 * Real.pi * e * t) ^ 2 + Real.cos (2 * Real.pi * e * t) ^ 2)) := by
        simp only [hx, hy]
        ring
      rw [e2, hcs]
      ring
    have h1 : 0 ≤ 2 * (u * (1 - u)) * (1 - Real.cos (2 * Real.pi * e * t)) :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hu.1 (by linarith [hu.2]))) (by linarith)
    have h2 : ε ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ hε.1.le hε.2 2
    rw [e1]
    nlinarith [sq_nonneg ε]
  -- common zeros of the coefficients
  have hzero : ∀ u t : ℝ, x u t = 0 → y u t = 0 → u = 1 / 2 ∧ ∃ n : ℤ, t = 1 / 2 + n := by
    intro u t hx0 hy0
    simp only [hx] at hx0
    simp only [hy] at hy0
    exact eq_one_half_of_turn_eq_zero_of_real he ((mul_eq_zero.1 hx0).resolve_left hε.1.ne')
      ((mul_eq_zero.1 hy0).resolve_left hε.1.ne')
  -- the displaced curves meet the curve only at the double point
  have hmeet : ∀ u ∈ Icc (0:ℝ) 1, ∀ s t, G u s = γ t →
      u = 1 / 2 ∧ (∃ m : ℤ, s = 1 / 2 + m) ∧ ∃ n : ℤ, t = 1 / 2 + n := by
    intro u hu s t hst
    obtain ⟨hx0, hy0⟩ := htube (x u s) (y u s) (hbound u hu s) s t hst
    obtain ⟨hu2, m, hm⟩ := hzero u s hx0 hy0
    refine ⟨hu2, ⟨m, hm⟩, ?_⟩
    have hst' : γ s = γ t := by
      rw [← hst]
      simp only [hG, hx0, hy0, zero_smul, add_zero]
    obtain ⟨n, hn⟩ := hinj s t hst'
    exact ⟨m + n, by push_cast; linarith⟩
  -- smoothness
  have hθ : ContDiff ℝ 2 (fun p : ℝ × ℝ => 2 * Real.pi * e * p.2) := contDiff_const.mul contDiff_snd
  have hG2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => G (p.1 + 1 / 2) p.2) := by
    have hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1 + 1 / 2) := contDiff_fst.add contDiff_const
    have hxs : ContDiff ℝ 2 (fun p : ℝ × ℝ => x (p.1 + 1 / 2) p.2) :=
      contDiff_const.mul ((contDiff_const.sub hu).add (hu.mul (Real.contDiff_cos.comp hθ)))
    have hys : ContDiff ℝ 2 (fun p : ℝ × ℝ => y (p.1 + 1 / 2) p.2) :=
      contDiff_const.mul (hu.mul (Real.contDiff_sin.comp hθ))
    exact ((hγ.comp contDiff_snd).add (hxs.smul (hv.comp contDiff_snd))).add
      (hys.smul (hM.comp contDiff_snd))
  have hGu : ∀ u : ℝ, ContDiff ℝ 1 (G u) := by
    intro u
    have h1 : ContDiff ℝ 2 (fun t : ℝ => G (u - 1 / 2 + 1 / 2) t) :=
      hG2.comp (contDiff_const (c := u - 1 / 2).prodMk contDiff_id)
    rw [sub_add_cancel] at h1
    exact h1.of_le (by norm_num)
  have hGp : ∀ u t, G u (t + 1) = G u t := by
    intro u t
    have h := cos_sin_turn_sub_int he t (-1)
    have e1 : t - ((-1 : ℤ) : ℝ) = t + 1 := by push_cast; ring
    rw [e1] at h
    simp only [hG, hx, hy, h.1, h.2, hγp t, hvp t, hMp t]
  -- the two families of closed curves
  set c₁ : ℝ → ℝ → ℝ × ℝ × ℝ := fun u' s => G (u' + 1 / 2) s with hc₁
  set c₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun _ t => γ t with hc₂
  have hJ1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2) := hG2
  have hJ2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2) := hγ.comp contDiff_snd
  have hx0 : x (1 / 2) (1 / 2) = 0 := by
    simp only [hx]
    rw [hch]
    ring
  have hy0 : y (1 / 2) (1 / 2) = 0 := by
    simp only [hy]
    rw [hsh]
    ring
  have e12 : (0:ℝ) + 1 / 2 = 1 / 2 := by norm_num
  have h00 : c₁ 0 (1 / 2) = c₂ 0 (1 / 2) := by
    simp only [hc₁, hc₂, e12, hG]
    rw [hx0, hy0]
    simp
  have honly : ∀ u' ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ s t, c₁ u' s = c₂ u' t →
      u' = 0 ∧ (∃ m : ℤ, s = 1 / 2 + m * 1) ∧ ∃ n : ℤ, t = 1 / 2 + n * 1 := by
    intro u' hu' s t hst
    have hu : u' + 1 / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    obtain ⟨hu0, ⟨m, hm⟩, n, hn⟩ := hmeet _ hu s t hst
    exact ⟨by linarith, ⟨m, by rw [hm]; ring⟩, n, by rw [hn]; ring⟩
  -- the velocities at the double point
  have hθd : HasDerivAt (fun t : ℝ => 2 * Real.pi * e * t) (2 * Real.pi * e) (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * Real.pi * e)
  have hcosd : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * e * t))
      (-Real.sin (2 * Real.pi * e * (1 / 2)) * (2 * Real.pi * e)) (1 / 2) :=
    (Real.hasDerivAt_cos _).comp (1 / 2) hθd
  have hsind : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * e * t))
      (Real.cos (2 * Real.pi * e * (1 / 2)) * (2 * Real.pi * e)) (1 / 2) :=
    (Real.hasDerivAt_sin _).comp (1 / 2) hθd
  have hxd : HasDerivAt (x (1 / 2))
      (ε * (1 / 2 * (-Real.sin (2 * Real.pi * e * (1 / 2)) * (2 * Real.pi * e)))) (1 / 2) :=
    ((hcosd.const_mul (1 / 2)).const_add (1 - 1 / 2)).const_mul ε
  have hyd : HasDerivAt (y (1 / 2))
      (ε * (1 / 2 * (Real.cos (2 * Real.pi * e * (1 / 2)) * (2 * Real.pi * e)))) (1 / 2) :=
    (hsind.const_mul (1 / 2)).const_mul ε
  have hcd : HasDerivAt γ (deriv γ (1 / 2)) (1 / 2) :=
    (hγ1.differentiable one_ne_zero _).hasDerivAt
  have hvd : HasDerivAt v (deriv v (1 / 2)) (1 / 2) :=
    (hv1.differentiable one_ne_zero _).hasDerivAt
  have hMd : HasDerivAt M (deriv M (1 / 2)) (1 / 2) :=
    (hM1.differentiable one_ne_zero _).hasDerivAt
  have hGd : HasDerivAt (G (1 / 2))
      (deriv γ (1 / 2) + (-(ε * Real.pi * e)) • M (1 / 2)) (1 / 2) := by
    have h1 := (hcd.add (hxd.smul hvd)).add (hyd.smul hMd)
    refine h1.congr_deriv ?_
    rw [hx0, hy0, hsh, hch]
    module
  have hA : deriv (c₁ 0) (1 / 2) = deriv γ (1 / 2) + (-(ε * Real.pi * e)) • M (1 / 2) := by
    have e1 : c₁ 0 = G (1 / 2) := by
      simp only [hc₁, e12]
    rw [e1]
    exact hGd.deriv
  have hB : deriv (c₂ 0) (1 / 2) = deriv γ (1 / 2) := rfl
  have hW : deriv (fun u' => c₁ u' (1 / 2)) 0 = (-(2 * ε)) • v (1 / 2) := by
    have e1 : (fun u' => c₁ u' (1 / 2)) =
        fun u' : ℝ => γ (1 / 2) + (-(2 * ε) * u') • v (1 / 2) := by
      funext u'
      simp only [hc₁, hG, hx, hy]
      rw [hch, hsh]
      simp only [mul_zero, zero_smul, add_zero]
      module
    rw [e1]
    have h1 : HasDerivAt (fun u' : ℝ => -(2 * ε) * u') (-(2 * ε)) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul (-(2 * ε))
    exact ((h1.smul_const (v (1 / 2))).const_add _).deriv
  have hW2 : deriv (fun u' : ℝ => c₂ u' (1 / 2)) 0 = 0 := by
    simp [hc₂]
  have hdet : det3 (deriv (c₁ 0) (1 / 2)) (deriv (c₂ 0) (1 / 2))
      (deriv (fun u' => c₁ u' (1 / 2)) 0 - deriv (fun u' => c₂ u' (1 / 2)) 0) =
      (2 * ε ^ 2 * Real.pi * e) * det3 (deriv γ (1 / 2)) (v (1 / 2)) (M (1 / 2)) := by
    rw [hA, hB, hW, hW2]
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, smul_eq_mul]
    ring
  have hD0 := hD (1 / 2)
  have hsign : Real.sign (det3 (deriv (c₁ 0) (1 / 2)) (deriv (c₂ 0) (1 / 2))
      (deriv (fun u' => c₁ u' (1 / 2)) 0 - deriv (fun u' => c₂ u' (1 / 2)) 0)) = e := by
    rw [hdet]
    have hpos : 0 < (2 * ε ^ 2 * Real.pi) *
        det3 (deriv γ (1 / 2)) (v (1 / 2)) (M (1 / 2)) := by
      have := hε.1
      positivity
    rcases he with rfl | rfl
    · refine Real.sign_of_pos ?_
      rw [mul_one]
      exact hpos
    · refine Real.sign_of_neg ?_
      nlinarith
  have key := gaussLinking_jump (c₁ := c₁) (c₂ := c₂) (T := 1) (a := -(1 / 2)) (b := 1 / 2)
    (s₀ := 1 / 2) (t₀ := 1 / 2) one_pos (by norm_num) (by norm_num) hJ1 hJ2
    (fun u' s => hGp _ s) (fun u' t => hγp t) h00 honly (by
      rw [hdet]
      have := hε.1
      have : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
      positivity)
  rw [hsign] at key
  have k1 : c₁ (1 / 2) = G 1 := by
    simp only [hc₁]
    norm_num
  have k0 : c₁ (-(1 / 2)) = G 0 := by
    simp only [hc₁]
    norm_num
  have e1 : G 1 = fun t => γ t + ε • (Real.cos (2 * Real.pi * e * t) • v t +
      Real.sin (2 * Real.pi * e * t) • M t) := by
    funext t
    simp only [hG, hx, hy]
    module
  have e0 : G 0 = fun t => γ t + ε • v t := by
    funext t
    simp only [hG, hx, hy]
    module
  -- the Gauss linking integral is symmetric
  have hne : ∀ u ∈ Icc (0:ℝ) 1, u ≠ 1 / 2 → ∀ s t, γ s ≠ G u t := fun u hu hu2 s t h =>
    hu2 (hmeet u hu t s h.symm).1
  have l1 : gaussLinking 1 γ (G 1) = gaussLinking 1 (G 1) γ :=
    gaussLinking_symm zero_le_one hγ1 (hGu 1) (hne 1 ⟨zero_le_one, le_rfl⟩ (by norm_num))
  have l0 : gaussLinking 1 γ (G 0) = gaussLinking 1 (G 0) γ :=
    gaussLinking_symm zero_le_one hγ1 (hGu 0) (hne 0 ⟨le_rfl, zero_le_one⟩ (by norm_num))
  rw [k1, k0] at key
  rw [← e1, ← e0, l1, l0]
  linarith

/-- **Full turns of the field of a closed curve.** Let `γ` be a closed curve of period `1`,
injective on a period, with a field `v` and a second field `M` along it, both of period `1`, such
that the velocity of `γ`, `v` and `M` form a positively oriented basis at all parameters, all
twice continuously differentiable.  Turning the field by `k` full turns around the curve, from
`v` towards `M`, adds `4 π k` to the Gauss linking integral of the curve with its small
push-offs. -/
theorem exists_pos_forall_gaussLinking_turns {γ v M : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ 2 γ)
    (hv : ContDiff ℝ 2 v) (hM : ContDiff ℝ 2 M) (hγp : Function.Periodic γ 1)
    (hvp : Function.Periodic v 1) (hMp : Function.Periodic M 1)
    (hinj : ∀ t t', γ t = γ t' → ∃ n : ℤ, t' - t = n)
    (hD : ∀ t, 0 < det3 (deriv γ t) (v t) (M t)) (k : ℤ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀,
      gaussLinking 1 γ (fun t => γ t + ε • (Real.cos (2 * Real.pi * k * t) • v t +
        Real.sin (2 * Real.pi * k * t) • M t)) =
      gaussLinking 1 γ (fun t => γ t + ε • v t) + 4 * Real.pi * k := by
  have hθ : ∀ k : ℤ, ContDiff ℝ 2 (fun t : ℝ => 2 * Real.pi * k * t) := fun k =>
    contDiff_const.mul contDiff_id
  have hper : ∀ (k : ℤ) (t : ℝ),
      Real.cos (2 * Real.pi * k * (t + 1)) = Real.cos (2 * Real.pi * k * t) ∧
      Real.sin (2 * Real.pi * k * (t + 1)) = Real.sin (2 * Real.pi * k * t) := by
    intro k t
    rw [show 2 * Real.pi * k * (t + 1) = 2 * Real.pi * k * t + k * (2 * Real.pi) by ring]
    exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩
  have step : ∀ (k e : ℤ), e = 1 ∨ e = -1 →
      (∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀,
        gaussLinking 1 γ (fun t => γ t + ε • (Real.cos (2 * Real.pi * k * t) • v t +
          Real.sin (2 * Real.pi * k * t) • M t)) =
        gaussLinking 1 γ (fun t => γ t + ε • v t) + 4 * Real.pi * k) →
      ∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀,
        gaussLinking 1 γ (fun t => γ t + ε • (Real.cos (2 * Real.pi * (k + e : ℤ) * t) • v t +
          Real.sin (2 * Real.pi * (k + e : ℤ) * t) • M t)) =
        gaussLinking 1 γ (fun t => γ t + ε • v t) + 4 * Real.pi * (k + e : ℤ) := by
    rintro k e he ⟨ε₁, hε₁, h1⟩
    have he' : (e : ℝ) = 1 ∨ (e : ℝ) = -1 := by
      rcases he with rfl | rfl
      · left
        norm_num
      · right
        norm_num
    have hW : ContDiff ℝ 2 (fun t => Real.cos (2 * Real.pi * k * t) • v t +
        Real.sin (2 * Real.pi * k * t) • M t) :=
      ((Real.contDiff_cos.comp (hθ k)).smul hv).add ((Real.contDiff_sin.comp (hθ k)).smul hM)
    have hN : ContDiff ℝ 2 (fun t => (-Real.sin (2 * Real.pi * k * t)) • v t +
        Real.cos (2 * Real.pi * k * t) • M t) :=
      ((Real.contDiff_sin.comp (hθ k)).neg.smul hv).add ((Real.contDiff_cos.comp (hθ k)).smul hM)
    have hDk : ∀ t, 0 < det3 (deriv γ t)
        (Real.cos (2 * Real.pi * k * t) • v t + Real.sin (2 * Real.pi * k * t) • M t)
        ((-Real.sin (2 * Real.pi * k * t)) • v t + Real.cos (2 * Real.pi * k * t) • M t) := by
      intro t
      have e1 : det3 (deriv γ t)
          (Real.cos (2 * Real.pi * k * t) • v t + Real.sin (2 * Real.pi * k * t) • M t)
          ((-Real.sin (2 * Real.pi * k * t)) • v t + Real.cos (2 * Real.pi * k * t) • M t) =
          (Real.sin (2 * Real.pi * k * t) ^ 2 + Real.cos (2 * Real.pi * k * t) ^ 2) *
            det3 (deriv γ t) (v t) (M t) := by
        simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [e1, Real.sin_sq_add_cos_sq, one_mul]
      exact hD t
    obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_forall_gaussLinking_turn hγ hW hN hγp
      (fun t => by simp only [(hper k t).1, (hper k t).2, hvp t, hMp t])
      (fun t => by simp only [(hper k t).1, (hper k t).2, hvp t, hMp t]) hinj hDk he'
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => ?_⟩
    have h1' := h1 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have h2' := h2 ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
    have efun : (fun t => γ t + ε • (Real.cos (2 * Real.pi * (k + e : ℤ) * t) • v t +
        Real.sin (2 * Real.pi * (k + e : ℤ) * t) • M t)) =
        fun t => γ t + ε • (Real.cos (2 * Real.pi * e * t) •
          (Real.cos (2 * Real.pi * k * t) • v t + Real.sin (2 * Real.pi * k * t) • M t) +
          Real.sin (2 * Real.pi * e * t) • ((-Real.sin (2 * Real.pi * k * t)) • v t +
            Real.cos (2 * Real.pi * k * t) • M t)) := by
      funext t
      have ea : 2 * Real.pi * ((k + e : ℤ) : ℝ) * t =
          2 * Real.pi * k * t + 2 * Real.pi * e * t := by
        push_cast
        ring
      rw [ea, Real.cos_add, Real.sin_add]
      module
    rw [efun, h2', h1']
    push_cast
    ring
  induction k using Int.induction_on with
  | zero =>
    refine ⟨1, one_pos, fun ε _ => ?_⟩
    have e0 : (fun t => γ t + ε • (Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * t) • v t +
        Real.sin (2 * Real.pi * ((0 : ℤ) : ℝ) * t) • M t)) = fun t => γ t + ε • v t := by
      funext t
      simp
    rw [e0]
    simp
  | succ i ih => exact step i 1 (Or.inl rfl) ih
  | pred i ih => exact step (-i) (-1) (Or.inr rfl) ih

end GaussLinking

namespace TangleB

variable {a c : ℕ}

/-- The velocity of a closed component of a tangle has period `1`. -/
theorem deriv_circle_periodic (T : TangleB a c) (j : Fin c) :
    Function.Periodic (deriv (T.circle j)) 1 := by
  intro t
  have e : T.circle j = fun t => T.circle j (t + 1) :=
    funext fun t => (T.circle_periodic j t).symm
  conv_rhs => rw [e]
  rw [deriv_comp_add_const]

end TangleB

namespace FramedTangleB

open GaussLinking

variable {a c : ℕ}

/-- **The self-linking number classifies the framings of a closed component.** Let `T` and `T'`
be framed tangles with the same underlying tangle whose `j`-th closed components have the same
self-linking number.  Then the framing of `T` along this component can be deformed into that of
`T'`, through smooth fields of period `1` that are nowhere tangent to the component.

The framing of `T'` is a deformation of the framing of `T` turned by a number `k` of full turns
(`TangleB.Curve.exists_periodic_frame_homotopy`); its self-linking number is that of `T`
increased by `k` (`GaussLinking.exists_pos_forall_gaussLinking_turns`), so `k = 0`. -/
theorem exists_circleFrame_homotopy {T T' : FramedTangleB a c} (h : T.toTangleB = T'.toTangleB)
    (j : Fin c) (hsl : T.selfLinking j = T'.selfLinking j) :
    ∃ G : ℝ → ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) ∧
      (∀ s, Function.Periodic (G s) 1) ∧ (∀ t, G 0 t = T.circleFrame j t) ∧
      (∀ t, G 1 t = T'.circleFrame j t) ∧
      ∀ (s t r : ℝ), G s t ≠ r • deriv (T.circle j) t := by
  have hcirc : T'.circle j = T.circle j := congrArg (fun S : TangleB a c => S.circle j) h.symm
  set γ : ℝ → ℝ × ℝ × ℝ := T.circle j with hγdef
  set τ : ℝ → ℝ × ℝ × ℝ := deriv γ with hτdef
  set v : ℝ → ℝ × ℝ × ℝ := T.circleFrame j with hvdef
  set M : ℝ → ℝ × ℝ × ℝ := fun t => TangleB.cross (τ t) (v t) with hMdef
  set w : ℝ → ℝ × ℝ × ℝ := T'.circleFrame j with hwdef
  have hγ : ContDiff ℝ ∞ γ := T.circle_contDiff j
  have hτ : ContDiff ℝ ∞ τ := (contDiff_infty_iff_deriv.1 hγ).2
  have hv : ContDiff ℝ ∞ v := T.circleFrame_contDiff j
  have hM : ContDiff ℝ ∞ M := TangleB.Curve.contDiff_cross_comp hτ hv
  have hw : ContDiff ℝ ∞ w := T'.circleFrame_contDiff j
  have hγp : Function.Periodic γ 1 := T.circle_periodic j
  have hτp : Function.Periodic τ 1 := T.toTangleB.deriv_circle_periodic j
  have hvp : Function.Periodic v 1 := T.circleFrame_periodic j
  have hMp : Function.Periodic M 1 := fun t => by simp only [hMdef, hτp t, hvp t]
  have hwp : Function.Periodic w 1 := T'.circleFrame_periodic j
  have hτ0 : ∀ t, τ t ≠ 0 := T.circle_deriv_ne_zero j
  have hD : ∀ t, 0 < det3 (τ t) (v t) (M t) := fun t =>
    TangleB.Curve.det3_cross_pos ((LinearIndependent.pair_iff' (hτ0 t)).2 fun r hr =>
      T.circleFrame_not_tangent j t r hr.symm)
  have hinj : ∀ t t', γ t = γ t' → ∃ n : ℤ, t' - t = n := fun t t' e => by
    obtain ⟨n, hn⟩ := (T.circle_eq_imp e).2
    exact ⟨-n, by push_cast; linarith⟩
  obtain ⟨k, G₀, hG₀, hG₀p, hG₀0, hG₀1, hG₀nt⟩ :=
    TangleB.Curve.exists_periodic_frame_homotopy hτ hv hM hw hτp hvp hMp hwp
      (fun t => (hD t).ne') (fun t r => by
        have := T'.circleFrame_not_tangent j t r
        rwa [hcirc] at this)
  -- the number of turns is the difference of the self-linking numbers
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_gaussLinking_pushOff_eq (γ := fun _ => γ) (ν := G₀)
    (a := 0) (b := 1) ((contDiff_infty.1 hγ 2).comp contDiff_snd) (contDiff_infty.1 hG₀ 2)
    (fun _ => hγp) hG₀p (fun _ _ => hτ0) (fun _ _ => hinj) (fun u _ t r => hG₀nt u t r)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_forall_gaussLinking_turns (contDiff_infty.1 hγ 2)
    (contDiff_infty.1 hv 2) (contDiff_infty.1 hM 2) hγp hvp hMp hinj hD k
  obtain ⟨ε, hT, hT', hε⟩ := ((T.eventually_pushOffLinking_eq j).and
    ((T'.eventually_pushOffLinking_eq j).and (Ioc_mem_nhdsGT (lt_min hε₁ hε₂)))).exists
  have hεm1 : ε ∈ Ioc (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεm2 : ε ∈ Ioc (0 : ℝ) ε₂ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 := h1 ε hεm1 0 m0 1 m1
  have e2 := h2 ε hεm2
  have e0 : (fun t => γ t + ε • G₀ 0 t) = fun t => γ t + ε • w t := by
    funext t
    rw [hG₀0]
  have e3 : (fun t => γ t + ε • G₀ 1 t) = fun t => γ t + ε •
      (Real.cos (2 * Real.pi * k * t) • v t + Real.sin (2 * Real.pi * k * t) • M t) := by
    funext t
    rw [hG₀1]
  have a1 : T'.pushOffLinking j ε =
      gaussLinking 1 γ (fun t => γ t + ε • w t) / (4 * Real.pi) := by
    show gaussLinking 1 (T'.circle j) (fun t => T'.circle j t + ε • T'.circleFrame j t) /
      (4 * Real.pi) = _
    rw [hcirc]
  have a2 : T.pushOffLinking j ε =
      gaussLinking 1 γ (fun t => γ t + ε • v t) / (4 * Real.pi) := rfl
  have a3 : gaussLinking 1 γ (fun t => γ t + ε • w t) =
      gaussLinking 1 γ (fun t => γ t + ε • v t) + 4 * Real.pi * k := by
    rw [← e0, e1, e3, e2]
  have hk : (k : ℝ) = 0 := by
    have hpi := Real.pi_pos
    have a4 : T'.pushOffLinking j ε = T.pushOffLinking j ε + k := by
      rw [a1, a2, a3]
      field_simp
    rw [hT, hT', hsl] at a4
    linarith
  have hk0 : k = 0 := by exact_mod_cast hk
  have hGs : ContDiff ℝ ∞ fun p : ℝ × ℝ => G₀ (1 - p.1) p.2 :=
    hG₀.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  refine ⟨fun s t => G₀ (1 - s) t, hGs, fun s => hG₀p _, fun t => ?_, fun t => ?_,
    fun s t r => hG₀nt _ t r⟩
  · show G₀ (1 - 0) t = v t
    rw [sub_zero, hG₀1, hk0]
    simp
  · show G₀ (1 - 1) t = w t
    rw [sub_self, hG₀0]

end FramedTangleB
