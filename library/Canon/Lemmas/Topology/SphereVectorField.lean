/-
The 2-sphere has no nowhere vanishing continuous tangent vector field.
-/
import Canon.Lemmas.Manifold.FramingWinding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tangent vector fields of the 2-sphere

A continuous tangent vector field on the unit sphere of `ℝ³` vanishes somewhere.  Read in the
frame of either closed hemisphere obtained by tilting the horizontal plane, a nowhere vanishing
field gives maps `f`, `g` from the disc to `ℂ ∖ {0}` with `g = -z² conj f` on the circle, and a
logarithm of `g / conj f` on the disc contradicts the winding number two of `z²`.

## Main results

* `Complex.not_forall_circle_eq_neg_sq_mul_conj`: there are no such `f` and `g`.
* `EuclideanSpace.exists_eq_zero_of_tangent_sphere`: the hairy ball theorem in dimension two.
-/

open Metric ComplexConjugate

namespace Complex

/-- Two continuous maps of the closed disc to `ℂ ∖ {0}` never satisfy `g = -z² conj f` on the unit
circle: the loop `z²` would be null-homotopic in `ℂ ∖ {0}`. -/
theorem not_forall_circle_eq_neg_sq_mul_conj {f g : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (hf0 : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) (hg0 : ∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → g z = -z ^ 2 * conj (f z)) : False := by
  let γ : unitInterval × unitInterval → ℂ := fun x =>
    ((x.1 : ℝ) : ℂ) * exp (2 * Real.pi * I * ((x.2 : ℝ) : ℂ))
  have hγn : ∀ x, ‖γ x‖ = x.1 := fun x => by
    have h1 : ‖exp (2 * Real.pi * I * ((x.2 : ℝ) : ℂ))‖ = 1 := by
      rw [norm_exp]
      simp
    simp [γ, h1, abs_of_nonneg x.1.2.1]
  have hγ : ∀ x, γ x ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall_zero_iff, hγn]
    exact x.1.2.2
  have hγc : Continuous γ := by fun_prop
  let H : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨g (γ x) / conj (f (γ x)),
      div_ne_zero (hg0 _ (hγ x)) ((map_ne_zero (starRingEnd ℂ)).2 (hf0 _ (hγ x)))⟩,
      ((hg.comp_continuous hγc hγ).div (continuous_conj.comp (hf.comp_continuous hγc hγ))
        fun x => (map_ne_zero (starRingEnd ℂ)).2 (hf0 _ (hγ x))).subtype_mk _⟩
  have hγ0 : ∀ s, γ (0, s) = 0 := fun s => by simp [γ]
  let c : ℂ := g 0 / conj (f 0)
  have hc : c ≠ 0 :=
      div_ne_zero (hg0 0 (by simp)) ((map_ne_zero (starRingEnd ℂ)).2 (hf0 0 (by simp)))
  have H0 : ∀ s, H (0, s) = (⟨exp (log c), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := fun s =>
    Subtype.ext (by simp [H, hγ0, exp_log hc, c])
  let L := isCoveringMap_exp.liftHomotopy H (ContinuousMap.const _ (log c)) H0
  have hL : ∀ x, exp (L x) = g (γ x) / conj (f (γ x)) := fun x => congrArg Subtype.val
    (congrFun (isCoveringMap_exp.liftHomotopy_lifts H (ContinuousMap.const _ (log c)) H0) x)
  have hL0 : ∀ s, L (0, s) = log c := fun s =>
    isCoveringMap_exp.liftHomotopy_zero H (ContinuousMap.const _ (log c)) H0 s
  have hends : ∀ t, γ (t, 1) = γ (t, 0) := fun t => by simp [γ, exp_two_pi_mul_I]
  have hd : L (1, 1) - L (1, 0) = L (0, 1) - L (0, 0) := by
    refine eq_of_forall_exp_eq_one (g := fun t => L (t, 1) - L (t, 0))
      ((L.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (L.continuous.comp (continuous_id.prodMk continuous_const))) (fun t => ?_) 1 0
    rw [exp_sub, hL, hL, hends, div_self]
    exact div_ne_zero (hg0 _ (hγ _)) ((map_ne_zero (starRingEnd ℂ)).2 (hf0 _ (hγ _)))
  have he := eq_of_forall_exp_eq_one
    (g := fun s : unitInterval =>
      L (1, s) - 4 * Real.pi * I * ((s : ℝ) : ℂ) - Real.pi * I)
    ((((L.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (continuous_const.mul (continuous_ofReal.comp continuous_subtype_val))).sub continuous_const))
    (fun s => by
      have hn : ‖γ (1, s)‖ = 1 := by simpa using hγn (1, s)
      have hz : γ (1, s) = exp (2 * Real.pi * I * ((s : ℝ) : ℂ)) := by simp [γ]
      rw [exp_sub, exp_sub, hL, h _ hn, exp_pi_mul_I,
        show (4 : ℂ) * Real.pi * I * ((s : ℝ) : ℂ) =
          2 * Real.pi * I * ((s : ℝ) : ℂ) + 2 * Real.pi * I * ((s : ℝ) : ℂ) by ring,
        exp_add, ← hz]
      have h1 : γ (1, s) ≠ 0 := norm_ne_zero_iff.1 (hn ▸ one_ne_zero)
      have h2 : conj (f (γ (1, s))) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 (hf0 _ (hγ _))
      field_simp) 1 0
  rw [hL0, hL0, sub_self, sub_eq_zero] at hd
  simp only [hd, Set.Icc.coe_one, Set.Icc.coe_zero, ofReal_one, ofReal_zero, mul_one, mul_zero,
    sub_zero] at he
  exact two_pi_I_ne_zero (by linear_combination -(1 / 2 : ℂ) * he)

end Complex

namespace EuclideanSpace

open Complex

/-- A tangent vector `(a, b, c)` at the point `(x, y, e s)` of the sphere whose image in the
horizontal plane under the tilt of the hemisphere is zero, is zero. -/
theorem eq_zero_of_tilt {a b c x y s e : ℝ} (he : e ^ 2 = 1) (hs : s ^ 2 = 1 - (x ^ 2 + y ^ 2))
    (hs0 : 0 < 1 + s) (ht : x * a + y * b + e * s * c = 0) (ha : a = x * (c * e / (1 + s)))
    (hb : b = y * (c * e / (1 + s))) : a = 0 ∧ b = 0 ∧ c = 0 := by
  set k := c * e / (1 + s) with hk
  have hk' : k * (1 + s) = c * e := div_mul_cancel₀ _ hs0.ne'
  have h : k * (1 + s) = 0 := by
    linear_combination ht - x * ha - y * hb + s * hk' - k * hs
  have hk0 : k = 0 := (mul_eq_zero.1 h).resolve_right hs0.ne'
  have hce : c * e = 0 := hk'.symm.trans h
  refine ⟨by rw [ha, hk0, mul_zero], by rw [hb, hk0, mul_zero], ?_⟩
  exact (mul_eq_zero.1 hce).resolve_right fun he0 => by simp [he0] at he

/-- **The hairy ball theorem in dimension two**: a continuous vector field on the unit sphere of
`ℝ³` that is tangent to it vanishes at some point. -/
theorem exists_eq_zero_of_tangent_sphere
    {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)} (hw : Continuous w)
    (ht : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      inner ℝ (v : EuclideanSpace ℝ (Fin 3)) (w v) = 0) : ∃ v, w v = 0 := by
  classical
  by_contra hne
  simp only [not_exists] at hne
  let zs : ℂ → ℝ := fun z => √(1 - ‖z‖ ^ 2)
  let pt : ℝ → ℂ → EuclideanSpace ℝ (Fin 3) := fun e z => !₂[z.re, z.im, e * zs z]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have hzs : ∀ z ∈ closedBall (0 : ℂ) 1, zs z ^ 2 = 1 - (z.re ^ 2 + z.im ^ 2) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [← hsq]
    exact Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have hzs0 : ∀ z, 0 < 1 + zs z := fun z => by
    have := Real.sqrt_nonneg (1 - ‖z‖ ^ 2)
    linarith
  have hpt : ∀ e : ℝ, e ^ 2 = 1 → ∀ z ∈ closedBall (0 : ℂ) 1, pt e z ∈ sphere 0 1 := by
    intro e he z hz
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [pt, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp [mul_pow, he, hzs z hz]
  -- the field on a closed hemisphere, tilted into the horizontal plane
  let W : ℝ → ℂ → EuclideanSpace ℝ (Fin 3) := fun e z =>
    if h : pt e z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 then w ⟨pt e z, h⟩ else 0
  let fld : ℝ → ℂ → ℂ := fun e z =>
    ((W e z 0 : ℂ) + (W e z 1 : ℂ) * I) - z * ((W e z 2 * e / (1 + zs z) : ℝ) : ℂ)
  have hW : ∀ e (he : e ^ 2 = 1) z (hz : z ∈ closedBall (0 : ℂ) 1),
      W e z = w ⟨pt e z, hpt e he z hz⟩ := fun e he z hz => dif_pos (hpt e he z hz)
  have hcont : ∀ e, e ^ 2 = 1 → ContinuousOn (fld e) (closedBall 0 1) := fun e he => by
    have hp : ContinuousOn (W e) (closedBall (0 : ℂ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hw.comp (Continuous.subtype_mk (p := fun y => y ∈ sphere 0 1)
        (f := fun z : closedBall (0 : ℂ) 1 => pt e z) ?_ fun z => hpt e he z z.2)).congr
        fun z => (hW e he z z.2).symm
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp [zs] <;> fun_prop
    have hwi : ∀ i : Fin 3, ContinuousOn (fun z => W e z i) (closedBall (0 : ℂ) 1) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hp
    have hd : Continuous fun z : ℂ => 1 + zs z := by simp only [zs]; fun_prop
    exact ((continuous_ofReal.comp_continuousOn (hwi 0)).add
      ((continuous_ofReal.comp_continuousOn (hwi 1)).mul continuousOn_const)).sub
      (continuousOn_id.mul (continuous_ofReal.comp_continuousOn
        (((hwi 2).mul continuousOn_const).div hd.continuousOn fun z _ => (hzs0 z).ne')))
  have htan : ∀ e, e ^ 2 = 1 → ∀ z ∈ closedBall (0 : ℂ) 1,
      z.re * W e z 0 + z.im * W e z 1 + e * zs z * W e z 2 = 0 := fun e he z hz => by
    have h := ht ⟨pt e z, hpt e he z hz⟩
    rw [← hW e he z hz] at h
    simp [pt, PiLp.inner_apply, Fin.sum_univ_three] at h
    linarith
  have hne0 : ∀ e, e ^ 2 = 1 → ∀ z ∈ closedBall (0 : ℂ) 1, fld e z ≠ 0 := fun e he z hz h => by
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [fld, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
      I_im, zero_re, zero_im] at hre him
    obtain ⟨ha, hb, hc⟩ := eq_zero_of_tilt he (hzs z hz) (hzs0 z) (htan e he z hz)
      (by linarith) (by linarith)
    refine hne ⟨pt e z, hpt e he z hz⟩ (PiLp.ext fun i => ?_)
    rw [← hW e he z hz]
    fin_cases i <;> simp <;> assumption
  refine Complex.not_forall_circle_eq_neg_sq_mul_conj (hcont 1 (by norm_num))
    (hcont (-1) (by norm_num)) (hne0 1 (by norm_num)) (hne0 (-1) (by norm_num)) fun z hz => ?_
  have hmem : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
  have hz0 : zs z = 0 := by simp [zs, hz]
  have hWz : W (-1) z = W 1 z := by simp [W, pt, hz0]
  have ht' := htan 1 (by norm_num) z hmem
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← hsq, hz]; norm_num
  rw [hz0] at ht'
  simp only [fld, hWz, hz0]
  generalize W 1 z 0 = a, W 1 z 1 = b, W 1 z 2 = c at ht' ⊢
  refine Complex.ext ?_ ?_ <;> simp [sq]
  · linear_combination (-a - c * z.re) * h1 + 2 * z.re * ht'
  · linear_combination (-b - c * z.im) * h1 + 2 * z.im * ht'

end EuclideanSpace
