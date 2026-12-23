/-
The linking of a knot with its push-off along a normal field.
-/
import Canon.Lemmas.Analysis.GaussLinking.Values
import Canon.Lemmas.Tangle.CircleFraming
import Canon.Topology.Knot.Isotopy

/-!
# The linking of a knot with its push-off along a normal field

For a knot `K` in Euclidean 3-space with a nowhere zero normal field `f` and a small `ε > 0`, the
curve `K + ε • f` does not meet `K`, and the Gauss linking integral of `K` with it is `4π` times
the self-linking number of the knot framed by `f`.

## Main results

* `ParametrizedKnot.exists_pushLinking_eq_of_family`: along a smooth family of knots with nowhere
  zero normal fields, the linking integral with the push-off does not change, for all small `ε`.
* `ParametrizedKnot.limPushLinking`: the limit of the linking integrals as `ε → 0`, and
  `ParametrizedKnot.limPushLinking_eq_of_family`: it is constant along such a family.
* `ParametrizedKnot.limPushLinking_eq_zero_of_circle`: for the round circle with the field
  `(2 + cos t) • radial + sin t • vertical`, which does not turn around the circle, the limit
  is `0`.
* `ParametrizedKnot.limPushLinking_eq_of_circle`: for the round circle with the field
  `cos t • radial + sin t • vertical`, which turns once around the circle, the limit is `-4π`.
-/

open Set Real GaussLinking Filter
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace ParametrizedKnot

/-- The three coordinates of a point of Euclidean 3-space, as a continuous linear map to
`ℝ × ℝ × ℝ`. -/
def coords : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

/-- The coordinate map sends `p` to `(p 0, p 1, p 2)`. -/
theorem coords_apply (p : EuclideanSpace ℝ (Fin 3)) : coords p = (p 0, p 1, p 2) := rfl

/-- The coordinate map is injective. -/
theorem coords_injective : Function.Injective coords := by
  intro p q h
  simp only [coords_apply, Prod.mk.injEq] at h
  ext i
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

variable (K : ParametrizedKnot) (f : Circle → EuclideanSpace ℝ (Fin 3))

/-- The curve of a knot in coordinates, run once over each interval of length `1`. -/
def curve (t : ℝ) : ℝ × ℝ × ℝ := coords (K.toFun (Circle.exp (2 * π * t)))

/-- A field along the circle in coordinates, run once over each interval of length `1`. -/
def circleField (t : ℝ) : ℝ × ℝ × ℝ := coords (f (Circle.exp (2 * π * t)))

/-- The Gauss linking integral of a knot with its push-off by `ε` times a field along it. -/
def pushLinking (ε : ℝ) : ℝ :=
  gaussLinking 1 K.curve fun t => K.curve t + ε • circleField f t

/-- The point `e^{2πi(t + 1)}` of the circle is the point `e^{2πit}`. -/
theorem exp_two_pi_mul_add_one (t : ℝ) : Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := by
  rw [mul_add, mul_one]
  exact Circle.periodic_exp _

/-- The curve of a knot has period `1`. -/
theorem curve_add_one (t : ℝ) : K.curve (t + 1) = K.curve t := by
  simp only [curve, exp_two_pi_mul_add_one]

/-- A field along the circle has period `1`. -/
theorem circleField_add_one (t : ℝ) : circleField f (t + 1) = circleField f t := by
  simp only [circleField, exp_two_pi_mul_add_one]

/-- The curve of a knot passes once through each of its points in a period. -/
theorem exists_int_of_curve_eq {t t' : ℝ} (h : K.curve t = K.curve t') : ∃ n : ℤ, t' - t = n := by
  have h1 := K.injective' (coords_injective h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  refine ⟨-m, ?_⟩
  have hpi : (2 * π) ≠ 0 := by positivity
  have : 2 * π * (t' - t) = 2 * π * (-m : ℝ) := by linarith
  have h2 := mul_left_cancel₀ hpi this
  rw [h2]
  push_cast
  ring

/-- The velocity of the curve of a knot: `2π` times the velocity of the knot. -/
theorem hasDerivAt_curve (t : ℝ) :
    HasDerivAt K.curve
      (coords ((2 * π) • deriv (fun s => K.toFun (Circle.exp s)) (2 * π * t))) t := by
  have hd : DifferentiableAt ℝ (fun s => K.toFun (Circle.exp s)) (2 * π * t) :=
    (K.contDiff'.differentiable (by norm_num)).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 := HasDerivAt.scomp t hd.hasDerivAt h1
  exact coords.hasFDerivAt.comp_hasDerivAt t h2

/-- The curve of a knot has nowhere zero velocity. -/
theorem deriv_curve_ne_zero (t : ℝ) : deriv K.curve t ≠ 0 := by
  rw [(K.hasDerivAt_curve t).deriv]
  intro h
  have h0 : (2 * π) • deriv (fun s => K.toFun (Circle.exp s)) (2 * π * t) = 0 :=
    coords_injective (h.trans (map_zero coords).symm)
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 (by positivity)
  · exact K.deriv_ne_zero' _ h1

variable {K f} in
/-- A nowhere zero normal field along a knot is nowhere a multiple of the velocity. -/
theorem circleField_ne_smul_deriv_curve
    (hn : ∀ t, ⟪f (Circle.exp t), deriv (fun t => K.toFun (Circle.exp t)) t⟫_ℝ = 0)
    (h0 : ∀ z, f z ≠ 0) (t r : ℝ) : circleField f t ≠ r • deriv K.curve t := by
  rw [(K.hasDerivAt_curve t).deriv, ← map_smul]
  intro h
  have he : f (Circle.exp (2 * π * t)) =
      r • (2 * π) • deriv (fun s => K.toFun (Circle.exp s)) (2 * π * t) := coords_injective h
  have h1 : ⟪f (Circle.exp (2 * π * t)), f (Circle.exp (2 * π * t))⟫_ℝ = 0 := by
    nth_rewrite 2 [he]
    rw [inner_smul_right, inner_smul_right, hn, mul_zero, mul_zero]
  exact h0 _ (inner_self_eq_zero.1 h1)

/-- **Isotopy invariance.** Along a smooth family of knots with nowhere zero normal fields, the
Gauss linking integral of the knot with its push-off along the field does not change, for all
sufficiently small pushing distances. -/
theorem exists_pushLinking_eq_of_family {I : Set ℝ} {F : ℝ → ParametrizedKnot}
    {φ : ℝ → Circle → EuclideanSpace ℝ (Fin 3)} (hF : IsSmoothCircleFamily I fun u => (F u).toFun)
    (hφ : IsSmoothCircleFamily I φ)
    (hn : ∀ u t, ⟪φ u (Circle.exp t), deriv (fun t => (F u).toFun (Circle.exp t)) t⟫_ℝ = 0)
    (h0 : ∀ u z, φ u z ≠ 0) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, (F a).pushLinking (φ a) ε = (F b).pushLinking (φ b) ε := by
  obtain ⟨hI, hF⟩ := hF
  obtain ⟨-, hFr⟩ := hφ
  set ψ : ℝ → ℝ := fun u => a + (b - a) * sin u ^ 2 with hψ
  have hψI : ∀ u, ψ u ∈ I := fun u => hI.uIcc_subset ha hb (by
    have h0 := sq_nonneg (sin u)
    have h1 := sin_sq_le_one u
    rw [mem_uIcc]
    rcases le_total a b with hab | hab
    · left; constructor <;> simp only [hψ] <;> nlinarith
    · right; constructor <;> simp only [hψ] <;> nlinarith)
  have hmap : ContDiff ℝ ∞ fun p : ℝ × ℝ => (ψ p.1, 2 * π * p.2) :=
    (contDiff_const.add (contDiff_const.mul ((contDiff_sin.comp contDiff_fst).pow 2))).prodMk
      (contDiff_const.mul contDiff_snd)
  have hmem : ∀ p : ℝ × ℝ, (ψ p.1, 2 * π * p.2) ∈ I ×ˢ (univ : Set ℝ) :=
    fun p => ⟨hψI p.1, mem_univ _⟩
  have hγ : ContDiff ℝ 2 fun p : ℝ × ℝ => (F (ψ p.1)).curve p.2 :=
    (coords.contDiff.comp (hF.comp_contDiff hmap hmem)).of_le (by norm_cast)
  have hν : ContDiff ℝ 2 fun p : ℝ × ℝ => circleField (φ (ψ p.1)) p.2 :=
    (coords.contDiff.comp (hFr.comp_contDiff hmap hmem)).of_le (by norm_cast)
  obtain ⟨ε₀, hε₀, hε⟩ := FramedTangleB.exists_forall_gaussLinking_pushOff_eq
    (γ := fun u => (F (ψ u)).curve) (ν := fun u => circleField (φ (ψ u))) hγ hν
    (fun u t => (F (ψ u)).curve_add_one t) (fun u t => circleField_add_one (φ (ψ u)) t)
    (a := 0) (b := π / 2)
    (fun u _ t => (F (ψ u)).deriv_curve_ne_zero t)
    (fun u _ t t' h => (F (ψ u)).exists_int_of_curve_eq h)
    (fun u _ t r => circleField_ne_smul_deriv_curve (hn (ψ u)) (h0 (ψ u)) t r)
  refine ⟨ε₀, hε₀, fun ε hεmem => ?_⟩
  have e0 : ψ 0 = a := by simp [hψ]
  have e1 : ψ (π / 2) = b := by simp [hψ]
  have key := hε ε hεmem 0 ⟨le_rfl, by positivity⟩ (π / 2) ⟨by positivity, le_rfl⟩
  simp only [e0, e1] at key
  exact key

/-! ### The limit as the pushing distance tends to zero -/

/-- The limit of the linking integrals of a knot with its push-offs along a field, as the pushing
distance tends to `0` from above (`4π` times the self-linking number of the knot framed by the
field; `0` if there is no limit). -/
def limPushLinking : ℝ := limUnder (𝓝[>] (0 : ℝ)) (K.pushLinking f)

variable {K f} in
/-- If the linking integrals with the push-offs are `c` for all small pushing distances, their
limit is `c`. -/
theorem limPushLinking_eq_of_forall {c : ℝ}
    (h : ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, K.pushLinking f ε = c) : K.limPushLinking f = c := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  have hev : (fun _ => c) =ᶠ[𝓝[>] (0 : ℝ)] K.pushLinking f := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε using (h ε hε).symm
  exact (tendsto_const_nhds.congr' hev).limUnder_eq

/-- Along a smooth family of knots with nowhere zero normal fields, the limiting linking integral
of the knot with its push-offs does not change. -/
theorem limPushLinking_eq_of_family {I : Set ℝ} {F : ℝ → ParametrizedKnot}
    {φ : ℝ → Circle → EuclideanSpace ℝ (Fin 3)} (hF : IsSmoothCircleFamily I fun u => (F u).toFun)
    (hφ : IsSmoothCircleFamily I φ)
    (hn : ∀ u t, ⟪φ u (Circle.exp t), deriv (fun t => (F u).toFun (Circle.exp t)) t⟫_ℝ = 0)
    (h0 : ∀ u z, φ u z ≠ 0) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (F a).limPushLinking (φ a) = (F b).limPushLinking (φ b) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pushLinking_eq_of_family hF hφ hn h0 ha hb
  have hev : (F a).pushLinking (φ a) =ᶠ[𝓝[>] (0 : ℝ)] (F b).pushLinking (φ b) := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε using h ε hε
  rw [limPushLinking, limPushLinking, limUnder, limUnder, Filter.map_congr hev]

/-! ### The round circle -/

/-- The round circle of radius `1` in the horizontal plane, run once over each interval of length
`1`. Its position vector is also the outward radial field along it. -/
def roundCircle (t : ℝ) : ℝ × ℝ × ℝ := (cos (2 * π * t), sin (2 * π * t), 0)

variable {K f}

/-- The curve of a knot that is the standard circle is the round circle. -/
theorem curve_eq_roundCircle (hK : ∀ z : Circle, K.toFun z = !₂[(z : ℂ).re, (z : ℂ).im, 0]) :
    K.curve = roundCircle := by
  funext t
  simp only [curve, roundCircle, hK, coords_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rfl

/-- **A framing that does not turn.** On the round circle, the framing
`(2 + cos t) • radial + sin t • vertical` has linking integral `0` with the circle, for every
positive pushing distance. -/
theorem pushLinking_eq_zero_of_circle (hK : ∀ z : Circle, K.toFun z = !₂[(z : ℂ).re, (z : ℂ).im, 0])
    (hf : ∀ z : Circle, f z =
      !₂[(2 + (z : ℂ).re) * (z : ℂ).re, (2 + (z : ℂ).re) * (z : ℂ).im, (z : ℂ).im])
    {ε : ℝ} (hε : 0 < ε) : K.pushLinking f ε = 0 := by
  have hfield : circleField f = fun t => ((2 + cos (2 * π * t)) * cos (2 * π * t),
      (2 + cos (2 * π * t)) * sin (2 * π * t), sin (2 * π * t)) := by
    funext t
    simp only [circleField, hf, coords_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rfl
  rw [pushLinking, curve_eq_roundCircle hK, hfield]
  -- shrink the vertical part of the framing to zero
  set c₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun u t =>
    ((1 + ε * (2 + u * cos (2 * π * t))) * cos (2 * π * t),
      (1 + ε * (2 + u * cos (2 * π * t))) * sin (2 * π * t), ε * (u * sin (2 * π * t))) with hc₂
  have h1 : (fun t => roundCircle t + ε • ((2 + cos (2 * π * t)) * cos (2 * π * t),
      (2 + cos (2 * π * t)) * sin (2 * π * t), sin (2 * π * t))) = c₂ 1 := by
    funext t
    simp only [roundCircle, hc₂, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  have hper : ∀ t : ℝ, 2 * π * (t + 1) = 2 * π * t + 2 * π := fun t => by ring
  have hdisj : ∀ v ∈ uIcc (1 : ℝ) 0, ∀ s t : ℝ, roundCircle s ≠ c₂ v t := by
    intro v hv s t h
    rw [uIcc_of_ge zero_le_one] at hv
    simp only [roundCircle, hc₂, Prod.mk.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    have hs := sin_sq_add_cos_sq (2 * π * s)
    have ht := sin_sq_add_cos_sq (2 * π * t)
    have hc := neg_one_le_cos (2 * π * t)
    have hr : 1 + ε ≤ 1 + ε * (2 + v * cos (2 * π * t)) := by
      have : -1 ≤ v * cos (2 * π * t) := by
        have := cos_le_one (2 * π * t)
        nlinarith [hv.1, hv.2]
      nlinarith
    have hsq : sin (2 * π * s) ^ 2 + cos (2 * π * s) ^ 2 =
        (1 + ε * (2 + v * cos (2 * π * t))) ^ 2 * (sin (2 * π * t) ^ 2 + cos (2 * π * t) ^ 2) := by
      rw [h1, h2]; ring
    rw [hs, ht, mul_one] at hsq
    nlinarith
  have key := gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun _ => roundCircle) (c₂ := c₂) (T := 1)
    (u := 1) (u' := 0)
    (by simp only [roundCircle]; fun_prop) (by simp only [hc₂]; fun_prop)
    (fun _ s => by simp only [roundCircle, hper, cos_add_two_pi, sin_add_two_pi])
    (fun u t => by simp only [hc₂, hper, cos_add_two_pi, sin_add_two_pi]) hdisj
  rw [h1, key]
  exact gaussLinking_eq_zero_of_coplanar (k := 0) (fun s => rfl)
    (fun t => by simp only [hc₂, zero_mul, mul_zero])

/-- The velocity of the round circle. -/
theorem hasDerivAt_roundCircle (t : ℝ) :
    HasDerivAt roundCircle (-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π), 0) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((hasDerivAt_cos _).comp t h1).prodMk
    (((hasDerivAt_sin _).comp t h1).prodMk (hasDerivAt_const t 0))

/-- **A framing that turns once.** On the round circle, the framing
`cos t • radial + sin t • vertical` has linking integral `-4π` with the circle, for all
sufficiently small pushing distances: its self-linking number is `-1`. -/
theorem exists_pushLinking_eq_of_circle
    (hK : ∀ z : Circle, K.toFun z = !₂[(z : ℂ).re, (z : ℂ).im, 0])
    (hf : ∀ z : Circle, f z =
      !₂[(z : ℂ).re * (z : ℂ).re, (z : ℂ).re * (z : ℂ).im, (z : ℂ).im]) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, K.pushLinking f ε = -(4 * π) := by
  have hfield : circleField f = fun t => (cos (2 * π * t) * cos (2 * π * t),
      cos (2 * π * t) * sin (2 * π * t), sin (2 * π * t)) := by
    funext t
    simp only [circleField, hf, coords_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rfl
  have hper : ∀ t : ℝ, 2 * π * (t + 1) = 2 * π * t + 2 * π := fun t => by ring
  have hγp : Function.Periodic roundCircle 1 := fun t => by
    simp only [roundCircle, hper, cos_add_two_pi, sin_add_two_pi]
  have hD : ∀ t, 0 < det3 (deriv roundCircle t) (roundCircle t) ((0, 0, -1) : ℝ × ℝ × ℝ) := by
    intro t
    rw [(hasDerivAt_roundCircle t).deriv]
    simp only [det3, roundCircle]
    nlinarith [sin_sq_add_cos_sq (2 * π * t), pi_pos]
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_gaussLinking_turn (γ := roundCircle) (v := roundCircle)
    (M := fun _ => ((0, 0, -1) : ℝ × ℝ × ℝ))
    (by unfold roundCircle; fun_prop) (by unfold roundCircle; fun_prop) contDiff_const hγp hγp
    (fun _ => rfl)
    (fun t t' htt => K.exists_int_of_curve_eq (by rw [curve_eq_roundCircle hK]; exact htt)) hD
    (e := -1) (Or.inr rfl)
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have e1 : (fun t => roundCircle t + ε • ((cos (2 * π * t) * cos (2 * π * t),
      cos (2 * π * t) * sin (2 * π * t), sin (2 * π * t)) : ℝ × ℝ × ℝ)) =
      fun t => roundCircle t + ε • (cos (2 * π * (-1) * t) • roundCircle t +
        sin (2 * π * (-1) * t) • ((0, 0, -1) : ℝ × ℝ × ℝ)) := by
    funext t
    have hneg : 2 * π * (-1) * t = -(2 * π * t) := by ring
    rw [hneg, cos_neg, sin_neg]
    simp only [roundCircle, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero,
      zero_add, mul_neg, mul_one, neg_neg]
  rw [pushLinking, curve_eq_roundCircle hK, hfield, e1, h ε hε,
    gaussLinking_eq_zero_of_coplanar (k := 0) (fun s => rfl)
      (fun t => by simp only [roundCircle, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        mul_zero, add_zero])]
  ring

/-- On the round circle, the field `(2 + cos t) • radial + sin t • vertical`, which does not turn
around the circle, has limiting linking integral `0`. -/
theorem limPushLinking_eq_zero_of_circle
    (hK : ∀ z : Circle, K.toFun z = !₂[(z : ℂ).re, (z : ℂ).im, 0])
    (hf : ∀ z : Circle, f z =
      !₂[(2 + (z : ℂ).re) * (z : ℂ).re, (2 + (z : ℂ).re) * (z : ℂ).im, (z : ℂ).im]) :
    K.limPushLinking f = 0 :=
  limPushLinking_eq_of_forall ⟨1, one_pos, fun _ hε => pushLinking_eq_zero_of_circle hK hf hε.1⟩

/-- On the round circle, the field `cos t • radial + sin t • vertical`, which turns once around
the circle, has limiting linking integral `-4π`. -/
theorem limPushLinking_eq_of_circle
    (hK : ∀ z : Circle, K.toFun z = !₂[(z : ℂ).re, (z : ℂ).im, 0])
    (hf : ∀ z : Circle, f z =
      !₂[(z : ℂ).re * (z : ℂ).re, (z : ℂ).re * (z : ℂ).im, (z : ℂ).im]) :
    K.limPushLinking f = -(4 * π) :=
  limPushLinking_eq_of_forall (exists_pushLinking_eq_of_circle hK hf)

end ParametrizedKnot
