import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.ContinuousPushOff
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood

/-!
# Angles in the normal planes of a curve

For a unit direction `v` and a unit normal `n`, the angle `a` gives the unit normal
`cos a • n + sin a • (v × n)`. Two continuous unit normal fields along a closed curve differ by a
continuous angle that grows by whole turns in a period. Against the level normal, which points
horizontally to the left, the turns of the angle are the turns against the blackboard field, so
they fix the linking number with the shifted curve.

## Main definitions

* `Canon.levelNormal`, `Canon.angleField`

## Main results

* `Canon.exists_angleField_lift`
* `Canon.IsShadowImmersed.eventually_loopLinking_angleField`
-/

noncomputable section

open Set Filter Function Real
open scoped Topology RealInnerProductSpace

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The horizontal unit vector at right angles to `v`, to the left of its shadow. -/
def levelNormal (v : E) : E := (√(v 0 ^ 2 + v 1 ^ 2))⁻¹ • !₂[-(v 1), v 0, 0]

/-- The unit normal at the angle `a` from `n`, turned towards `v × n`. -/
def angleField (n v : E) (a : ℝ) : E := cos a • n + sin a • normalVector v n

lemma inner_eq_sum (v w : E) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma normalVector_apply (v n : E) :
    normalVector v n 0 = v 1 * n 2 - v 2 * n 1 ∧ normalVector v n 1 = v 2 * n 0 - v 0 * n 2 ∧
      normalVector v n 2 = v 0 * n 1 - v 1 * n 0 := by
  simp [normalVector, cross_apply]

lemma angleField_apply (n v : E) (a : ℝ) (i : Fin 3) :
    angleField n v a i = cos a * n i + sin a * normalVector v n i := by
  simp [angleField]

lemma inner_self_eq_one {v : E} (hv : ‖v‖ = 1) : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
  rw [← inner_eq_sum, real_inner_self_eq_norm_sq, hv, one_pow]

/-- The turned normal is still normal. -/
lemma inner_angleField {n v : E} (hn : ⟪v, n⟫ = 0) (a : ℝ) : ⟪v, angleField n v a⟫ = 0 := by
  obtain ⟨c0, c1, c2⟩ := normalVector_apply v n
  rw [inner_eq_sum] at hn
  simp only [inner_eq_sum, angleField_apply, c0, c1, c2]
  linear_combination cos a * hn

/-- Turning twice adds the angles. -/
lemma angleField_angleField {n v : E} (hv : ‖v‖ = 1) (hn : ⟪v, n⟫ = 0) (a b : ℝ) :
    angleField (angleField n v a) v b = angleField n v (a + b) := by
  obtain ⟨c0, c1, c2⟩ := normalVector_apply v n
  obtain ⟨d0, d1, d2⟩ := normalVector_apply v (angleField n v a)
  have hv' := inner_self_eq_one hv
  rw [inner_eq_sum] at hn
  ext i
  simp only [angleField_apply, cos_add, sin_add]
  fin_cases i
  · simp only [Fin.zero_eta, d0, angleField_apply, c0, c1, c2]
    linear_combination sin a * sin b * v 0 * hn - sin a * sin b * n 0 * hv'
  · simp only [Fin.mk_one, d1, angleField_apply, c0, c1, c2]
    linear_combination sin a * sin b * v 1 * hn - sin a * sin b * n 1 * hv'
  · simp only [Fin.reduceFinMk, d2, angleField_apply, c0, c1, c2]
    linear_combination sin a * sin b * v 2 * hn - sin a * sin b * n 2 * hv'

/-- A unit normal turned by an angle is a unit vector. -/
lemma norm_angleField {n v : E} (hv : ‖v‖ = 1) (hn' : ‖n‖ = 1) (hn : ⟪v, n⟫ = 0) (a : ℝ) :
    ‖angleField n v a‖ = 1 := by
  obtain ⟨c0, c1, c2⟩ := normalVector_apply v n
  have hv' := inner_self_eq_one hv
  have hn2 := inner_self_eq_one hn'
  rw [inner_eq_sum] at hn
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, one_pow, inner_eq_sum]
  simp only [angleField_apply, c0, c1, c2]
  linear_combination (cos a ^ 2 + sin a ^ 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)) * hn2 +
    sin a ^ 2 * hv' - sin a ^ 2 * (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * hn + cos_sq_add_sin_sq a

/-- The turned normal depends continuously on all three arguments. -/
lemma continuous_angleField {X : Type*} [TopologicalSpace X] {n v : X → E} {a : X → ℝ}
    (hn : Continuous n) (hv : Continuous v) (ha : Continuous a) :
    Continuous fun x => angleField (n x) (v x) (a x) := by
  have hc : ∀ {f : X → E}, Continuous f → ∀ i, Continuous fun x => f x i :=
    fun {f} hf i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf
  refine ((continuous_cos.comp ha).smul hn).add ((continuous_sin.comp ha).smul
    ((PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)))
  fin_cases i <;> simp [cross_apply] <;>
    exact ((hc hv _).mul (hc hn _)).sub ((hc hv _).mul (hc hn _))

/-- The level normal is a unit normal. -/
lemma norm_levelNormal {v : E} (h : 0 < v 0 ^ 2 + v 1 ^ 2) : ‖levelNormal v‖ = 1 := by
  rw [levelNormal, norm_smul, norm_inv, norm_of_nonneg (sqrt_nonneg _)]
  rw [inv_mul_eq_one₀ (sqrt_pos.2 h).ne', EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three]
  ring

/-- The level normal is a normal. -/
lemma inner_levelNormal (v : E) : ⟪v, levelNormal v⟫ = 0 := by
  simp [inner_eq_sum, levelNormal]
  ring

/-- The level normal only depends on the direction. -/
lemma levelNormal_smul {c : ℝ} (hc : 0 < c) (v : E) : levelNormal (c • v) = levelNormal v := by
  have e : √((c • v) 0 ^ 2 + (c • v) 1 ^ 2) = c * √(v 0 ^ 2 + v 1 ^ 2) := by
    rw [← sqrt_sq hc.le, ← sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
    congr 1
    simp
    ring
  rw [levelNormal, levelNormal, e]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- The level normal of a field that is nowhere vertical is continuous. -/
lemma continuous_levelNormal {X : Type*} [TopologicalSpace X] {v : X → E} (hv : Continuous v)
    (h : ∀ x, 0 < v x 0 ^ 2 + v x 1 ^ 2) : Continuous fun x => levelNormal (v x) := by
  have hc : ∀ i, Continuous fun x => v x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv
  refine (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt.inv₀ (fun x => (sqrt_pos.2 (h x)).ne') |>.smul
    ((PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

/-- The normal coordinate of a turned level normal: its angle, stretched along the vertical. -/
lemma shadowNormalCoord_angleField {v : E} (hv : ‖v‖ = 1) (h : 0 < v 0 ^ 2 + v 1 ^ 2) (a : ℝ) :
    shadowNormalCoord v (angleField (levelNormal v) v a) =
      (√(v 0 ^ 2 + v 1 ^ 2) : ℝ) * (cos a + sin a * Complex.I) := by
  set q := √(v 0 ^ 2 + v 1 ^ 2)
  have hq : q ^ 2 = v 0 ^ 2 + v 1 ^ 2 := sq_sqrt h.le
  have hq0 : q ≠ 0 := (sqrt_pos.2 h).ne'
  obtain ⟨c0, c1, c2⟩ := normalVector_apply v (levelNormal v)
  have hl : ∀ i, levelNormal v i = q⁻¹ * (![-(v 1), v 0, 0] i) := fun i => by
    simp [levelNormal, q]
  have hv' := inner_self_eq_one hv
  apply Complex.ext
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, angleField_apply, c0, c1, hl]
    field_simp
    linear_combination -cos a * hq
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, angleField_apply, c0, c1, c2, hl]
    field_simp
    linear_combination sin a * (v 0 ^ 2 + v 1 ^ 2) * hv' - sin a * hq

/-- Two continuous unit normal fields along a closed curve differ by a continuous angle, which
grows by whole turns in a period. -/
lemma exists_angleField_lift {v n m : ℝ → E} (hvc : Continuous v) (hnc : Continuous n)
    (hmc : Continuous m) (hvp : Periodic v 1) (hnp : Periodic n 1) (hmp : Periodic m 1)
    (hv : ∀ t, ‖v t‖ = 1) (hn1 : ∀ t, ‖n t‖ = 1) (hm1 : ∀ t, ‖m t‖ = 1)
    (hn : ∀ t, ⟪v t, n t⟫ = 0) (hm : ∀ t, ⟪v t, m t⟫ = 0) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), Continuous φ ∧ (∀ t, φ (t + 1) = φ t + 2 * π * k) ∧
      ∀ t, n t = angleField (m t) (v t) (φ t) := by
  let z : ℝ → ℂ := fun t => ⟪m t, n t⟫ + ⟪normalVector (v t) (m t), n t⟫ * Complex.I
  have hcross : Continuous fun t => normalVector (v t) (m t) := by
    simpa [angleField] using continuous_angleField hmc hvc (continuous_const (y := π / 2))
  -- the coordinates of a normal in the frame of `m`
  have hdec : ∀ t, n t = ⟪m t, n t⟫ • m t +
      ⟪normalVector (v t) (m t), n t⟫ • normalVector (v t) (m t) := fun t => by
    obtain ⟨c0, c1, c2⟩ := normalVector_apply (v t) (m t)
    have hv' := inner_self_eq_one (hv t)
    have hm' := inner_self_eq_one (hm1 t)
    have h1 := hn t
    have h2 := hm t
    rw [inner_eq_sum] at h1 h2
    ext i
    simp only [inner_eq_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c0, c1, c2]
    fin_cases i
    · simp only [Fin.zero_eta, c0]
      linear_combination (-(n t 0) * (m t 0 * m t 0 + m t 1 * m t 1 + m t 2 * m t 2) +
        m t 0 * (n t 0 * m t 0 + n t 1 * m t 1 + n t 2 * m t 2)) * hv' +
        (v t 0 * (m t 0 * m t 0 + m t 1 * m t 1 + m t 2 * m t 2) -
          m t 0 * (v t 0 * m t 0 + v t 1 * m t 1 + v t 2 * m t 2)) * h1 +
        (n t 0 * (v t 0 * m t 0 + v t 1 * m t 1 + v t 2 * m t 2) -
          v t 0 * (n t 0 * m t 0 + n t 1 * m t 1 + n t 2 * m t 2)) * h2 - n t 0 * hm'
    · simp only [Fin.mk_one, c1]
      linear_combination (-(n t 1) * (m t 0 * m t 0 + m t 1 * m t 1 + m t 2 * m t 2) +
        m t 1 * (n t 0 * m t 0 + n t 1 * m t 1 + n t 2 * m t 2)) * hv' +
        (v t 1 * (m t 0 * m t 0 + m t 1 * m t 1 + m t 2 * m t 2) -
          m t 1 * (v t 0 * m t 0 + v t 1 * m t 1 + v t 2 * m t 2)) * h1 +
        (n t 1 * (v t 0 * m t 0 + v t 1 * m t 1 + v t 2 * m t 2) -
          v t 1 * (n t 0 * m t 0 + n t 1 * m t 1 + n t 2 * m t 2)) * h2 - n t 1 * hm'
    · simp only [Fin.reduceFinMk, c2]
      linear_combination (-(n t 2) * (m t 0 * m t 0 + m t 1 * m t 1 + m t 2 * m t 2) +
        m t 2 * (n t 0 * m t 0 + n t 1 * m t 1 + n t 2 * m t 2)) * hv' +
        (v t 2 * (m t 0 * m t 0 + m t 1 * m t 1 + m t 2 * m t 2) -
          m t 2 * (v t 0 * m t 0 + v t 1 * m t 1 + v t 2 * m t 2)) * h1 +
        (n t 2 * (v t 0 * m t 0 + v t 1 * m t 1 + v t 2 * m t 2) -
          v t 2 * (n t 0 * m t 0 + n t 1 * m t 1 + n t 2 * m t 2)) * h2 - n t 2 * hm'
  have hz : ∀ t, Complex.normSq (z t) = 1 := fun t => by
    have h := congrArg (fun w => ⟪w, n t⟫) (hdec t)
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1 t,
      one_pow] at h
    simp only [z, Complex.normSq_add_mul_I]
    linarith
  obtain ⟨k, θ, hθc, hθe, hθp⟩ := exists_hasLogShift (f := z)
    ((Complex.continuous_ofReal.comp (hmc.inner hnc)).add
      ((Complex.continuous_ofReal.comp (hcross.inner hnc)).mul continuous_const))
    (fun t => by simp [z, hvp t, hnp t, hmp t])
    fun t h => by simpa [h] using hz t
  refine ⟨fun t => (θ t).im, k, Complex.continuous_im.comp hθc, fun t => by
    simp [hθp t]; ring, fun t => ?_⟩
  have hre : (θ t).re = 0 := by
    have h : ‖Complex.exp (θ t)‖ = ‖z t‖ := by rw [hθe t]
    rw [Complex.norm_exp, Complex.norm_def, hz t, sqrt_one] at h
    exact exp_eq_one_iff _ |>.1 h
  have e : z t = cos (θ t).im + sin (θ t).im * Complex.I := by
    rw [← hθe t, show θ t = ((θ t).im : ℂ) * Complex.I by
      apply Complex.ext <;> simp [hre], Complex.exp_mul_I]
    simp
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp [z, -Complex.ofReal_cos, -Complex.ofReal_sin] at hr hi
  rw [angleField, ← hr, ← hi]
  exact hdec t

/-- Along a curve with immersed shadow the turns of an angle against the level normal are added
to the blackboard linking number. -/
theorem IsShadowImmersed.eventually_loopLinking_angleField {γ : ℝ → E} (hγ : IsShadowImmersed γ)
    (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) {t₀ : ℝ}
    (h₀ : ∀ s, γ s 0 = γ t₀ 0 → γ s 1 = γ t₀ 1 → ∃ n : ℤ, s = t₀ + n) {K : ℤ}
    (hK : HasPushOffLinking γ (blackboardField γ) K) {θ : ℝ → ℝ} (hθ : Continuous θ) {k : ℤ}
    (hθp : ∀ t, θ (t + 1) = θ t + 2 * π * k) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), loopLinking γ (fun t => γ t + s •
      angleField (levelNormal (deriv γ t)) (‖deriv γ t‖⁻¹ • deriv γ t) (θ t)) = K + k := by
  have hd := hγ.contDiff_deriv.continuous
  have hpos : ∀ t, 0 < ‖deriv γ t‖ := fun t =>
    norm_pos_iff.2 fun h => by simpa [h] using hγ.sq_pos t
  set v : ℝ → E := fun t => ‖deriv γ t‖⁻¹ • deriv γ t
  have hvc : Continuous v := (hd.norm.inv₀ fun t => (hpos t).ne').smul hd
  have hv1 : ∀ t, ‖v t‖ = 1 := fun t => by
    simp [v, norm_smul, inv_mul_cancel₀ (hpos t).ne']
  have hsq : ∀ t, 0 < v t 0 ^ 2 + v t 1 ^ 2 := fun t => by
    have e : v t 0 ^ 2 + v t 1 ^ 2 =
        ‖deriv γ t‖⁻¹ ^ 2 * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := by simp [v]; ring
    rw [e]
    exact mul_pos (pow_pos (inv_pos.2 (hpos t)) 2) (hγ.sq_pos t)
  have hlev : ∀ t, levelNormal (deriv γ t) = levelNormal (v t) := fun t =>
    (levelNormal_smul (inv_pos.2 (hpos t)) _).symm
  set w : ℝ → E := fun t => angleField (levelNormal (deriv γ t)) (v t) (θ t)
  have hwp : Periodic w 1 := fun t => by
    simp [w, v, hγ.periodic_deriv t, hθp t, angleField, mul_comm (2 * π),
      cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  refine hγ.eventually_loopLinking_pushOff hinj h₀ hK
    (continuous_angleField (continuous_levelNormal hd hγ.sq_pos) hvc hθ) hwp ?_
  -- the coordinate is the angle up to a positive stretch
  let a : ℝ → ℝ := fun t => ‖deriv γ t‖ * √(v t 0 ^ 2 + v t 1 ^ 2)
  let b : ℝ → ℝ := fun t => ‖deriv γ t‖ ^ 2 * √(v t 0 ^ 2 + v t 1 ^ 2)
  have ha : ∀ t, 0 < a t := fun t => mul_pos (hpos t) (sqrt_pos.2 (hsq t))
  have hb : ∀ t, 0 < b t := fun t => mul_pos (pow_pos (hpos t) 2) (sqrt_pos.2 (hsq t))
  have hcoord : ∀ t, shadowNormalCoord (deriv γ t) (w t) =
      (a t * cos (θ t) : ℝ) + (b t * sin (θ t) : ℝ) * Complex.I := fun t => by
    have h := shadowNormalCoord_angleField (hv1 t) (hsq t) (θ t)
    have hw : w t = angleField (levelNormal (v t)) (v t) (θ t) := by simp only [w, hlev]
    have hdv : deriv γ t = ‖deriv γ t‖ • v t := by simp [v, smul_inv_smul₀ (hpos t).ne']
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at hr hi
    rw [hw]
    nth_rw 1 [hdv]
    apply Complex.ext <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, ← Complex.ofReal_pow, a, b]
    · linear_combination ‖deriv γ t‖ * hr
    · linear_combination ‖deriv γ t‖ ^ 2 * hi
  have hexp : HasLogShift (fun t => Complex.exp (θ t * Complex.I)) k :=
    ⟨fun t => θ t * Complex.I, (Complex.continuous_ofReal.comp hθ).mul continuous_const,
      fun _ => rfl, fun t => by simp [hθp t]; ring⟩
  let g : ℝ → ℂ := fun t =>
    shadowNormalCoord (deriv γ t) (w t) * Complex.exp (-(θ t * Complex.I))
  have hgc : Continuous g := (continuous_shadowNormalCoord.comp (hd.prodMk
    (continuous_angleField (continuous_levelNormal hd hγ.sq_pos) hvc hθ))).mul
    (((Complex.continuous_ofReal.comp hθ).mul continuous_const).neg.cexp)
  have hgp : Periodic g 1 := fun t => by
    simp only [g, hγ.periodic_deriv t, hwp t, hθp t]
    congr 1
    rw [show -(((θ t + 2 * π * k : ℝ) : ℂ) * Complex.I) =
      -((θ t : ℂ) * Complex.I) + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hgs : ∀ t, g t ∈ Complex.slitPlane := fun t => by
    have e : g t = ((a t * cos (θ t) : ℝ) + (b t * sin (θ t) : ℝ) * Complex.I) *
        ((cos (θ t) : ℝ) - (sin (θ t) : ℝ) * Complex.I) := by
      simp only [g, hcoord]
      rw [show -((θ t : ℂ) * Complex.I) = ((-θ t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [Complex.mem_slitPlane_iff, e]
    left
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rcases eq_or_ne (cos (θ t)) 0 with hc | hc
    · have hs : sin (θ t) ^ 2 = 1 := by
        have := cos_sq_add_sin_sq (θ t); simp [hc] at this; exact sq_eq_one_iff.2 this
      simp only [hc, mul_zero, zero_add]
      nlinarith [hb t]
    · nlinarith [mul_pos (ha t) (sq_pos_of_ne_zero hc),
        mul_nonneg (hb t).le (sq_nonneg (sin (θ t)))]
  have hl := hexp.mul_slitPlane hgc hgp hgs
  simpa [g, mul_assoc, ← Complex.exp_add, w] using hl

end Canon
