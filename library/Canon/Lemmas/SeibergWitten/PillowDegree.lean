/-
The integral of the Jacobian of the direction of the pillowcase field: the direction has degree
two.
-/
import Canon.Lemmas.SeibergWitten.PillowField
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The degree of the direction of the pillowcase field

The direction `n` of the pillowcase field maps the two-torus of the first two coordinates of the
flat three-torus onto the unit sphere with degree two: the integral of its Jacobian
`n · (e 0 n × e 1 n)` for the Haar measure of mass one is `8 π`, twice the area of the sphere.

In the angles `X = 2 π q₀` and `Y = 2 π q₁` the Jacobian is the density
`(1 - w²) / (1 + w²) ^ (3/2)` with `w = cos X cos Y`.  With `r = √(1 + w²)`, the one-form
`(n₂ dn₀ - n₀ dn₂) / (1 + n₁) = (-sin Y dX - sin X cos X cos Y dY) / (r (r + cos Y))` is a
potential of the pulled back area form wherever `n₁ ≠ -1`, in particular on the strip
`cos Y ≥ 0`.  By the divergence theorem on the rectangle `[0, 2 π] × [-π / 2, π / 2]` the
integral of the density over it is the integral of the potential over the boundary: the two
sides `X = 0` and `X = 2 π` contribute nothing, and on the sides `Y = ± π / 2` the coefficient
of `dX` is `∓ 1`, which gives `4 π`.  The density has period `π` in `Y`, so its integral over a
period square is `8 π`.

## Main definitions and results

* `Manifold.FlatTorus.integral_unitBox_three_eq`: the integral over the unit box of `ℝ³` of a
  continuous function of the first two coordinates as an iterated integral.
* `SeibergWitten.pillowDensity`: the Jacobian in the angles; `SeibergWitten.pillowJacobian_proj`.
* `SeibergWitten.pillowPotentialFst`, `SeibergWitten.pillowPotentialSnd`: the components of the
  potential, as a vector field with divergence the density
  (`SeibergWitten.fderiv_pillowPotentialFst_add_fderiv_pillowPotentialSnd`).
* `SeibergWitten.integral_pillowDensity_strip`, `SeibergWitten.integral_pillowDensity_period`:
  the integrals of the density over the half strip and over a period square.
* `SeibergWitten.integral_pillowJacobian`: the integral of the Jacobian over the torus is `8 π`.
-/

open Real Set MeasureTheory Manifold Manifold.FlatTorus

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The integral over the unit box of `ℝ³` of a continuous function of the first two coordinates
is its iterated integral over the unit square. -/
theorem integral_unitBox_three_eq {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ∫ x in unitBox 3, G (x 0, x 1) = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G (s, t) := by
  set ν : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1) with hν
  have hprob : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  have h2 : unitBox 3 = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
      (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1) := by
    ext x
    simp [unitBox]
  have ha := (PiLp.volume_preserving_ofLp (ι := Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun y : Fin 3 → ℝ => G (y 0, y 1)) (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1)
  have hb : (volume : Measure (Fin 3 → ℝ)).restrict
      (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1) = Measure.pi fun _ : Fin 3 => ν := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hc := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) 2).integral_comp'
    (fun p : ℝ × (Fin 2 → ℝ) => G (p.2 0, p.2 1))
  have hd := (measurePreserving_finTwoArrow ν).integral_comp' (fun p : ℝ × ℝ => G p)
  have hint : Integrable G (ν.prod ν) := by
    rw [hν, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hG.continuousOn.integrableOn_compact ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
        (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  have he : ∀ φ : ℝ → ℝ, ∫ a, φ a ∂ν = ∫ a in (0 : ℝ)..1, φ a := fun φ => by
    rw [intervalIntegral.integral_of_le zero_le_one, hν, integral_Ico_eq_integral_Ioc]
  rw [h2]
  calc ∫ x in (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
        (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1), G (x 0, x 1)
      = ∫ y, G (y 0, y 1) ∂(Measure.pi fun _ : Fin 3 => ν) := by rw [← hb]; exact ha
    _ = ∫ p : ℝ × (Fin 2 → ℝ), G (p.2 0, p.2 1) ∂(ν.prod (Measure.pi fun _ : Fin 2 => ν)) := by
        rw [← hc]; rfl
    _ = ∫ z : Fin 2 → ℝ, G (z 0, z 1) ∂(Measure.pi fun _ : Fin 2 => ν) := by
        rw [integral_fun_snd (fun z : Fin 2 → ℝ => G (z 0, z 1))]; simp
    _ = ∫ p : ℝ × ℝ, G p ∂(ν.prod ν) := by rw [← hd]; rfl
    _ = ∫ a, ∫ b, G (a, b) ∂ν ∂ν := integral_prod _ hint
    _ = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, G (s, t) := by
        rw [he]
        exact intervalIntegral.integral_congr fun s _ => he _

/-- The real part of the character `exp (2 π i q₀)` of the flat three-torus, read on `ℝ³`, is
`cos (2 π x₀)`, and likewise for the second coordinate. -/
theorem torusPhase_single_proj_re (x : EuclideanSpace ℝ (Fin 3)) :
    (torusPhase (Pi.single 0 1 : Fin 3 → ℤ) (proj x)).re = cos (2 * π * x 0) ∧
      (torusPhase (Pi.single 1 1 : Fin 3 → ℤ) (proj x)).re = cos (2 * π * x 1) := by
  have h0 : (2 * π * Complex.I * ∑ j : Fin 3, (((Pi.single 0 1 : Fin 3 → ℤ) j : ℤ) : ℂ) *
      ((x j : ℝ) : ℂ)) = ((2 * π * x 0 : ℝ) : ℂ) * Complex.I := by
    simp [Fin.sum_univ_three]
    ring
  have h1 : (2 * π * Complex.I * ∑ j : Fin 3, (((Pi.single 1 1 : Fin 3 → ℤ) j : ℤ) : ℂ) *
      ((x j : ℝ) : ℂ)) = ((2 * π * x 1 : ℝ) : ℂ) * Complex.I := by
    simp [Fin.sum_univ_three]
    ring
  rw [torusPhase_proj, torusPhase_proj, h0, h1, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re]
  exact ⟨rfl, rfl⟩

end FlatTorus

end Manifold

namespace SeibergWitten

/-- The Jacobian of the direction of the pillowcase field in the angles `X = 2 π q₀` and
`Y = 2 π q₁`, without the factor `4 π²` of the change of variables: the density
`(1 - w²) / (1 + w²) ^ (3/2)` with `w = cos X cos Y` of the area form of the unit sphere pulled
back by the direction `(cos X, cos Y, sin X sin Y) / √(1 + w²)`. -/
def pillowDensity (p : ℝ × ℝ) : ℝ :=
  (√(1 + cos p.1 ^ 2 * cos p.2 ^ 2))⁻¹ ^ 3 * (1 - (cos p.1 * cos p.2) ^ 2)

/-- The coefficient of `dY` in the potential `(n₂ dn₀ - n₀ dn₂) / (1 + n₁)` of the area form
pulled back by the direction `n` of the pillowcase field:
`-sin X cos X cos Y / (r (r + cos Y))` with `r = √(1 + cos² X cos² Y)`. -/
def pillowPotentialFst (p : ℝ × ℝ) : ℝ :=
  -(sin p.1 * cos p.1 * cos p.2) /
    (√(1 + cos p.1 ^ 2 * cos p.2 ^ 2) * (√(1 + cos p.1 ^ 2 * cos p.2 ^ 2) + cos p.2))

/-- Minus the coefficient of `dX` in the potential `(n₂ dn₀ - n₀ dn₂) / (1 + n₁)` of the area
form pulled back by the direction `n` of the pillowcase field: `sin Y / (r (r + cos Y))` with
`r = √(1 + cos² X cos² Y)`. -/
def pillowPotentialSnd (p : ℝ × ℝ) : ℝ :=
  sin p.2 / (√(1 + cos p.1 ^ 2 * cos p.2 ^ 2) * (√(1 + cos p.1 ^ 2 * cos p.2 ^ 2) + cos p.2))

/-- The length `√(1 + cos² X cos² Y)` of the vector `(cos X, cos Y, sin X sin Y)` is at least
one. -/
theorem one_le_sqrt_one_add_cos_sq_mul_cos_sq (x y : ℝ) :
    1 ≤ √(1 + cos x ^ 2 * cos y ^ 2) := by
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg (cos x * cos y)]

/-- The denominator `r (r + cos Y)` of the potential is positive on the strip `cos Y ≥ 0`. -/
theorem sqrt_mul_sqrt_add_cos_pos (x : ℝ) {y : ℝ} (hy : 0 ≤ cos y) :
    0 < √(1 + cos x ^ 2 * cos y ^ 2) * (√(1 + cos x ^ 2 * cos y ^ 2) + cos y) := by
  have h1 := one_le_sqrt_one_add_cos_sq_mul_cos_sq x y
  positivity

/-- The length `√(1 + cos² X cos² Y)` is a differentiable function of `(X, Y)`. -/
theorem differentiableAt_sqrt_one_add_cos_sq_mul_cos_sq (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => √(1 + cos p.1 ^ 2 * cos p.2 ^ 2)) p := by
  have h : (1 : ℝ) + cos p.1 ^ 2 * cos p.2 ^ 2 ≠ 0 := by positivity
  exact DifferentiableAt.sqrt (by fun_prop) h

/-- The first component of the potential is differentiable on the strip `cos Y ≥ 0`. -/
theorem differentiableAt_pillowPotentialFst {p : ℝ × ℝ} (hp : 0 ≤ cos p.2) :
    DifferentiableAt ℝ pillowPotentialFst p := by
  have hr := differentiableAt_sqrt_one_add_cos_sq_mul_cos_sq p
  have hN : DifferentiableAt ℝ (fun p : ℝ × ℝ => -(sin p.1 * cos p.1 * cos p.2)) p := by fun_prop
  have hC : DifferentiableAt ℝ (fun p : ℝ × ℝ => cos p.2) p := by fun_prop
  have hD : DifferentiableAt ℝ (fun p : ℝ × ℝ => √(1 + cos p.1 ^ 2 * cos p.2 ^ 2) *
      (√(1 + cos p.1 ^ 2 * cos p.2 ^ 2) + cos p.2)) p := hr.mul (hr.add hC)
  have hne : (fun p : ℝ × ℝ => √(1 + cos p.1 ^ 2 * cos p.2 ^ 2) *
      (√(1 + cos p.1 ^ 2 * cos p.2 ^ 2) + cos p.2)) p ≠ 0 :=
    (sqrt_mul_sqrt_add_cos_pos p.1 hp).ne'
  exact hN.mul (hD.inv hne)

/-- The second component of the potential is differentiable on the strip `cos Y ≥ 0`. -/
theorem differentiableAt_pillowPotentialSnd {p : ℝ × ℝ} (hp : 0 ≤ cos p.2) :
    DifferentiableAt ℝ pillowPotentialSnd p := by
  have hr := differentiableAt_sqrt_one_add_cos_sq_mul_cos_sq p
  have hN : DifferentiableAt ℝ (fun p : ℝ × ℝ => sin p.2) p := by fun_prop
  have hC : DifferentiableAt ℝ (fun p : ℝ × ℝ => cos p.2) p := by fun_prop
  have hD : DifferentiableAt ℝ (fun p : ℝ × ℝ => √(1 + cos p.1 ^ 2 * cos p.2 ^ 2) *
      (√(1 + cos p.1 ^ 2 * cos p.2 ^ 2) + cos p.2)) p := hr.mul (hr.add hC)
  have hne : (fun p : ℝ × ℝ => √(1 + cos p.1 ^ 2 * cos p.2 ^ 2) *
      (√(1 + cos p.1 ^ 2 * cos p.2 ^ 2) + cos p.2)) p ≠ 0 :=
    (sqrt_mul_sqrt_add_cos_pos p.1 hp).ne'
  exact hN.mul (hD.inv hne)

/-- The derivative in `X` of the first component of the potential, as the rules of
differentiation give it. -/
theorem hasDerivAt_pillowPotentialFst (x : ℝ) {y : ℝ} (hy : 0 ≤ cos y) :
    HasDerivAt (fun t => pillowPotentialFst (t, y))
      ((-((cos x * cos x + sin x * (-sin x)) * cos y) *
          (√(1 + cos x ^ 2 * cos y ^ 2) * (√(1 + cos x ^ 2 * cos y ^ 2) + cos y)) -
        -(sin x * cos x * cos y) *
          ((2 * cos x ^ (2 - 1) * (-sin x) * cos y ^ 2) / (2 * √(1 + cos x ^ 2 * cos y ^ 2)) *
              (√(1 + cos x ^ 2 * cos y ^ 2) + cos y) +
            √(1 + cos x ^ 2 * cos y ^ 2) *
              ((2 * cos x ^ (2 - 1) * (-sin x) * cos y ^ 2) /
                (2 * √(1 + cos x ^ 2 * cos y ^ 2))))) /
        (√(1 + cos x ^ 2 * cos y ^ 2) * (√(1 + cos x ^ 2 * cos y ^ 2) + cos y)) ^ 2) x := by
  have h : (1 : ℝ) + cos x ^ 2 * cos y ^ 2 ≠ 0 := by positivity
  have hr : HasDerivAt (fun t => √(1 + cos t ^ 2 * cos y ^ 2))
      ((2 * cos x ^ (2 - 1) * (-sin x) * cos y ^ 2) / (2 * √(1 + cos x ^ 2 * cos y ^ 2))) x :=
    ((((hasDerivAt_cos x).pow 2).mul_const (cos y ^ 2)).const_add 1).sqrt h
  have hN : HasDerivAt (fun t => -(sin t * cos t * cos y))
      (-((cos x * cos x + sin x * (-sin x)) * cos y)) x :=
    (((hasDerivAt_sin x).mul (hasDerivAt_cos x)).mul_const (cos y)).neg
  exact hN.div (hr.mul (hr.add_const (cos y))) (sqrt_mul_sqrt_add_cos_pos x hy).ne'

/-- The derivative in `Y` of the second component of the potential, as the rules of
differentiation give it. -/
theorem hasDerivAt_pillowPotentialSnd (x : ℝ) {y : ℝ} (hy : 0 ≤ cos y) :
    HasDerivAt (fun t => pillowPotentialSnd (x, t))
      ((cos y * (√(1 + cos x ^ 2 * cos y ^ 2) * (√(1 + cos x ^ 2 * cos y ^ 2) + cos y)) -
        sin y *
          ((cos x ^ 2 * (2 * cos y ^ (2 - 1) * (-sin y))) / (2 * √(1 + cos x ^ 2 * cos y ^ 2)) *
              (√(1 + cos x ^ 2 * cos y ^ 2) + cos y) +
            √(1 + cos x ^ 2 * cos y ^ 2) *
              ((cos x ^ 2 * (2 * cos y ^ (2 - 1) * (-sin y))) /
                (2 * √(1 + cos x ^ 2 * cos y ^ 2)) + -sin y))) /
        (√(1 + cos x ^ 2 * cos y ^ 2) * (√(1 + cos x ^ 2 * cos y ^ 2) + cos y)) ^ 2) y := by
  have h : (1 : ℝ) + cos x ^ 2 * cos y ^ 2 ≠ 0 := by positivity
  have hr : HasDerivAt (fun t => √(1 + cos x ^ 2 * cos t ^ 2))
      ((cos x ^ 2 * (2 * cos y ^ (2 - 1) * (-sin y))) / (2 * √(1 + cos x ^ 2 * cos y ^ 2))) y :=
    ((((hasDerivAt_cos y).pow 2).const_mul (cos x ^ 2)).const_add 1).sqrt h
  exact (hasDerivAt_sin y).div (hr.mul (hr.add (hasDerivAt_cos y)))
    (sqrt_mul_sqrt_add_cos_pos x hy).ne'

/-- **The potential of the pulled back area form.**  On the strip `cos Y ≥ 0` the divergence of
the vector field with components `SeibergWitten.pillowPotentialFst` and
`SeibergWitten.pillowPotentialSnd` is the density `SeibergWitten.pillowDensity`: the exterior
derivative of the one-form `(n₂ dn₀ - n₀ dn₂) / (1 + n₁)` is the area form pulled back by the
direction `n` of the pillowcase field. -/
theorem fderiv_pillowPotentialFst_add_fderiv_pillowPotentialSnd (x : ℝ) {y : ℝ}
    (hy : 0 ≤ cos y) :
    fderiv ℝ pillowPotentialFst (x, y) (1, 0) + fderiv ℝ pillowPotentialSnd (x, y) (0, 1) =
      pillowDensity (x, y) := by
  have hc1 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hc2 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hd1 : HasFDerivAt pillowPotentialFst (fderiv ℝ pillowPotentialFst (x, y))
      ((fun t : ℝ => (t, y)) x) :=
    (differentiableAt_pillowPotentialFst (p := (x, y)) hy).hasFDerivAt
  have hd2 : HasFDerivAt pillowPotentialSnd (fderiv ℝ pillowPotentialSnd (x, y))
      ((fun t : ℝ => (x, t)) y) :=
    (differentiableAt_pillowPotentialSnd (p := (x, y)) hy).hasFDerivAt
  have h1' := hd1.comp_hasDerivAt x hc1
  have h2' := hd2.comp_hasDerivAt y hc2
  have h1 := h1'.unique (hasDerivAt_pillowPotentialFst x hy)
  have h2 := h2'.unique (hasDerivAt_pillowPotentialSnd x hy)
  rw [h1, h2]
  have hr2 : √(1 + cos x ^ 2 * cos y ^ 2) ^ 2 = 1 + cos x ^ 2 * cos y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr := one_le_sqrt_one_add_cos_sq_mul_cos_sq x y
  have h0 := Real.cos_sq_add_sin_sq x
  have h0' := Real.cos_sq_add_sin_sq y
  unfold pillowDensity
  generalize √(1 + cos x ^ 2 * cos y ^ 2) = r at hr2 hr ⊢
  have hr' : r ≠ 0 := by positivity
  have hD' : r + cos y ≠ 0 := by positivity
  field_simp
  grind

/-- The density is continuous. -/
theorem continuous_pillowDensity : Continuous pillowDensity := by
  have hpos : ∀ p : ℝ × ℝ, √(1 + cos p.1 ^ 2 * cos p.2 ^ 2) ≠ 0 := fun p =>
    Real.sqrt_ne_zero'.2 (by positivity)
  unfold pillowDensity
  fun_prop (disch := exact hpos _)

/-- **The integral of the density over the half strip** `[0, 2 π] × [-π / 2, π / 2]` is `4 π`,
the area of the unit sphere: by the divergence theorem it is the integral of the potential over
the boundary, where the sides `X = 0` and `X = 2 π` contribute nothing and the coefficient of
`dX` is `∓ 1` on the sides `Y = ± π / 2`. -/
theorem integral_pillowDensity_strip :
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (-(π / 2))..π / 2, pillowDensity (x, y) = 4 * π := by
  have hcos : ∀ p ∈ uIcc (0 : ℝ) (2 * π) ×ˢ uIcc (-(π / 2)) (π / 2), 0 ≤ cos p.2 := by
    intro p hp
    have h2 := hp.2
    rw [uIcc_of_le (by linarith [pi_pos])] at h2
    exact cos_nonneg_of_neg_pi_div_two_le_of_le h2.1 h2.2
  have hsub : Ioo (min (0 : ℝ) (2 * π)) (max 0 (2 * π)) ×ˢ
      Ioo (min (-(π / 2)) (π / 2)) (max (-(π / 2)) (π / 2)) ⊆
      uIcc (0 : ℝ) (2 * π) ×ˢ uIcc (-(π / 2)) (π / 2) :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have key := integral2_divergence_prod_of_hasFDerivAt pillowPotentialFst pillowPotentialSnd
    (fderiv ℝ pillowPotentialFst) (fderiv ℝ pillowPotentialSnd) 0 (-(π / 2)) (2 * π) (π / 2)
    (fun p hp => (differentiableAt_pillowPotentialFst (hcos p hp)).continuousAt.continuousWithinAt)
    (fun p hp => (differentiableAt_pillowPotentialSnd (hcos p hp)).continuousAt.continuousWithinAt)
    (fun p hp => (differentiableAt_pillowPotentialFst (hcos p (hsub hp))).hasFDerivAt)
    (fun p hp => (differentiableAt_pillowPotentialSnd (hcos p (hsub hp))).hasFDerivAt)
    ((continuous_pillowDensity.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).congr_fun
        (fun p hp => (fderiv_pillowPotentialFst_add_fderiv_pillowPotentialSnd p.1
          (hcos p hp)).symm)
        (measurableSet_uIcc.prod measurableSet_uIcc))
  have hL : ∫ x in (0 : ℝ)..2 * π, ∫ y in (-(π / 2))..π / 2, pillowDensity (x, y) =
      ∫ x in (0 : ℝ)..2 * π, ∫ y in (-(π / 2))..π / 2,
        fderiv ℝ pillowPotentialFst (x, y) (1, 0) + fderiv ℝ pillowPotentialSnd (x, y) (0, 1) :=
    intervalIntegral.integral_congr fun x hx => intervalIntegral.integral_congr fun y hy =>
      (fderiv_pillowPotentialFst_add_fderiv_pillowPotentialSnd x (hcos (x, y) ⟨hx, hy⟩)).symm
  rw [hL, key]
  simp [pillowPotentialFst, pillowPotentialSnd]
  ring

/-- **The integral of the density over a period square** is `8 π`, twice the area of the unit
sphere: the density has period `π` in the second angle. -/
theorem integral_pillowDensity_period :
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, pillowDensity (x, y) = 8 * π := by
  have h : ∀ x : ℝ, ∫ y in (0 : ℝ)..2 * π, pillowDensity (x, y) =
      2 * ∫ y in (-(π / 2))..π / 2, pillowDensity (x, y) := by
    intro x
    have hper : Function.Periodic (fun y => pillowDensity (x, y)) π := fun y => by
      simp [pillowDensity, cos_add_pi]
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun y => pillowDensity (x, y)) volume a b :=
      fun a b => (continuous_pillowDensity.comp (by fun_prop)).intervalIntegrable a b
    have h1 := hper.intervalIntegral_add_eq 0 (-(π / 2))
    have h2 := hper.intervalIntegral_add_eq π (-(π / 2))
    have e1 : (0 : ℝ) + π = π := zero_add π
    have e2 : π + π = 2 * π := (two_mul π).symm
    have e3 : -(π / 2) + π = π / 2 := by ring
    rw [e1, e3] at h1
    rw [e2, e3] at h2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 π) (hint π (2 * π)), h1, h2,
      two_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pillowDensity_strip]
  ring

/-- The Jacobian of the direction of the pillowcase field, read on `ℝ³`, is `4 π²` times the
density in the angles `2 π x₀` and `2 π x₁`. -/
theorem pillowJacobian_proj (x : EuclideanSpace ℝ (Fin 3)) :
    pillowJacobian (proj x) = 4 * π ^ 2 * pillowDensity (2 * π * x 0, 2 * π * x 1) := by
  obtain ⟨h0, h1⟩ := torusPhase_single_proj_re x
  simp only [pillowJacobian, pillowScale, pillowPhase, pillowDensity, h0, h1]
  ring

/-- **The direction of the pillowcase field has degree two**: the integral of its Jacobian
`n · (e 0 n × e 1 n)` over the flat three-torus, for the Haar measure of mass one, is `8 π`,
twice the area of the unit sphere. -/
theorem integral_pillowJacobian : ∫ q, pillowJacobian q ∂haar 3 = 8 * π := by
  have hG : Continuous fun p : ℝ × ℝ => 4 * π ^ 2 * pillowDensity (2 * π * p.1, 2 * π * p.2) :=
    continuous_const.mul (continuous_pillowDensity.comp (by fun_prop))
  have hs : ∀ s : ℝ, ∫ t in (0 : ℝ)..1, 4 * π ^ 2 * pillowDensity (2 * π * s, 2 * π * t) =
      2 * π * ∫ Y in (0 : ℝ)..2 * π, pillowDensity (2 * π * s, Y) := by
    intro s
    have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun Y => pillowDensity (2 * π * s, Y)) (2 * π)
    rw [mul_zero, mul_one] at h
    rw [← h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun X => ∫ Y in (0 : ℝ)..2 * π, pillowDensity (X, Y)) (2 * π)
  rw [mul_zero, mul_one] at h
  rw [integral_haar_eq_integral_unitBox continuous_pillowJacobian.aestronglyMeasurable]
  simp_rw [pillowJacobian_proj]
  rw [integral_unitBox_three_eq hG, ← integral_pillowDensity_period]
  simp_rw [hs]
  rw [← h, ← intervalIntegral.integral_const_mul]

end SeibergWitten
