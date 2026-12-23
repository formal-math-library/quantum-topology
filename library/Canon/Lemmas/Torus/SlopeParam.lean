/-
The slope curves of the torus as periodic smooth curves.
-/
import Canon.Lemmas.Torus.CircleCurve
import Canon.Lemmas.Manifold.CircleVelocity
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The slope curves of the torus as periodic smooth curves

The curve of slope `(p, q)` on the torus `Circle × Circle` is the image of
`z ↦ (z ^ p, z ^ q)`.  Framed links and their isotopies are described by maps of the real line of
period `1`, so this file gives the curve in that form:
`Torus.slopeParam p q t = (exp (2π i p t), exp (2π i q t))`.

## Main results

* `Torus.range_slopeParam`: the image of `Torus.slopeParam p q` is the image of
  `z ↦ (z ^ p, z ^ q)`.
* `Torus.contMDiff_slopeParam`, `Torus.periodic_slopeParam`: it is smooth of period `1`.
* `Torus.mfderiv_slopeParam_ne_zero`: it is an immersion unless `p = q = 0`.
* `Torus.slopeParam_eq_iff`: for coprime `p`, `q` two parameters give the same point exactly when
  they differ by an integer.
-/

open scoped Manifold ContDiff Real

namespace Torus

/-- The slope-`(p, q)` curve of the torus, as a map of the real line of period `1`:
`t ↦ (exp (2π i p t), exp (2π i q t))`. -/
noncomputable def slopeParam (p q : ℤ) (t : ℝ) : Circle × Circle :=
  (Circle.exp (2 * π * p * t), Circle.exp (2 * π * q * t))

/-- `Torus.slopeParam p q t` is the image of `exp (2π i t)` under `z ↦ (z ^ p, z ^ q)`. -/
theorem slopeParam_eq (p q : ℤ) (t : ℝ) :
    slopeParam p q t = (Circle.exp (2 * π * t) ^ p, Circle.exp (2 * π * t) ^ q) := by
  have h : ∀ n : ℤ, 2 * π * n * t = n * (2 * π * t) := fun n => by ring
  simp only [slopeParam, h, Circle.exp_intCast_mul]

/-- The image of `Torus.slopeParam p q` is the image of the circle under
`z ↦ (z ^ p, z ^ q)`. -/
theorem range_slopeParam (p q : ℤ) :
    Set.range (slopeParam p q) = Set.range fun z : Circle => (z ^ p, z ^ q) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * π * t), (slopeParam_eq p q t).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine ⟨s / (2 * π), ?_⟩
    rw [slopeParam_eq]
    have h : 2 * π * (s / (2 * π)) = s := by
      field_simp
    rw [h]

/-- `Torus.slopeParam p q` has period `1`. -/
theorem periodic_slopeParam (p q : ℤ) : Function.Periodic (slopeParam p q) 1 := by
  intro t
  rw [slopeParam_eq, slopeParam_eq]
  have h : Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := by
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  rw [h]

/-- `Torus.slopeParam p q` is smooth. -/
theorem contMDiff_slopeParam (p q : ℤ) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (slopeParam p q) := by
  have hlin : ∀ c : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => c * t :=
    fun c => (contDiff_const.mul contDiff_id).contMDiff
  exact (contMDiff_circleExp.comp (hlin (2 * π * p))).prodMk
    (contMDiff_circleExp.comp (hlin (2 * π * q)))

/-- The differential of `t ↦ exp (i c t)` sends `1` to `c` times the velocity of `exp`. -/
theorem mfderiv_circleExp_comp_mul (c t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (c * t)) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1)) = c • Manifold.circleExpVelocity (c * t) := by
  have hlin : HasDerivAt (fun t : ℝ => c * t) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hlin' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c * t) t
      (ContinuousLinearMap.toSpanSingleton ℝ c) := hlin.hasFDerivAt.hasMFDerivAt
  have hexp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (c * t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (c * t)) :=
    (Manifold.mdifferentiableAt_circleExp (c * t)).hasMFDerivAt
  have hcomp : (fun t : ℝ => Circle.exp (c * t)) = Circle.exp ∘ fun t : ℝ => c * t := rfl
  rw [hcomp, (hexp.comp t hlin').mfderiv]
  change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (c * t)
    (ContinuousLinearMap.toSpanSingleton ℝ c (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact Manifold.mfderiv_circleExp_apply (c * t) c

/-- Unless `p = q = 0`, the curve `Torus.slopeParam p q` is an immersion: its differential
vanishes at no time. -/
theorem mfderiv_slopeParam_ne_zero {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (slopeParam p q) t ≠ 0 := by
  have hd : ∀ c : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (c * t)) t :=
    fun c => ((contMDiff_circleExp (m := 1)).comp
      ((contDiff_const.mul contDiff_id).contMDiff (f := fun t : ℝ => c * t))).mdifferentiableAt
        one_ne_zero
  have hval : ∀ n : ℤ, n ≠ 0 → (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
      (fun t : ℝ => Circle.exp (2 * π * n * t)) t (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro n hn
    rw [mfderiv_circleExp_comp_mul]
    have hc : 2 * π * (n : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
    exact smul_ne_zero hc (Manifold.circleExpVelocity_ne_zero _)
  intro h0
  have hprod : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (slopeParam p q) t =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * p * t)) t).prod
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * q * t)) t) :=
    mfderiv_prodMk (hd (2 * π * p)) (hd (2 * π * q))
  have h1 : ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * p * t)) t).prod
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * q * t)) t)) (1 : ℝ) = 0 := by
    rw [← hprod, h0]
    rfl
  rcases h with hp | hq
  · exact hval p hp (congrArg Prod.fst h1)
  · exact hval q hq (congrArg Prod.snd h1)

/-- For coprime `p` and `q`, two parameters give the same point of the slope-`(p, q)` curve
exactly when they differ by an integer. -/
theorem slopeParam_eq_iff {p q : ℤ} (h : IsCoprime p q) {t t' : ℝ} :
    slopeParam p q t = slopeParam p q t' ↔ ∃ k : ℤ, t' = t + k := by
  constructor
  · intro heq
    rw [slopeParam_eq, slopeParam_eq] at heq
    have h1 : Circle.exp (2 * π * t) = Circle.exp (2 * π * t') := slopeMap_injective h heq
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨-m, ?_⟩
    have hpi : (2 * π) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have h2 : 2 * π * t = 2 * π * (t' + m) := by rw [hm]; ring
    have h3 : t = t' + m := mul_left_cancel₀ hpi h2
    rw [h3]
    push_cast
    ring
  · rintro ⟨k, rfl⟩
    have := (periodic_slopeParam p q).int_mul k t
    simpa [add_comm] using this.symm

end Torus
