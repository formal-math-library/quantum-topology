/-
Circle-valued functions on the unit circle: angle functions, the derivative along the rotation,
and the winding number as a homomorphism on the first homology group.
-/
import Canon.Lemmas.CWComplex.CircleRing
import Canon.Lemmas.Manifold.CircleAngle
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Surface.Torus
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Winding of circle-valued functions on the unit circle

* `Manifold.wedgeOne_mul_constOfIsEmpty_apply`: the wedge product of a real one-form and a real
  function.
* `Manifold.circleLoop`: the loop `t ↦ exp (2 π i t)`, `0 ≤ t ≤ 1`, as a singular one-simplex of
  the unit circle.
* `Manifold.circleDeriv`, `Manifold.circleDeriv_coe`: the derivative of a complex function on
  the circle along the velocity of the rotation; for the inclusion into `ℂ` it is `i x`.
* `Manifold.exists_angle_circleLoop`: a continuously differentiable function of modulus one on
  the circle has an angle function along `Manifold.circleLoop`, with increment the integral over
  one turn of `(1 / 2π) Im (conj F · F')`.
* `Manifold.exists_windingHom_circle_coe`: there is a homomorphism from the first singular
  homology group of the unit circle to `ℤ` whose value on the class of a loop is the increment
  of an angle function of the loop; on `Manifold.circleLoop` it is `1`.
-/

open scoped Manifold ContDiff Real
open CategoryTheory AlgebraicTopology MeasureTheory

noncomputable section

namespace Manifold

/-- The wedge product of a real one-form `η` and a real function `f`, viewed as a form of degree
zero, is `f` times `η`: on a tangent vector `u` at `x` its value is `f x * η x u`. -/
theorem wedgeOne_mul_constOfIsEmpty_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (f : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x
        (fun _ => u) = f x * η x (fun _ => u) := by
  have hv : (fun _ : Fin 1 => u) = ![u] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [hv, wedgeOne_apply_zero]
  exact mul_comm _ _

/-- The loop `t ↦ exp (2 π i t)`, `0 ≤ t ≤ 1`, which runs once counterclockwise around the unit
circle, as a singular one-simplex: a point of the standard simplex is sent to `exp (2 π i t)`
for `t` its coordinate at the vertex `1`. -/
def circleLoop : C(stdSimplex ℝ (Fin 2), Circle) :=
  ⟨fun s => Circle.exp (2 * π * (s : Fin 2 → ℝ) 1),
    Circle.exp.continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩

theorem circleLoop_apply (s : stdSimplex ℝ (Fin 2)) :
    circleLoop s = Circle.exp (2 * π * (s : Fin 2 → ℝ) 1) := rfl

/-- The loop `Manifold.circleLoop` starts and ends at the same point. -/
theorem circleLoop_vertex :
    circleLoop (stdSimplex.vertex 0) = circleLoop (stdSimplex.vertex 1) := by
  rw [circleLoop_apply, circleLoop_apply]
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  rw [h6, h7, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]

/-- The derivative of a complex function `F` on the unit circle along the velocity of the
counterclockwise rotation `Surface.circleTangent`: the derivative of `t ↦ F (x * exp (i t))` at
`t = 0` when `F` is differentiable. -/
def circleDeriv (F : Circle → ℂ) (x : Circle) : ℂ :=
  mfderiv (𝓡 1) 𝓘(ℝ, ℂ) F x (Surface.circleTangent x)

/-- The derivative of `t ↦ F (exp (i t))` is the derivative of `F` along the velocity of the
rotation. -/
theorem deriv_comp_circleExp {F : Circle → ℂ} (hF : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 F) (t : ℝ) :
    deriv (fun s : ℝ => F (Circle.exp s)) t = circleDeriv F (Circle.exp t) := by
  have hFd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) F (Circle.exp t) :=
    hF.mdifferentiableAt one_ne_zero
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (F ∘ Circle.exp) t =
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) F (Circle.exp t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) :=
    mfderiv_comp t hFd (mdifferentiableAt_circleExp t)
  rw [mfderiv_eq_fderiv] at h2
  have h3 : deriv (fun s : ℝ => F (Circle.exp s)) t = fderiv ℝ (F ∘ Circle.exp) t 1 :=
    fderiv_apply_one_eq_deriv.symm
  have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) = Surface.circleTangent (Circle.exp t) :=
    ((Surface.circleTangent_exp t).trans (one_smul _ _)).symm
  rw [h3, h2]
  exact congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) F (Circle.exp t)) h4

/-- The derivative of the inclusion of the unit circle into `ℂ` along the velocity of the
rotation at `x` is `i x`. -/
theorem circleDeriv_coe (x : Circle) :
    circleDeriv (fun z : Circle => (z : ℂ)) x = Complex.I * x := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective x
  rw [← deriv_comp_circleExp contMDiff_circle_coe t]
  have h1 : (fun s : ℝ => ((Circle.exp s : Circle) : ℂ)) =
      fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) := by
    funext s
    rw [Circle.coe_exp]
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * (1 * Complex.I)) t :=
    (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp
  rw [h1, h2.deriv, Circle.coe_exp]
  ring

/-- A continuously differentiable function `F` of modulus one on the unit circle has a continuous
angle function `θ` along the loop `Manifold.circleLoop`, and the increment of `θ` is the integral
over one turn of `(1 / 2π) Im (conj F · F')`, for the derivative `F'` of `F` along the velocity
of the rotation. -/
theorem exists_angle_circleLoop {F : Circle → ℂ} (hF : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 F)
    (h1 : ∀ x, ‖F x‖ = 1) :
    ∃ θ : C(stdSimplex ℝ (Fin 2), ℝ),
      (∀ s, F (circleLoop s) = Complex.exp (2 * π * θ s * Complex.I)) ∧
        θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) =
          (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
            (starRingEnd ℂ (F (Circle.exp t)) * circleDeriv F (Circle.exp t)).im := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t => F (Circle.exp t) := ⟨_, rfl⟩
  have hgs : ContDiff ℝ 1 g := by
    rw [hg]
    exact contMDiff_iff_contDiff.1 (hF.comp contMDiff_circleExp)
  have hgd : ∀ t, deriv g t = circleDeriv F (Circle.exp t) := by
    intro t
    rw [hg]
    exact deriv_comp_circleExp hF t
  obtain ⟨Θ, hΘc, hΘ, hΘi⟩ := exists_angle_of_norm_eq_one hgs (fun t => by rw [hg]; exact h1 _)
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  refine ⟨⟨fun s => Θ (2 * π * (s : Fin 2 → ℝ) 1), hΘc.comp
    (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩, fun s => ?_, ?_⟩
  · have h5 := hΘ (2 * π * (s : Fin 2 → ℝ) 1)
    rw [hg] at h5
    exact h5
  · show Θ (2 * π * ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) :
      Fin 2 → ℝ) 1) - Θ (2 * π * ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) :
        stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1) = _
    rw [h6, h7, mul_one, mul_zero, hΘi 0 (2 * π)]
    simp_rw [hgd]
    rw [hg]

/-- The winding number on the unit circle: there is a homomorphism from the first singular
homology group of the unit circle to `ℤ` whose value on the class of a loop `σ` is the increment
`θ 1 - θ 0` of any continuous angle function `θ` of the loop, `σ = exp (2 π i θ)`.  Its value on
the class of `Manifold.circleLoop` is `1`. -/
theorem exists_windingHom_circle_coe :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ,
      (∀ (σ : C(stdSimplex ℝ (Fin 2), Circle)) (θ : C(stdSimplex ℝ (Fin 2), ℝ)),
        σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) →
        (∀ s, (σ s : ℂ) = Complex.exp (2 * π * θ s * Complex.I)) →
        (α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) : ℝ) =
            θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0)) ∧
        α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) = 1 := by
  let e : Circle ≃ₜ UnitAddCircle := (AddCircle.homeomorphCircle one_ne_zero).symm
  let h : C(Circle, UnitAddCircle) := ⟨e, e.continuous⟩
  let α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) →+ ℤ :=
    ((UnitAddCircle.homologyOneEquivOfRing ℤ).toLinearMap.toAddMonoidHom).comp
      (HomologicalComplex.homologyMap (singularChainMap ℤ h) 1).hom.toAddMonoidHom
  have key : ∀ (σ : C(stdSimplex ℝ (Fin 2), Circle)) (θ : C(stdSimplex ℝ (Fin 2), ℝ)),
      σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) →
      (∀ s, (σ s : ℂ) = Complex.exp (2 * π * θ s * Complex.I)) →
      (α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ)) : ℝ) =
          θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) := by
    intro σ θ hσ hθ
    have h1 : h.comp σ = UnitAddCircle.coeMap.comp θ := by
      ext s
      show e (σ s) = ((θ s : ℝ) : UnitAddCircle)
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_apply_mk]
      apply Circle.ext
      rw [hθ s, Circle.coe_exp]
      congr 1
      push_cast
      ring
    have h2 : ((θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      have h3 := congrArg (fun τ : C(stdSimplex ℝ (Fin 2), UnitAddCircle) =>
        τ (stdSimplex.vertex 1)) h1
      have h4 := congrArg (fun τ : C(stdSimplex ℝ (Fin 2), UnitAddCircle) =>
        τ (stdSimplex.vertex 0)) h1
      simp only [ContinuousMap.comp_apply] at h3 h4
      rw [hσ] at h4
      exact h3.symm.trans h4
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h2
    have h3 : θ (stdSimplex.vertex 1) = θ (stdSimplex.vertex 0) + k := by
      rw [zsmul_eq_mul, mul_one] at hk
      linarith
    have hc := isCycle_ofSimplex_one ℤ σ hσ.symm
    show ((UnitAddCircle.homologyOneEquivOfRing ℤ
      ((HomologicalComplex.homologyMap (singularChainMap ℤ h) 1).hom
        (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
    rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex, h1,
      UnitAddCircle.homologyOneEquivOfRing_cycleClass ℤ θ k h3, h3]
    simp
  refine ⟨α, key, ?_⟩
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  have h8 := key circleLoop (⟨fun s : stdSimplex ℝ (Fin 2) => (s : Fin 2 → ℝ) 1,
      (continuous_apply 1).comp continuous_subtype_val⟩ : C(stdSimplex ℝ (Fin 2), ℝ))
    circleLoop_vertex (fun s => by
      rw [circleLoop_apply, Circle.coe_exp]
      show Complex.exp (((2 * π * (s : Fin 2 → ℝ) 1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * π * (((s : Fin 2 → ℝ) 1 : ℝ) : ℂ) * Complex.I)
      congr 1
      push_cast
      ring)
  have h9 : (α (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      (singularChainComplexB.ofSimplex ℤ 1 circleLoop)) : ℝ) =
      ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 -
        ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 := h8
  rw [h6, h7, sub_zero] at h9
  exact_mod_cast h9

end Manifold
