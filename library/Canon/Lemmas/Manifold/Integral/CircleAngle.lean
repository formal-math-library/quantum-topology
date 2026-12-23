/-
The integral over the unit circle of the angular form of a circle-valued function.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CirclePeriod
import Canon.Lemmas.Manifold.Integral.Circle
import Canon.Manifold.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The angular form of a circle-valued function on the unit circle

* `Manifold.exists_angle_integral_circle`: for a continuously differentiable function `F` of
  modulus one on the unit circle, the integral over the circle, with its counterclockwise
  orientation, of `a` times the one-form `(1 / 2π) Im (conj F dF)` is `a` times the increment
  along the loop `Manifold.circleLoop` of an angle function of `F`.
-/

open scoped Manifold ContDiff Real
open MeasureTheory

noncomputable section

namespace Manifold

/-- For a continuously differentiable function `F` of modulus one on the unit circle, let `η`
be `a` times the one-form `(1 / 2π) Im (conj F dF)`, given by its values on the velocity of the
rotation.  Then `F` has a continuous angle function `θ` along the loop `Manifold.circleLoop`, and
the integral of `η` over the circle, with its counterclockwise orientation, is `a` times the
increment of `θ`. -/
theorem exists_angle_integral_circle {F : Circle → ℂ} (hF : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 F)
    (h1 : ∀ x, ‖F x‖ = 1) (a : ℝ)
    (η : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hη : ∀ x, η x (fun _ => Surface.circleTangent x) =
      a * ((2 * π)⁻¹ * (starRingEnd ℂ (F x) * circleDeriv F x).im)) :
    ∃ θ : C(stdSimplex ℝ (Fin 2), ℝ),
      (∀ s, F (circleLoop s) = Complex.exp (2 * π * θ s * Complex.I)) ∧
        _root_.Manifold.integral (𝓡 1) Surface.circleOrientation η =
          a * (θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0)) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t => F (Circle.exp t) := ⟨_, rfl⟩
  have hgs : ContDiff ℝ 1 g := by
    rw [hg]
    exact contMDiff_iff_contDiff.1 (hF.comp contMDiff_circleExp)
  have hgd : ∀ t, deriv g t = circleDeriv F (Circle.exp t) := by
    intro t
    rw [hg]
    exact deriv_comp_circleExp hF t
  obtain ⟨Θ, hΘc, hΘ, hΘi⟩ := exists_angle_of_norm_eq_one hgs (fun t => by rw [hg]; exact h1 _)
  obtain ⟨f, hf⟩ : ∃ f : Circle → ℝ, f = fun x =>
      a * ((2 * π)⁻¹ * (starRingEnd ℂ (F x) * circleDeriv F x).im) := ⟨_, rfl⟩
  have hfe : ∀ t, f (Circle.exp t) =
      a * ((2 * π)⁻¹ * (starRingEnd ℂ (g t) * deriv g t).im) := by
    intro t
    rw [hgd t, hf, hg]
  have hfc : Continuous f := by
    have hq : Topology.IsQuotientMap (Circle.exp : ℝ → Circle) :=
      (isLocalDiffeomorph_circleExp (n := 1)).isOpenMap.isQuotientMap Circle.exp.continuous
        Circle.exp_surjective
    rw [hq.continuous_iff]
    have h2 : f ∘ Circle.exp = fun t => a * ((2 * π)⁻¹ * (starRingEnd ℂ (g t) * deriv g t).im) :=
      funext hfe
    rw [h2]
    exact continuous_const.mul (continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp hgs.continuous).mul (hgs.continuous_deriv le_rfl))))
  have hint : _root_.Manifold.integral (𝓡 1) Surface.circleOrientation η =
      ∫ t in (-π)..π, f (Circle.exp t) := by
    have hη' : η = fun x => f x • circleAngleForm x := by
      funext x
      have h2 : f x = η x (fun _ => Surface.circleTangent x) := by
        rw [hf]
        exact (hη x).symm
      rw [h2]
      exact eq_smul_circleAngleForm x (η x)
    have hk : 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := finrank_euclideanSpace_fin.symm
    rw [hη']
    unfold _root_.Manifold.integral
    rw [dif_pos hk]
    exact chartSum_circle f hfc hk (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1)))
      (chartPartition (𝓡 1) Circle).1.toPartitionOfUnity id (chartPartition_isSubordinate (𝓡 1))
  have hper : Function.Periodic (fun t => f (Circle.exp t)) (2 * π) := fun t => by
    show f (Circle.exp (t + 2 * π)) = f (Circle.exp t)
    rw [Circle.periodic_exp t]
  have h3 := hper.intervalIntegral_add_eq (-π) 0
  have h4 : -π + 2 * π = π := by ring
  rw [h4, zero_add] at h3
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
  · show _ = a * (Θ (2 * π * ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) :
      Fin 2 → ℝ) 1) - Θ (2 * π * ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) :
        stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1))
    rw [h6, h7, mul_one, mul_zero, hΘi 0 (2 * π), hint, h3]
    simp_rw [hfe]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end Manifold
