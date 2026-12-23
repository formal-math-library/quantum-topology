/-
Products of circle-valued maps and sums of closed one-forms with integral periods.
-/
import Canon.Manifold.Period
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Homotopy.Lifting

/-!
# The class of a product of circle-valued maps

The class in `H¹(X; ℤ) = Hom(H₁(X), ℤ)` of the product of two maps to the unit circle is the sum
of their classes, and on a manifold the angular form of the product of two smooth maps to the
unit circle is the sum of their angular forms.  Hence the sum of two closed one-forms with
integral periods has integral periods, the sums of the periods.

## Main results

* `AlgebraicTopology.exists_angle_stdSimplex`: a continuous map from the standard one-simplex
  to the unit circle is `exp (2 π i θ)` for a continuous real function `θ`.
* `AlgebraicTopology.isWindingHom_mul`: the class of a product is the sum of the classes.
* `Manifold.angularForm_mul`: the angular form of a product of maps of modulus one.
* `Manifold.hasPeriods_add`: periods add.
-/

universe u

open CategoryTheory
open scoped Manifold ContDiff

namespace AlgebraicTopology

/-- Path lifting for the circle: a continuous map from the standard one-simplex to the complex
numbers of modulus one is `exp (2 π i θ)` for a continuous real function `θ` on the simplex. -/
theorem exists_angle_stdSimplex (G : C(stdSimplex ℝ (Fin 2), ℂ)) (h1 : ∀ s, ‖G s‖ = 1) :
    ∃ θ : C(stdSimplex ℝ (Fin 2), ℝ),
      ∀ s, G s = Complex.exp (2 * Real.pi * θ s * Complex.I) := by
  let e := stdSimplexHomeomorphUnitInterval
  let γ : C(unitInterval, Circle) :=
    ⟨fun t => ⟨G (e.symm t), mem_sphere_zero_iff_norm.2 (h1 _)⟩,
      (G.continuous.comp e.symm.continuous).subtype_mk _⟩
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ (Complex.arg (γ 0))
    (Circle.exp_arg (γ 0)).symm
  refine ⟨⟨fun s => Γ (e s) / (2 * Real.pi),
    (Γ.continuous.comp e.continuous).div_const _⟩, fun s => ?_⟩
  have h2 : Circle.exp (Γ (e s)) = γ (e s) := congrFun hΓ (e s)
  have h3 : (γ (e s) : ℂ) = G s := by
    show G (e.symm (e s)) = G s
    rw [e.symm_apply_apply]
  rw [← h3, ← h2, Circle.coe_exp]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  show (Γ (e s) : ℂ) * Complex.I = 2 * Real.pi * ((Γ (e s) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I
  push_cast
  field_simp

variable {X : Type u} [TopologicalSpace X] {F₁ F₂ : X → ℂ}
  {α₁ α₂ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ}

/-- The class of the product of two maps to the unit circle is the sum of their classes. -/
theorem isWindingHom_mul (h₁ : IsWindingHom F₁ α₁) (h₂ : IsWindingHom F₂ α₂) :
    IsWindingHom (fun x => F₁ x * F₂ x) (α₁ + α₂) := by
  refine ⟨h₁.1.mul h₂.1, fun x => ?_, fun σ θ hσ hθ => ?_⟩
  · rw [norm_mul, h₁.2.1, h₂.2.1, mul_one]
  · obtain ⟨θ₁, hθ₁⟩ := exists_angle_stdSimplex
      ⟨fun s => F₁ (σ s), h₁.1.comp σ.continuous⟩ (fun s => h₁.2.1 (σ s))
    have hθ₁' : ∀ s, F₁ (σ s) = Complex.exp (2 * Real.pi * θ₁ s * Complex.I) := hθ₁
    have hθ' : ∀ s, F₁ (σ s) * F₂ (σ s) = Complex.exp (2 * Real.pi * θ s * Complex.I) := hθ
    have hθ₂ : ∀ s, F₂ (σ s) = Complex.exp (2 * Real.pi * (θ - θ₁) s * Complex.I) := by
      intro s
      have hne : F₁ (σ s) ≠ 0 := by
        intro h0
        have h4 := h₁.2.1 (σ s)
        rw [h0, norm_zero] at h4
        exact zero_ne_one h4
      apply mul_left_cancel₀ hne
      rw [hθ' s]
      nth_rewrite 1 [hθ₁' s]
      rw [← Complex.exp_add]
      congr 1
      simp only [ContinuousMap.sub_apply, Complex.ofReal_sub]
      ring
    have e1 := h₁.2.2 σ θ₁ hσ hθ₁'
    have e2 := h₂.2.2 σ (θ - θ₁) hσ hθ₂
    have h4 : (α₁ + α₂) (cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ)) =
        α₁ (cycleClass ℤ (singularChainComplexB ℤ X) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) +
        α₂ (cycleClass ℤ (singularChainComplexB ℤ X) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) := rfl
    rw [h4, Int.cast_add, e1, e2]
    simp only [ContinuousMap.sub_apply]
    ring

end AlgebraicTopology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The angular form of the product of two maps of modulus one, differentiable at a point, is
there the sum of their angular forms. -/
theorem angularForm_mul {F₁ F₂ : M → ℂ} {x : M} (hF₁ : MDifferentiableAt I 𝓘(ℝ, ℂ) F₁ x)
    (hF₂ : MDifferentiableAt I 𝓘(ℝ, ℂ) F₂ x) (h₁ : ‖F₁ x‖ = 1) (h₂ : ‖F₂ x‖ = 1) :
    angularForm I (fun y => F₁ y * F₂ y) x = angularForm I F₁ x + angularForm I F₂ x := by
  obtain ⟨d₁, hd₁⟩ : ∃ d : E →L[ℝ] ℂ, HasMFDerivAt I 𝓘(ℝ, ℂ) F₁ x d := ⟨_, hF₁.hasMFDerivAt⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : E →L[ℝ] ℂ, HasMFDerivAt I 𝓘(ℝ, ℂ) F₂ x d := ⟨_, hF₂.hasMFDerivAt⟩
  have hmul : mfderiv I 𝓘(ℝ, ℂ) (fun y => F₁ y * F₂ y) x = F₁ x • d₂ + F₂ x • d₁ :=
    (hd₁.mul hd₂).mfderiv
  have hc₁ : starRingEnd ℂ (F₁ x) * F₁ x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h₁]
    simp
  have hc₂ : starRingEnd ℂ (F₂ x) * F₂ x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h₂]
    simp
  unfold angularForm
  rw [hmul, hd₁.mfderiv, hd₂.mfderiv]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F₁ x * F₂ x) *
      (F₁ x * d₂ (v 0) + F₂ x * d₁ (v 0))).im =
    (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F₁ x) * d₁ (v 0)).im +
      (2 * Real.pi)⁻¹ * (starRingEnd ℂ (F₂ x) * d₂ (v 0)).im
  have h5 : starRingEnd ℂ (F₁ x * F₂ x) * (F₁ x * d₂ (v 0) + F₂ x * d₁ (v 0)) =
      starRingEnd ℂ (F₁ x) * d₁ (v 0) + starRingEnd ℂ (F₂ x) * d₂ (v 0) := by
    rw [map_mul]
    linear_combination (starRingEnd ℂ (F₂ x) * d₂ (v 0)) * hc₁ +
      (starRingEnd ℂ (F₁ x) * d₁ (v 0)) * hc₂
  rw [h5, Complex.add_im]
  ring

/-- Periods add: the sum of two closed one-forms with integral periods has integral periods,
the sums of the periods. -/
theorem hasPeriods_add {η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    {α₁ α₂ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (h₁ : HasPeriods I η₁ α₁) (h₂ : HasPeriods I η₂ α₂) :
    HasPeriods I (fun x => η₁ x + η₂ x) (α₁ + α₂) := by
  obtain ⟨F₁, hs₁, hw₁, rfl⟩ := h₁
  obtain ⟨F₂, hs₂, hw₂, rfl⟩ := h₂
  have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => F₁ x * F₂ x :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hs₁.prodMk_space hs₂)
  refine ⟨fun x => F₁ x * F₂ x, hs, AlgebraicTopology.isWindingHom_mul hw₁ hw₂, ?_⟩
  funext x
  exact (angularForm_mul I (hs₁.mdifferentiableAt (by simp)) (hs₂.mdifferentiableAt (by simp))
    (hw₁.2.1 x) (hw₂.2.1 x)).symm

end Manifold
