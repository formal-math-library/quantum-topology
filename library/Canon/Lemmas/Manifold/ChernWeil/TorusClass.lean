/-
The class of the curvature of a line bundle on the flat four-torus.
-/
import Canon.Lemmas.Links3.Manifold.WedgeRing
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Canon.Lemmas.Manifold.ChernWeil.LineClass
import Canon.Lemmas.Manifold.HermitianLineConnection.TorusBundle

/-!
# Line bundles on the torus with non-zero classes

* `Manifold.FlatTorus.mk_power_one_ne_zero`, `Manifold.FlatTorus.mk_power_two_ne_zero`: the class of
  the curvature `a dx₀ ∧ dx₁ + b dx₂ ∧ dx₃` and that of its square are not zero if `a b ≠ 0`.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)

/-- The first power of a two-form. -/
theorem formPower_one : formPower w 1 = w :=
  funext fun x => ContinuousAlternatingMap.ext fun v =>
    Published3.WedgeRing.one_wedgeAt (E := E) (w x) v

/-- The second power of a two-form. -/
theorem formPower_two : formPower w 2 = Manifold.wedgeForms w w := by
  have h : formPower w 2 = Manifold.wedgeForms (formPower w 1) w := rfl
  rw [h, formPower_one]

end ChernWeil

namespace Manifold.FlatTorus

variable {a b : ℤ} {L : HermitianLineConnection (𝓡 4) (FlatTorus 4)}

/-- The integral of the square of the curvature does not vanish. -/
theorem two_mul_ne_zero (hab : a * b ≠ 0) : 2 * (a : ℝ) * b ≠ 0 := by
  rw [mul_assoc, ← Int.cast_mul]
  exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 hab)

/-- **The class of the curvature of a line bundle on the torus** is not zero. -/
theorem mk_power_one_ne_zero (hL : L.HasCurvature (lineCurvature a b)) (hab : a * b ≠ 0) :
    (Submodule.Quotient.mk (hL.power 1) : deRhamCohomology (𝓡 4) (FlatTorus 4) (2 * 1)) ≠ 0 := by
  intro h
  obtain ⟨γ, hγ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have h1 : extDeriv (𝓡 4) γ.1 = lineCurvature a b := hγ.trans (ChernWeil.formPower_one _)
  have h2 := CechDeRham.integral_wedgeForms_extDeriv_left (orientation 4) γ.2
    hL.isSmoothForm hL.extDeriv_eq_zero
  rw [h1, integral_wedgeForms_lineCurvature] at h2
  exact two_mul_ne_zero hab h2

/-- The class of its square is not zero. -/
theorem mk_power_two_ne_zero (hL : L.HasCurvature (lineCurvature a b)) (hab : a * b ≠ 0) :
    (Submodule.Quotient.mk (hL.power 2) : deRhamCohomology (𝓡 4) (FlatTorus 4) (2 * 2)) ≠ 0 := by
  intro h
  obtain ⟨γ, hγ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have h1 : extDeriv (𝓡 4) γ.1 = wedgeForms (lineCurvature a b) (lineCurvature a b) :=
    hγ.trans (ChernWeil.formPower_two _)
  have h2 := integral_extDeriv_eq_zero (orientation 4) finrank_euclideanSpace_fin.symm γ.2
  rw [h1, integral_wedgeForms_lineCurvature] at h2
  exact two_mul_ne_zero hab h2

end Manifold.FlatTorus
