/-
The Beltrami equation of one-forms: uniqueness and dependence on parameters.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Space
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Dependence of closed forms on the Beltrami coefficient

For a coefficient with `|μ| ≤ c < 1` the operator `1 - μ T`, `T` the reflection, is invertible.
So a closed form with parts `∂u + N k` and `∂̄u + k̄` is determined by
`σ = (∂̄u + k̄) - μ (∂u + N k)`, and where `μ` and `σ` depend smoothly on a parameter, so do the two
parts in the energy space.

## Main definitions

* `FarTopology.Beltrami.solution`: the inverse operator.

## Main results

* `FarTopology.Beltrami.parts_eq_solution`: uniqueness.
* `FarTopology.Beltrami.contDiffAt_solution`: smooth dependence.
-/

namespace FarTopology.Beltrami

open Complex StableMappingClass.Moduli RiemannSurface Set UniformSpace
open scoped ComplexConjugate ContDiff

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {N : holomorphicOneForms X →ₗ[ℝ] holomorphicOneForms X}

/-- The inverse of `1 - M T`, for an operator `M` and the reflection `T`. -/
def solution (N : holomorphicOneForms X →ₗ[ℝ] holomorphicOneForms X)
    (M : EnergySpace X →L[ℝ] EnergySpace X) : EnergySpace X →L[ℝ] EnergySpace X :=
  Ring.inverse (1 - M * reflection N)

/-- The product of an operator of norm less than one with the reflection has norm less than
one. -/
theorem norm_mul_reflection_lt (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1)
    {M : EnergySpace X →L[ℝ] EnergySpace X} (hM : ‖M‖ < 1) : ‖M * reflection N‖ < 1 := by
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg M) ?_) hM
  exact (reflection N).opNorm_le_bound zero_le_one fun x => by
    simpa using norm_reflection_apply_le hN x

/-- `1 - M T` is invertible. -/
theorem isUnit_one_sub_mul_reflection (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1)
    {M : EnergySpace X →L[ℝ] EnergySpace X} (hM : ‖M‖ < 1) : IsUnit (1 - M * reflection N) :=
  isUnit_one_sub_of_norm_lt_one (R := EnergySpace X →L[ℝ] EnergySpace X)
    (norm_mul_reflection_lt hN hM)

/-- **Uniqueness**: the part `∂̄u + k̄` of a closed form is the solution for the form
`(∂̄u + k̄) - μ (∂u + N k)`. -/
theorem parts_eq_solution (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1)
    {μ : atlas ℂ X → ℂ → ℂ} (hμ : IsCoefficient μ) {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (hb : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ‖μ e z‖ ≤ c)
    (w : smoothFunctions X × holomorphicOneForms X) (σ : EnergyForm X)
    (h : σ.coeff = fun e z =>
      dbar w.1.1 e z + conj (w.2.1 e z) - μ e z * (del w.1.1 e z + (N w.2).1 e z)) :
    (parts w : EnergySpace X) = solution N (multiplication hμ) σ := by
  have hu := isUnit_one_sub_mul_reflection hN ((norm_multiplication_le hμ hc hb).trans_lt hc1)
  have e : σ = parts w - multiplicationAux hμ (otherPart N w) := by
    refine eq_sub_of_add_eq (EnergyForm.ext (funext fun e => funext fun z => ?_))
    simp [multiplicationAux, h]
  have key : (1 - multiplication hμ * reflection N) (parts w : EnergySpace X) = σ := by
    rw [sub_apply, mul_apply_eq_comp, reflection_parts hN,
      multiplication_coe hμ hc hb, one_apply_eq_self, ← Completion.coe_sub, e]
  rw [← key, solution, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu,
    one_apply_eq_self]

/-- Inversion is smooth at an invertible element. -/
theorem contDiffAt_inverse_of_isUnit {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [HasSummableGeomSeries R] {n : WithTop ℕ∞} {r : R} (h : IsUnit r) :
    ContDiffAt ℝ n Ring.inverse r := by
  obtain ⟨u, rfl⟩ := h
  exact contDiffAt_ringInverse ℝ u

/-- **Smooth dependence on parameters** of the solution. -/
theorem contDiffAt_solution {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1) {n : WithTop ℕ∞}
    {M : P → EnergySpace X →L[ℝ] EnergySpace X} {σ : P → EnergySpace X} {p : P}
    (hM : ContDiffAt ℝ n M p) (hp : ‖M p‖ < 1) (hσ : ContDiffAt ℝ n σ p) :
    ContDiffAt ℝ n (fun q => solution N (M q) (σ q)) p := by
  have h₁ : ContDiffAt ℝ n (fun q => 1 - M q * reflection N) p :=
    contDiffAt_const.sub (hM.clm_comp (contDiffAt_const (c := reflection N)))
  have h₂ := contDiffAt_inverse_of_isUnit (R := EnergySpace X →L[ℝ] EnergySpace X) (n := n)
    (isUnit_one_sub_mul_reflection hN hp)
  have h : ContDiffAt ℝ n (fun q => Ring.inverse (1 - M q * reflection N)) p :=
    ContDiffAt.comp (g := Ring.inverse) p h₂ h₁
  exact h.clm_apply hσ

end

end FarTopology.Beltrami
