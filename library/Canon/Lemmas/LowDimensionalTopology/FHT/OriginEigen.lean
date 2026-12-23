/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.OriginSplitting

/-!
# The character of an eigenvector of the maximal torus

A continuous representation of the group whose values on the maximal torus have a common
eigenvector gives a continuous character of the torus, the one of the eigenvector.

## Main results

* `LowDimensionalTopology.FHT.exists_torusCharacter`: the character.
-/

open Function Set Metric QuantumGroup LieAlgebra LieAlgebra.IsKilling LieStrata KTheory
  KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LowDimensionalTopology.FHT

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  {ι : Type*} [Fintype ι] {B : LieAlgebra.Basis ι H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame (matrixSubmonoid G) φ B θ)
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

include hF

/-- An eigenvector of a splitting given by a representation of the group gives a continuous
character of the maximal torus. -/
theorem exists_torusCharacter {π : G →* unitary (K →L[ℂ] K)}
    (hπc : ∀ v : K, Continuous fun g => (π g : K →L[ℂ] K) v) {x₀ : K} (hx₀ : ‖x₀‖ = 1)
    {μ : ι → ℤ}
    (heig : ∀ y, (π (hF.torusElement y) : K →L[ℂ] K) x₀ = (weightExp μ y : ℂ) • x₀) :
    ∃ ν : hF.torusGroup →* ℂ, Continuous ν ∧
      (∀ g : hF.torusGroup, (π g : K →L[ℂ] K) x₀ = ν g • x₀) ∧
      ∀ y, ν ⟨hF.torusElement y, hF.torusElement_mem y⟩ = weightExp μ y := by
  let f : hF.torusGroup → ℂ := fun g => ⟪x₀, (π g : K →L[ℂ] K) x₀⟫_ℂ
  have hin : ⟪x₀, x₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx₀]; simp
  have hmul : ∀ g : hF.torusGroup, (π g : K →L[ℂ] K) x₀ = f g • x₀ := fun g => by
    obtain ⟨y, hy⟩ := g.2
    have h := heig y
    rw [hy] at h
    rw [h]
    show _ = ⟪x₀, (π (g : G) : K →L[ℂ] K) x₀⟫_ℂ • x₀
    rw [h, inner_smul_right, hin, mul_one]
  refine ⟨⟨⟨f, ?_⟩, fun g g' => ?_⟩, ?_, hmul, fun y => ?_⟩
  · show ⟪x₀, (π ((1 : hF.torusGroup) : G) : K →L[ℂ] K) x₀⟫_ℂ = 1
    simp [hx₀]
  · show ⟪x₀, (π ((g * g' : hF.torusGroup) : G) : K →L[ℂ] K) x₀⟫_ℂ = f g * f g'
    rw [Subgroup.coe_mul, map_mul, Submonoid.coe_mul, mul_apply_eq_comp, hmul, map_smul, hmul,
      smul_smul, inner_smul_right, hin, mul_one, mul_comm]
  · exact (innerSL ℂ x₀).continuous.comp ((hπc x₀).comp continuous_subtype_val)
  · show ⟪x₀, (π (hF.torusElement y) : K →L[ℂ] K) x₀⟫_ℂ = _
    rw [heig, inner_smul_right, hin, mul_one]

end LowDimensionalTopology.FHT

end
