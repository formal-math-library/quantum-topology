/-
Unitary transvections make two isotropic subspaces meet in as little as possible.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Transvections and the intersection of two isotropic subspaces

Let `h` be a sesquilinear form on a complex vector space, `e` a linear functional and `v` an
isotropic vector with `h (x, v) = κ e(x)` on an isotropic subspace `L₁`, for an imaginary number
`κ ≠ 0`.  The transvections `x ↦ x + r e(x) v`, with `r` real, move `L₁` so that it meets a second
isotropic subspace only in the common vectors on which `e` vanishes, for all values of `r` but zero
and at most one other.

## Main results

* `ComparisonTheorems.Walker.exists_map_transvection_inf_eq`: the intersection after the transvection.
-/

open Module
open scoped ComplexConjugate

namespace ComparisonTheorems.Walker

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {e : Dual ℂ V} {v : V}
  {κ : ℂ} {L₁ L₂ : Submodule ℂ V}

/-- After a transvection with parameter `r` two isotropic subspaces have only the common vectors on
which the functional vanishes, unless `r` is zero or equal to one exceptional number. -/
theorem exists_map_transvection_inf_eq (hκ₀ : κ ≠ 0) (hκ : conj κ = -κ)
    (hv : ∀ x ∈ L₁, h x v = κ * e x) (hv' : ∀ x ∈ L₁, h v x = conj (κ * e x)) (hvv : h v v = 0)
    (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, h x y = 0) (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, h x y = 0) :
    ∃ s : ℝ, ∀ r : ℝ, r ≠ 0 → r ≠ s →
      L₁.map (LinearMap.transvection e ((r : ℂ) • v)) ⊓ L₂ = L₁ ⊓ L₂ ⊓ LinearMap.ker e := by
  -- it is enough that `e` vanishes on the vectors that are moved into the second subspace
  suffices H : ∃ s : ℝ, ∀ r : ℝ, r ≠ 0 → r ≠ s → ∀ x ∈ L₁, x + e x • (r : ℂ) • v ∈ L₂ → e x = 0 by
    obtain ⟨s, hs⟩ := H
    refine ⟨s, fun r hr hrs => le_antisymm ?_ ?_⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, hx₂⟩
      rw [LinearMap.transvection.apply] at hx₂ ⊢
      have h0 := hs r hr hrs x hx hx₂
      rw [h0, zero_smul, add_zero] at hx₂ ⊢
      exact ⟨⟨hx, hx₂⟩, h0⟩
    · rintro x ⟨⟨hx₁, hx₂⟩, hx⟩
      exact ⟨⟨x, hx₁, by simp [LinearMap.transvection.apply, LinearMap.mem_ker.1 hx]⟩, hx₂⟩
  by_cases hW : ∃ u ∈ L₁ ⊓ L₂, e u ≠ 0
  · obtain ⟨u, ⟨hu₁, hu₂⟩, hu⟩ := hW
    refine ⟨0, fun r hr _ x hx hx₂ => ?_⟩
    have h0 := h₂ _ hx₂ u hu₂
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h₁ x hx u hu₁, hv' u hu₁, zero_add, map_mul] at h0
    simpa [hκ₀, hu, hr] using h0
  · push Not at hW
    by_cases hs : ∃ s : ℝ, s ≠ 0 ∧ ∃ x ∈ L₁, x + e x • (s : ℂ) • v ∈ L₂ ∧ e x ≠ 0
    · obtain ⟨s, -, x, hx, hx₂, hex⟩ := hs
      refine ⟨s, fun r _ hrs y hy hy₂ => by_contra fun hey => hrs ?_⟩
      have h0 := h₂ _ hy₂ _ hx₂
      simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, h₁ y hy x hx, hv y hy, hv' x hx, hvv, map_mul, Complex.conj_ofReal, hκ] at h0
      have h1 : e y * conj (e x) * κ * ((s : ℂ) - r) = 0 := by linear_combination h0
      have h2 : (s : ℂ) - r = 0 := by simpa [hey, hex, hκ₀] using h1
      exact_mod_cast (sub_eq_zero.1 h2).symm
    · push Not at hs
      exact ⟨0, fun r hr _ x hx hx₂ => hs r hr x hx hx₂⟩

end ComparisonTheorems.Walker
