/-
Changing the differential of a module with a smaller model.
-/
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing

/-!
# Smaller models of changed differentials

Let a module with a differential `D₀` be homotopy equivalent to a module with the differential zero.
If the differential changes to `D`, and the operator `1 - h (D - D₀)` is invertible for the homotopy
`h`, then the module is homotopy equivalent to the smaller one with a new differential.

## Main results

* `MonopoleFloer.exists_inverse_one_sub`: the inverse of `1 - N` for a nilpotent operator `N`.
* `MonopoleFloer.comp_eq_of_changed_differential`: the maps between the two modules.
* `MonopoleFloer.comp_sub_id_of_sq_eq_zero`: the second homotopy.
-/

namespace MonopoleFloer

/-- The identities of a changed differential in a ring. The element `B` is the inverse of
`1 - h (D - D₀)`. -/
private theorem ring_eq {A : Type*} [Ring A] {D₀ D h B E : A} (h0 : D₀ * D₀ = 0) (hD : D * D = 0)
    (hE : E = 1 + D₀ * h + h * D₀) (hB : B * (1 - h * (D - D₀)) = 1)
    (hB' : (1 - h * (D - D₀)) * B = 1) :
    D * B = B * D₀ + B * E * (D - D₀) * B ∧
      (1 + (D - D₀) * B * h) * D =
        D₀ * (1 + (D - D₀) * B * h) + (D - D₀) * B * E * (1 + (D - D₀) * B * h) ∧
      B * E * (1 + (D - D₀) * B * h) - 1 = D * (B * h) + B * h * D := by
  obtain ⟨T, hT⟩ : ∃ T, T = D - D₀ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + T * B * h := ⟨_, rfl⟩
  rw [← hT] at hB hB' ⊢
  rw [← hC]
  have hDD : D * D - D₀ * D₀ = 0 := by rw [h0, hD, sub_zero]
  have hB1 : B * h * T = B - 1 := by
    rw [← hB]
    noncomm_ring
  have hB2 : h * T * B = B - 1 := by
    rw [← hB']
    noncomm_ring
  have hC1 : C * (1 - T * h) = 1 := by
    have h1 : C * (1 - T * h) = 1 - T * h + T * B * h - T * (B * h * T) * h := by
      rw [hC]
      noncomm_ring
    rw [h1, hB1]
    noncomm_ring
  have hC2 : (1 - T * h) * C = 1 := by
    have h1 : (1 - T * h) * C = 1 - T * h + T * B * h - T * (h * T * B) * h := by
      rw [hC]
      noncomm_ring
    rw [h1, hB2]
    noncomm_ring
  have hCT : C * T = T * B := by
    have h1 : C * T = T + T * (B * h * T) := by
      rw [hC]
      noncomm_ring
    rw [h1, hB1]
    noncomm_ring
  have hhC : h * C = B * h := by
    have h1 : h * C = h + h * T * B * h := by
      rw [hC]
      noncomm_ring
    rw [h1, hB2]
    noncomm_ring
  refine ⟨?_, ?_, ?_⟩
  · have h2 : (1 - h * T) * D = D₀ * (1 - h * T) + E * T - h * (D * D - D₀ * D₀) := by
      rw [hE, hT]
      noncomm_ring
    calc D * B = B * ((1 - h * T) * D) * B := by rw [← mul_assoc, hB, one_mul]
      _ = B * D₀ * ((1 - h * T) * B) + B * E * T * B := by
        rw [h2, hDD]
        noncomm_ring
      _ = _ := by rw [hB', mul_one]
  · have h2 : D * (1 - T * h) = (1 - T * h) * D₀ + T * E - (D * D - D₀ * D₀) * h := by
      rw [hE, hT]
      noncomm_ring
    calc C * D = C * (D * (1 - T * h)) * C := by rw [mul_assoc, mul_assoc, hC2, mul_one]
      _ = C * (1 - T * h) * D₀ * C + C * T * E * C := by
        rw [h2, hDD]
        noncomm_ring
      _ = _ := by rw [hC1, one_mul, hCT]
  · have h2 : E - (1 - h * T) * (1 - T * h) = (1 - h * T) * D * h + h * D * (1 - T * h) +
        h * (D * D - D₀ * D₀) * h := by
      rw [hE, hT]
      noncomm_ring
    calc B * E * C - 1 = B * (E - (1 - h * T) * (1 - T * h)) * C := by
          have h3 : B * (E - (1 - h * T) * (1 - T * h)) * C =
            B * E * C - B * (1 - h * T) * ((1 - T * h) * C) := by noncomm_ring
          rw [h3, hB, hC2, one_mul]
      _ = B * (1 - h * T) * D * (h * C) + B * h * D * ((1 - T * h) * C) := by
        rw [h2, hDD]
        noncomm_ring
      _ = _ := by rw [hB, hC2, hhC, one_mul, mul_one]

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {D : Module.End R M} {p : M →ₗ[R] M'}

/-- **The inverse of `1 - N`** for a nilpotent operator `N`, and its values up to submodules that
`N` preserves. -/
theorem exists_inverse_one_sub {N : Module.End R M} (hN : IsNilpotent N) :
    ∃ B : Module.End R M, B * (1 - N) = 1 ∧ (1 - N) * B = 1 ∧
      ∀ W : Submodule R M, (∀ v ∈ W, N v ∈ W) → ∀ v, N v ∈ W → B v - v ∈ W := by
  obtain ⟨n, hn⟩ := hN
  have h1 : (∑ k ∈ Finset.range n, N ^ k) * (1 - N) = 1 := by
    rw [geom_sum_mul_neg, hn, sub_zero]
  refine ⟨∑ k ∈ Finset.range n, N ^ k, h1, by rw [mul_neg_geom_sum, hn, sub_zero], ?_⟩
  intro W hW v hv
  have h2 := congr($h1 v)
  rw [Module.End.mul_apply, LinearMap.sub_apply, map_sub, Module.End.one_apply] at h2
  rw [sub_eq_of_eq_add' (sub_eq_iff_eq_add.1 h2), LinearMap.sum_apply]
  exact sum_mem fun k _ => Module.End.pow_apply_mem_of_forall_mem k hW _ hv

/-- **Smaller models of changed differentials.** The operator `B` is the inverse of
`1 - h (D - D₀)`. -/
theorem comp_eq_of_changed_differential {D₀ h B : Module.End R M} {i : M' →ₗ[R] M}
    (h0 : D₀ ∘ₗ D₀ = 0) (hD : D ∘ₗ D = 0) (hi : D₀ ∘ₗ i = 0) (hp : p ∘ₗ D₀ = 0)
    (hh : i ∘ₗ p - .id = D₀ ∘ₗ h + h ∘ₗ D₀) (hB : B * (1 - h * (D - D₀)) = 1)
    (hB' : (1 - h * (D - D₀)) * B = 1) :
    let I := B ∘ₗ i
    let H := B * h
    let P := p ∘ₗ (1 + (D - D₀) * H)
    let D' := p ∘ₗ (D - D₀) ∘ₗ I
    D ∘ₗ I = I ∘ₗ D' ∧ P ∘ₗ D = D' ∘ₗ P ∧ I ∘ₗ P - .id = D ∘ₗ H + H ∘ₗ D := by
  intro I H P D'
  have hE : i ∘ₗ p = 1 + D₀ * h + h * D₀ := by
    rw [add_assoc]
    exact (sub_eq_iff_eq_add'.1 hh)
  obtain ⟨h1, h2, h3⟩ := ring_eq h0 hD hE hB hB'
  rw [mul_assoc _ B h] at h2 h3
  refine ⟨?_, ?_, h3⟩
  · have h4 : (D * B) ∘ₗ i = B ∘ₗ (D₀ ∘ₗ i) + I ∘ₗ D' := by
      rw [h1]
      rfl
    rwa [hi, LinearMap.comp_zero, zero_add] at h4
  · have h4 : P ∘ₗ D = (p ∘ₗ D₀) ∘ₗ (1 + (D - D₀) * H) + D' ∘ₗ P := by
      change p ∘ₗ ((1 + (D - D₀) * H) * D) = _
      rw [h2, LinearMap.comp_add]
      rfl
    rwa [hp, LinearMap.zero_comp, zero_add] at h4

/-- If the other composition is the identity up to an operator of square zero, it is homotopic to
the identity, and the square of the new differential is zero. -/
theorem comp_sub_id_of_sq_eq_zero {H : Module.End R M} {I : M' →ₗ[R] M} {D' : Module.End R M'}
    (hD : D ∘ₗ D = 0) (hI : D ∘ₗ I = I ∘ₗ D') (hp : p ∘ₗ D = D' ∘ₗ p)
    (hH : I ∘ₗ p - .id = D ∘ₗ H + H ∘ₗ D) (hn : (p ∘ₗ I - .id) ∘ₗ (p ∘ₗ I - .id) = 0) :
    p ∘ₗ I - .id = D' ∘ₗ (p ∘ₗ H ∘ₗ I) + (p ∘ₗ H ∘ₗ I) ∘ₗ D' ∧ D' ∘ₗ D' = 0 := by
  have h1 : p ∘ₗ (I ∘ₗ p - .id) ∘ₗ I = p ∘ₗ I - .id := by
    rw [← add_zero (p ∘ₗ I - .id), ← hn]
    ext v
    simp
  refine ⟨?_, ?_⟩
  · rw [← h1, hH, LinearMap.add_comp, LinearMap.comp_add]
    refine congrArg₂ _ ?_ ?_
    · change (p ∘ₗ D) ∘ₗ H ∘ₗ I = _
      rw [hp]
      rfl
    · change p ∘ₗ H ∘ₗ (D ∘ₗ I) = _
      rw [hI]
      rfl
  · have h2 : (D' ∘ₗ D') ∘ₗ (p ∘ₗ I) = 0 := by
      change D' ∘ₗ (D' ∘ₗ p) ∘ₗ I = 0
      rw [← hp]
      change (D' ∘ₗ p) ∘ₗ (D ∘ₗ I) = 0
      rw [← hp]
      change p ∘ₗ (D ∘ₗ D) ∘ₗ I = 0
      rw [hD, LinearMap.zero_comp, LinearMap.comp_zero]
    have h3 : D' ∘ₗ D' = (D' ∘ₗ D') ∘ₗ ((p ∘ₗ I - .id) ∘ₗ (p ∘ₗ I - .id)) := by
      have h4 (v : M') : D' (D' (p (I v))) = 0 := congr($h2 v)
      ext v
      simp [h4]
    rw [h3, hn, LinearMap.comp_zero]

end MonopoleFloer
