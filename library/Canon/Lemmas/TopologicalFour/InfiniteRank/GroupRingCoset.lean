/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Regular.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# A group ring over the group ring of a subgroup

For an injective homomorphism `φ : H →* G` of groups, the group ring `R[G]` is free over `R[H]` on
the cosets of `H`. The coordinate of the trivial coset is `MonoidAlgebra.comapDomain φ`, a
bimodule retraction of the inclusion; the other coordinates are its values on translates. It
follows that an element of `R[H]` that is not a zero divisor is none in `R[G]`, and that a
fraction `p / r` of elements of `R[H]` lies in `R[G]` only if it lies in `R[H]`: this is the
embedding of `ℚ(t) / ℚ[t, t⁻¹]` in `KΛ / ℚΛ` of Cochran, Harvey and Leidy, through which the
classical Blanchfield form of a knot is seen in the higher order ones.
-/

open MonoidAlgebra

namespace TopologicalFour

variable {R : Type*} [Semiring R] {G H : Type*} [Group G] [Group H] {φ : H →* G}
  (hφ : Function.Injective φ)

include hφ

/-- The retraction of `R[G]` onto `R[H]` is linear over `R[H]` on the right. -/
theorem comapDomain_mul_mapDomain (x : R[G]) (y : R[H]) :
    comapDomain φ hφ (x * mapDomain φ y) = comapDomain φ hφ x * y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [mul_add, mapDomain_add, h₁, h₂]
    | single h b =>
      rw [mapDomain_single, single_mul_single]
      by_cases hg : g ∈ Set.range φ
      · obtain ⟨k, rfl⟩ := hg
        rw [← map_mul, comapDomain_single_map, comapDomain_single_map, single_mul_single]
      · rw [comapDomain_single_of_not_mem_range hg, comapDomain_single_of_not_mem_range, zero_mul]
        exact fun ⟨k, hk⟩ => hg ⟨k * h⁻¹, by simp [hk]⟩

/-- An element of `R[G]` all whose coordinates over `R[H]` vanish is zero. -/
theorem eq_zero_of_comapDomain_single_mul_eq_zero {x : R[G]}
    (h : ∀ g : G, comapDomain φ hφ (single g 1 * x) = 0) : x = 0 := by
  ext g
  have := congrArg (fun z : R[H] => z.coeff 1) (h g⁻¹)
  simpa using this

/-- An element of `R[H]` that annihilates nothing from the right in `R[H]` annihilates nothing
in `R[G]`. -/
theorem mul_mapDomain_eq_zero {r : R[H]} (hr : ∀ q : R[H], q * r = 0 → q = 0) {x : R[G]}
    (hx : x * mapDomain φ r = 0) : x = 0 := by
  refine eq_zero_of_comapDomain_single_mul_eq_zero hφ fun g => hr _ ?_
  rw [← comapDomain_mul_mapDomain hφ, mul_assoc, hx, mul_zero, comapDomain_zero]

omit hφ

variable {R : Type*} [Ring R] (hφ : Function.Injective φ)
include hφ

/-- A right regular element of `R[H]` stays right regular in `R[G]`. -/
theorem isRightRegular_mapDomain {r : R[H]}
    (hr : IsRightRegular r) : IsRightRegular (mapDomain φ r) := fun x y hxy =>
  sub_eq_zero.mp <| mul_mapDomain_eq_zero hφ (r := r)
    (fun q hq => hr <| by simpa using hq) (by simpa [sub_mul, sub_eq_zero] using hxy)

/-- **The fractions of `R[H]` meet `R[G]` in `R[H]`**: if `p / r` is in `R[G]`, with `r` right
regular in `R[H]`, then `p` is a multiple of `r` in `R[H]`. -/
theorem mapDomain_mul_inverse_mem_range_iff {K : Type*} [Ring K] {j : R[G] →+* K} (hj : Function.Injective j) {p r : R[H]}
    (hu : IsUnit (j (mapDomain φ r))) :
    j (mapDomain φ p) * Ring.inverse (j (mapDomain φ r)) ∈ Set.range j ↔ ∃ q, p = q * r := by
  refine ⟨fun ⟨x, hx⟩ => ⟨comapDomain φ hφ x, ?_⟩, fun ⟨q, hq⟩ => ⟨mapDomain φ q, ?_⟩⟩
  · have h : x * mapDomain φ r = mapDomain φ p := hj <| by
      rw [map_mul, hx, Ring.inverse_mul_cancel_right _ _ hu]
    rw [← comapDomain_mul_mapDomain hφ, h]
    exact coeff_injective (Finsupp.comapDomain_mapDomain φ hφ p.coeff).symm
  · rw [hq, mapDomain_mul, map_mul, Ring.mul_inverse_cancel_right _ _ hu]

end TopologicalFour
