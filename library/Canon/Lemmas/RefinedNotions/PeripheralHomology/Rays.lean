/-
Rays of the truncation triangles modulo the gluing of half sides.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Segment
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Rays of the truncation triangles

The rays of a truncation triangle run from its centre to the midpoints of its sides and to its
corners.  Half a side is the difference of two rays, and glued half sides are identified.  A
combination of rays to midpoints that is zero after these identifications is a boundary among the
fluxes: the multiplicities of the half sides are constant around each vertex.

## Main results

* `RefinedNotions.PeripheralHomology.mem_peripheralBoundaries`.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus
open Finset Equiv

universe u

namespace RefinedNotions.PeripheralHomology

variable {M : Type u} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The rays of the truncation triangles: `Sum.inl (t, a, b)` runs from the centre of the triangle
at the vertex `a` of `t` to the midpoint of its side opposite to `b`, and `Sum.inr (t, a, c)` to
its corner at `c`. -/
abbrev Ray : Type := T.Tet × Fin 4 × Fin 4 ⊕ T.Tet × Fin 4 × Fin 4

/-- Half a side as a combination of rays, for an ordering of the vertices: at the first, in the face
opposite to the second, from the midpoint to the corner at the third. -/
def halfRay (x : T.Tet × Perm (Fin 4)) : Ray T →₀ ℤ :=
  Finsupp.single (.inr (x.1, x.2 0, x.2 2)) 1 - Finsupp.single (.inl (x.1, x.2 0, x.2 1)) 1

/-- The identifications of glued half sides. -/
def rayRelations : Submodule ℤ (Ray T →₀ ℤ) :=
  Submodule.span ℤ (Set.range fun x => halfRay T x - halfRay T (acrossSide T x))

/-- Two orderings with the same first and third vertex. -/
theorem eq_or_eq_mul_swap_one {π σ : Perm (Fin 4)} (h0 : σ 0 = π 0) (h2 : σ 2 = π 2) :
    σ = π ∨ σ = π * swap 1 3 := by
  have key : ∀ τ : Perm (Fin 4), τ 0 = 0 → τ 2 = 2 → τ = 1 ∨ τ = swap 1 3 := by decide
  refine (key (π⁻¹ * σ) (by simp [h0]) (by simp [h2])).imp (fun h => ?_) fun h => ?_
  · exact (inv_mul_eq_one.1 h).symm
  · exact inv_mul_eq_iff_eq_mul.1 h

/-- Two orderings with the same first two vertices. -/
theorem eq_or_eq_mul_swap_two {π σ : Perm (Fin 4)} (h0 : σ 0 = π 0) (h1 : σ 1 = π 1) :
    σ = π ∨ σ = π * swap 2 3 := by
  have key : ∀ τ : Perm (Fin 4), τ 0 = 0 → τ 1 = 1 → τ = 1 ∨ τ = swap 2 3 := by decide
  refine (key (π⁻¹ * σ) (by simp [h0]) (by simp [h1])).imp (fun h => ?_) fun h => ?_
  · exact (inv_mul_eq_one.1 h).symm
  · exact inv_mul_eq_iff_eq_mul.1 h

variable {T}

/-- **Fluxes whose rays cancel are boundaries.** -/
theorem mem_peripheralBoundaries (hT : T.IsOrientedIdeal) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : ∀ t a, φ t a a = 0)
    (h : ∑ t, ∑ a, ∑ b, φ t a b • Finsupp.single (.inl (t, a, b)) 1 ∈ rayRelations T) :
    φ ∈ T.peripheralBoundaries := by
  classical
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h
  let m : T.Tet × Perm (Fin 4) → ℤ := fun x => n x - n (acrossSide T x)
  have hm : ∑ x, m x • halfRay T x =
      ∑ t, ∑ a, ∑ b, φ t a b • Finsupp.single (.inl (t, a, b)) 1 := by
    rw [← hn]
    simp only [m, sub_smul, smul_sub, sum_sub_distrib]
    congr 1
    refine sum_equiv ⟨acrossSide T, acrossSide T, acrossSide_acrossSide, acrossSide_acrossSide⟩
      (by simp) fun x _ => ?_
    simp [acrossSide_acrossSide]
  have hmacross : ∀ x, m (acrossSide T x) = -m x := fun x => by
    simp only [m, acrossSide_acrossSide, neg_sub]
  have hcorner : ∀ t (π : Perm (Fin 4)), m (t, π * swap 1 3) = -m (t, π) := by
    intro t π
    have hne : (t, π) ≠ (t, π * swap 1 3) := fun e => by
      have := congrArg (fun x : T.Tet × Perm (Fin 4) => Perm.sign x.2) e
      simp [Perm.sign_mul, Perm.sign_swap (show (1 : Fin 4) ≠ 3 by decide)] at this
    have hx : ∀ x : T.Tet × Perm (Fin 4), (x.1, x.2 0, x.2 2) = (t, π 0, π 2) ↔
        x ∈ ({(t, π), (t, π * swap 1 3)} : Finset _) := by
      rintro ⟨t', σ⟩
      simp only [Prod.mk.injEq, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl, h0, h2⟩
        exact (eq_or_eq_mul_swap_one h0 h2).imp (fun e => ⟨rfl, e⟩) fun e => ⟨rfl, e⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, congrArg π (by decide), congrArg π (by decide)⟩
    have he := DFunLike.congr_fun hm (.inr (t, π 0, π 2))
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, halfRay, Finsupp.sub_apply,
      Finsupp.single_apply, Sum.inr.injEq, reduceCtorEq, if_false, sub_zero, smul_eq_mul,
      mul_zero, sum_const_zero, mul_ite, mul_one, hx] at he
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_pair hne] at he
    linarith
  have hside : ∀ t (π : Perm (Fin 4)), φ t (π 0) (π 1) = -(m (t, π) + m (t, π * swap 2 3)) := by
    intro t π
    have hne : (t, π) ≠ (t, π * swap 2 3) := fun e => by
      have := congrArg (fun x : T.Tet × Perm (Fin 4) => Perm.sign x.2) e
      simp [Perm.sign_mul, Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)] at this
    have hx : ∀ x : T.Tet × Perm (Fin 4), (x.1, x.2 0, x.2 1) = (t, π 0, π 1) ↔
        x ∈ ({(t, π), (t, π * swap 2 3)} : Finset _) := by
      rintro ⟨t', σ⟩
      simp only [Prod.mk.injEq, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl, h0, h1⟩
        exact (eq_or_eq_mul_swap_two h0 h1).imp (fun e => ⟨rfl, e⟩) fun e => ⟨rfl, e⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, congrArg π (by decide), congrArg π (by decide)⟩
    have he := DFunLike.congr_fun hm (.inl (t, π 0, π 1))
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, halfRay, Finsupp.sub_apply,
      Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq, if_false, zero_sub, smul_eq_mul,
      mul_neg, mul_ite, mul_one, mul_zero, hx, sum_neg_distrib] at he
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_pair hne] at he
    rw [he]
    simp [Prod.mk.injEq, ite_and]
  choose! ord hord using show ∀ x : Fin 4 × Fin 4, x.1 ≠ x.2 →
      ∃ π : Perm (Fin 4), π 0 = x.1 ∧ π 2 = x.2 by decide +kernel
  let f : T.Corner → ℤ := fun x => -((Perm.sign (ord x.1.2) : ℤ) * m (x.1.1, ord x.1.2))
  have hf : ∀ t (π : Perm (Fin 4)) (h : π 0 ≠ π 2),
      f ⟨(t, π 0, π 2), h⟩ = -((Perm.sign π : ℤ) * m (t, π)) := by
    intro t π h
    obtain ⟨h0, h2⟩ := hord (π 0, π 2) h
    rcases eq_or_eq_mul_swap_one h0 h2 with e | e
    · simp only [f, e]
    · simp only [f, e, hcorner, Perm.sign_mul, Perm.sign_swap (show (1 : Fin 4) ≠ 3 by decide)]
      simp
  obtain ⟨u, hu⟩ := exists_lift_cuspVertex f fun t b a c hac hab hcb => by
    obtain ⟨π, rfl, rfl, rfl⟩ : ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = b ∧ π 2 = c := by
      revert hac hab hcb
      clear * -
      revert a b c
      decide +kernel
    have he := hf (T.neighbourSide t (π 1)).1 (T.gluingPerm t (π 1) * π)
      ((Equiv.injective _).ne (by decide))
    rw [show (⟨((T.neighbourSide t (π 1)).1, T.gluingPerm t (π 1) (π 0),
      T.gluingPerm t (π 1) (π 2)), (T.gluingPerm t (π 1)).injective.ne hac⟩ : T.Corner) =
      ⟨((T.neighbourSide t (π 1)).1, (T.gluingPerm t (π 1) * π) 0,
        (T.gluingPerm t (π 1) * π) 2), (Equiv.injective _).ne (by decide)⟩ from rfl, he, hf,
      Perm.sign_mul, hT.sign_gluingPerm,
      show m ((T.neighbourSide t (π 1)).1, T.gluingPerm t (π 1) * π) = -m (t, π) from
        hmacross (t, π)]
    simp
  refine ⟨u, funext fun t => funext fun a => funext fun b => ?_⟩
  show T.sideFlux (T.vertexWeight u) t a b = φ t a b
  by_cases hab : a = b
  · subst hab
    rw [hφ, sideFlux]
    refine sum_eq_zero fun π hπ => ?_
    simp only [mem_filter, mem_univ, true_and] at hπ
    exact absurd (π.injective (hπ.2.1.trans hπ.2.2.symm)) (by decide)
  · obtain ⟨π, rfl, rfl⟩ : ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = b := by
      revert hab
      clear * -
      revert a b
      decide +kernel
    have h3 := hf t (π * swap 2 3)
    simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
      show swap (2 : Fin 4) 3 2 = 3 by decide] at h3
    rw [sideFlux_eq_sign, hside, vertexWeight_of_ne u t (π.injective.ne (by decide)),
      vertexWeight_of_ne u t (π.injective.ne (by decide)), hu, hu, hf,
      h3 (π.injective.ne (by decide)),
      Perm.sign_mul, Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)]
    rcases Int.units_eq_one_or (Perm.sign π) with e | e
    · simp [e]
      ring
    · simp [e]

end RefinedNotions.PeripheralHomology

end
