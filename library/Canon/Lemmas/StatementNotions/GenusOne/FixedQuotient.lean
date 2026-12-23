/-
Lattices with an automorphism of finite order.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.LinearCombination

/-!
# The quotient of a lattice by an automorphism of finite order

For an automorphism `v` of finite order of a lattice there is a homomorphism `a` onto a lattice `X`
with `a ∘ v = a`, and the rank of `X` is that of the elements which `v` fixes.  The additive
functions with complex values that `v` fixes factor through `a`, and each additive function is the
sum of one that factors through `a` and of a difference `u ∘ v - u`
(`StatementNotions.GenusOne.exists_fixedQuotient`).
-/

open Module Finset

namespace StatementNotions.GenusOne

/-- **The quotient of a lattice by an automorphism of finite order.** -/
theorem exists_fixedQuotient {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {v : Λ ≃ₗ[ℤ] Λ} {N : ℕ} (hN : N ≠ 0) (hv : v ^ N = 1) :
    ∃ (X : Submodule ℤ Λ) (a : Λ →+ X), Function.Surjective a ∧
      finrank ℤ X = finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) ∧
      (∀ x, a (v x) = a x) ∧
      (∀ c : Λ →+ ℂ, (∀ x, c (v x) = c x) → ∃ s : X →+ ℂ, c = s.comp a) ∧
      ∀ c : Λ →+ ℂ, ∃ (u : Λ →+ ℂ) (s : X →+ ℂ), ∀ x, c x = u (v x) - u x + s (a x) := by
  let V : End ℤ Λ := v
  let T : End ℤ Λ := ∑ k ∈ range N, V ^ k
  let S : End ℤ Λ := ∑ k ∈ range N, ∑ i ∈ range k, V ^ i
  have hV : V ^ N = 1 := by
    have h := congrArg (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := ℤ) (M := Λ)) hv
    rwa [map_pow, map_one] at h
  have h1 (x : Λ) : T (v x) = T x :=
    sub_eq_zero.1 <| (map_sub T _ _).symm.trans <| LinearMap.congr_fun
      ((geom_sum_mul V N).trans (sub_eq_zero.2 hV)) x
  have h2 (x : Λ) : v (T x) = T x :=
    sub_eq_zero.1 <| LinearMap.congr_fun ((mul_geom_sum V N).trans (sub_eq_zero.2 hV)) x
  have h3 : S * (V - 1) = T - (N : End ℤ Λ) :=
    (sum_mul ..).trans <| (sum_congr rfl fun k _ => geom_sum_mul V k).trans <| by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_one]
  have h4 (x : Λ) : S (v x) - S x = T x - N • x :=
    (map_sub S _ _).symm.trans (LinearMap.congr_fun h3 x)
  have h5 (c : Λ →+ ℂ) (x : Λ) : c (S (v x)) - c (S x) = c (T x) - N * c x := by
    rw [← map_sub, h4, map_sub, map_nsmul, nsmul_eq_mul]
  have h6 : Commute S V :=
    .sum_left _ _ _ fun _ _ => .sum_left _ _ _ fun i _ => (Commute.refl V).pow_left i
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  let s (c : Λ →+ ℂ) : LinearMap.range T →+ ℂ :=
    (AddMonoidHom.mulLeft (N : ℂ)⁻¹).comp (c.comp (LinearMap.range T).subtype.toAddMonoidHom)
  refine ⟨LinearMap.range T, T.rangeRestrict.toAddMonoidHom, T.surjective_rangeRestrict,
    le_antisymm (Submodule.finrank_mono ?_) (LinearMap.finrank_le_finrank_of_injective
      (f := T.rangeRestrict.domRestrict _) ((injective_iff_map_eq_zero _).2 fun y hy => ?_)),
    fun x => Subtype.ext (h1 x), fun c hc => ⟨s c, AddMonoidHom.ext fun x => ?_⟩,
    fun c => ⟨(AddMonoidHom.mulLeft (-(N : ℂ)⁻¹)).comp (c.comp S.toAddMonoidHom), s c, fun x => ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact sub_eq_zero.2 (h2 x)
  · have h7 : v y = y := sub_eq_zero.1 y.2
    have h8 := h4 y
    rw [h7, sub_self, show T y = 0 from congrArg Subtype.val hy, zero_sub, zero_eq_neg,
      ← natCast_zsmul] at h8
    exact Subtype.ext ((smul_eq_zero.1 h8).resolve_left (Nat.cast_ne_zero.2 hN))
  · have h7 : S (v x) = v (S x) := LinearMap.congr_fun h6 x
    have h8 := h5 c x
    rw [h7, hc, sub_self] at h8
    exact ((inv_mul_eq_iff_eq_mul₀ hN').2 (sub_eq_zero.1 h8.symm)).symm
  · change c x = -(N : ℂ)⁻¹ * c (S (v x)) - -(N : ℂ)⁻¹ * c (S x) + (N : ℂ)⁻¹ * c (T x)
    linear_combination (N : ℂ)⁻¹ * h5 c x - c x * inv_mul_cancel₀ hN'

end StatementNotions.GenusOne
