/-
The braiding of the defining representation of the quantum group of type A.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The braiding of the defining representation of `U_q(𝔰𝔩_(n+1))`

For a basis `e` of `V` indexed by `Fin (n + 1)`, scalars `u` and `q`, the map `vectorBraiding`
sends `e a ⊗ e b` to `u q (e a ⊗ e a)` for `a = b` and to
`u (e b ⊗ e a + [b < a] (q - q⁻¹) e a ⊗ e b)` otherwise. It satisfies the Hecke relation
(`vectorBraiding_hecke`) and it is the only map that commutes with the coproducts of the lowering
operators and has these values at `e 0 ⊗ e b` (`eq_vectorBraiding`). For `U_q(𝔰𝔩_N)` one has
`u = q ^ (-1 / N)`.
-/

open TensorProduct

namespace QuantumGroup

namespace TypeAVector

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {n : ℕ}

/-- The braiding of the defining representation in closed form. -/
noncomputable def vectorBraiding (e : Module.Basis (Fin (n + 1)) k V) (u q : k) :
    Module.End k (V ⊗[k] V) :=
  (e.tensorProduct e).constr k fun p =>
    u • ((if p.1 = p.2 then q else 1) • e p.2 ⊗ₜ[k] e p.1 +
      (if p.2 < p.1 then q - q⁻¹ else 0) • e p.1 ⊗ₜ[k] e p.2)

/-- The values of `vectorBraiding` on basis tensors. -/
theorem vectorBraiding_apply (e : Module.Basis (Fin (n + 1)) k V) (u q : k) (a b : Fin (n + 1)) :
    vectorBraiding e u q (e a ⊗ₜ[k] e b) =
      u • ((if a = b then q else 1) • e b ⊗ₜ[k] e a +
        (if b < a then q - q⁻¹ else 0) • e a ⊗ₜ[k] e b) := by
  rw [vectorBraiding, ← Module.Basis.tensorProduct_apply e e a b, Module.Basis.constr_basis]
  simp

/-- The braiding of the defining representation satisfies the Hecke relation
`(c - u q) (c + u q⁻¹) = 0`. -/
theorem vectorBraiding_hecke (e : Module.Basis (Fin (n + 1)) k V) (u : k) {q : k} (hq : q ≠ 0) :
    (vectorBraiding e u q - (u * q) • 1) * (vectorBraiding e u q + (u * q⁻¹) • 1) = 0 := by
  refine (e.tensorProduct e).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [Module.Basis.tensorProduct_apply]
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, LinearMap.zero_apply, map_add, map_smul, vectorBraiding_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [if_neg h.ne, if_neg h.ne', if_pos h, if_neg h.not_gt]
    match_scalars <;> field_simp <;> ring
  · simp only [if_true, if_neg (lt_irrefl a)]
    match_scalars
    field_simp
    ring
  · simp only [if_neg h.ne, if_neg h.ne', if_pos h, if_neg h.not_gt]
    match_scalars <;> field_simp <;> ring

/-- A map on `V ⊗ V` that commutes with the coproducts `f i ⊗ 1 + g i ⊗ f i` of the lowering
operators, `g i` the inverse torus element of the `i`-th simple root, and agrees with
`vectorBraiding` on `e 0 ⊗ V` is `vectorBraiding`. -/
theorem eq_vectorBraiding (e : Module.Basis (Fin (n + 1)) k V) (u : k) {q : k} (hq : q ≠ 0)
    (f g : Fin n → Module.End k V)
    (hf : ∀ i a, f i (e a) = if a = i.castSucc then e i.succ else 0)
    (hg : ∀ i a, g i (e a) =
      (if a = i.castSucc then q⁻¹ else if a = i.succ then q else 1) • e a)
    (c : Module.End k (V ⊗[k] V))
    (hc : ∀ i x y, c (f i x ⊗ₜ[k] y + g i x ⊗ₜ[k] f i y) =
      TensorProduct.map (f i) LinearMap.id (c (x ⊗ₜ[k] y)) +
        TensorProduct.map (g i) (f i) (c (x ⊗ₜ[k] y)))
    (h0 : ∀ b, c (e 0 ⊗ₜ[k] e b) = u • (if b = 0 then q else 1) • e b ⊗ₜ[k] e 0) :
    c = vectorBraiding e u q := by
  suffices h : ∀ a b, c (e a ⊗ₜ[k] e b) = vectorBraiding e u q (e a ⊗ₜ[k] e b) from
    (e.tensorProduct e).ext fun p => by rw [Module.Basis.tensorProduct_apply]; exact h p.1 p.2
  intro a
  induction a using Fin.induction with
  | zero => intro b; simp [h0, vectorBraiding_apply, eq_comm]
  | succ i ih =>
    intro b
    have key := hc i (e i.castSucc) (e b)
    have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
    rw [hf i i.castSucc, if_pos rfl, hg i i.castSucc, if_pos rfl, map_add, ← eq_sub_iff_add_eq]
      at key
    rw [key, hf i b, ih b]
    simp only [vectorBraiding_apply, map_add, map_smul,
      TensorProduct.map_tmul, LinearMap.id_apply, hf, hg, ← TensorProduct.smul_tmul']
    rcases lt_trichotomy b i.castSucc with h | rfl | h
    · have h' : b < i.succ := h.trans hi
      simp only [if_neg h.ne, if_neg h.ne', if_pos h, if_neg h'.ne, if_neg h'.ne', if_pos h',
        TensorProduct.tmul_zero, smul_zero, map_zero, TensorProduct.zero_tmul, if_true]
      match_scalars <;> ring
    · simp only [if_true, if_neg hi.ne, if_neg hi.ne', if_pos hi, if_neg (lt_irrefl i.castSucc),
        ih i.succ, vectorBraiding_apply, if_neg hi.not_gt]
      match_scalars <;> field_simp <;> ring
    · simp only [if_neg h.ne, if_neg h.ne', if_neg h.not_gt, TensorProduct.tmul_zero, smul_zero,
        map_zero, TensorProduct.zero_tmul, if_true]
      rcases eq_or_lt_of_le (Fin.castSucc_lt_iff_succ_le.mp h) with rfl | h'
      · simp only [if_true, if_neg (lt_irrefl i.succ)]
        match_scalars
        ring
      · simp only [if_neg h'.ne, if_neg h'.ne', if_neg h'.not_gt]
        match_scalars <;> ring

end TypeAVector

end QuantumGroup
