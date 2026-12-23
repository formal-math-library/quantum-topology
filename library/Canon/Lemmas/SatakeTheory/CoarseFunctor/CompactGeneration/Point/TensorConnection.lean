import Canon.ClassicalLanglands.LieRinehartDeRham
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor products of flat connections

For a Lie–Rinehart ring `L` over `A` the tensor product over `A` of two flat connections is one, by
the Leibniz rule.  It keeps horizontal maps, and these commute with the de Rham differentials.

## Main results

* `SatakeTheory.CoarseFunctor.Point.lie_tmul`: the action on a tensor product.
* `SatakeTheory.CoarseFunctor.Point.lTensor_lie`: tensor products keep horizontal maps.
* `SatakeTheory.CoarseFunctor.Point.diff_compAlternatingMap`: functoriality of the differential.
-/

universe u v w w'

open scoped TensorProduct

open ClassicalLanglands

namespace SatakeTheory.CoarseFunctor.Point

section Tensor

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {E : Type w} [AddCommGroup E] [Module A E] [LieRingModule L E]
  [IsFlatConnection A L E] {N : Type w'} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N]

variable (E N) in
/-- The action of an element of a Lie–Rinehart ring on a tensor product, by the Leibniz rule. -/
def tensorLie (x : L) : E ⊗[A] N →+ E ⊗[A] N :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun e => AddMonoidHom.mk' (fun n => ⁅x, e⁆ ⊗ₜ[A] n + e ⊗ₜ[A] ⁅x, n⁆)
      fun n n' => by simp only [lie_add, TensorProduct.tmul_add]; abel)
      fun e e' => AddMonoidHom.ext fun n => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, lie_add, TensorProduct.add_tmul]
        abel)
    fun a e n => by
      simp only [AddMonoidHom.mk'_apply, IsFlatConnection.lie_smul, TensorProduct.add_tmul,
        TensorProduct.tmul_add, TensorProduct.smul_tmul]
      abel

@[simp]
theorem tensorLie_tmul (x : L) (e : E) (n : N) :
    tensorLie E N x (e ⊗ₜ[A] n) = ⁅x, e⁆ ⊗ₜ[A] n + e ⊗ₜ[A] ⁅x, n⁆ :=
  rfl

/-- The tensor product of two flat connections, as a module over the Lie ring. -/
abbrev tensorLieRingModule : LieRingModule L (E ⊗[A] N) where
  bracket x t := tensorLie E N x t
  add_lie x y t := by
    change tensorLie E N (x + y) t = tensorLie E N x t + tensorLie E N y t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e n =>
      simp only [tensorLie_tmul, add_lie, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    | add s t hs ht => simp only [map_add, hs, ht]; abel
  lie_add x := map_add (tensorLie E N x)
  leibniz_lie x y t := by
    change tensorLie E N x (tensorLie E N y t) =
      tensorLie E N ⁅x, y⁆ t + tensorLie E N y (tensorLie E N x t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e n =>
      simp only [tensorLie_tmul, map_add, lie_lie, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    | add s t hs ht => simp only [map_add, hs, ht]; abel

attribute [local instance] tensorLieRingModule

@[simp]
theorem lie_tmul (x : L) (e : E) (n : N) :
    ⁅x, e ⊗ₜ[A] n⁆ = ⁅x, e⁆ ⊗ₜ[A] n + e ⊗ₜ[A] ⁅x, n⁆ :=
  rfl

/-- **The tensor product of two flat connections is a flat connection.** -/
instance : IsFlatConnection A L (E ⊗[A] N) where
  smul_lie a x t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e n =>
      simp only [lie_tmul, IsFlatConnection.smul_lie, smul_add, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul]
    | add s t hs ht => simp only [lie_add, smul_add, hs, ht]
  lie_smul x a t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e n =>
      rw [TensorProduct.smul_tmul', lie_tmul, lie_tmul, IsFlatConnection.lie_smul,
        TensorProduct.add_tmul, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        TensorProduct.smul_tmul']
      abel
    | add s t hs ht =>
      simp only [lie_add, smul_add, hs, ht]
      abel

end Tensor

attribute [local instance] tensorLieRingModule

section Map

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {E : Type w} [AddCommGroup E] [Module A E] [LieRingModule L E]
  [IsFlatConnection A L E] {N N' : Type w'} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N] [AddCommGroup N'] [Module A N'] [LieRingModule L N']
  [IsFlatConnection A L N']

variable (E) in
/-- Tensor products keep horizontal maps. -/
theorem lTensor_lie {g : N →ₗ[A] N'} (hg : ∀ (x : L) n, g ⁅x, n⁆ = ⁅x, g n⁆) (x : L)
    (t : E ⊗[A] N) : g.lTensor E ⁅x, t⁆ = ⁅x, g.lTensor E t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e n => simp [hg]
  | add s t hs ht => simp only [lie_add, map_add, hs, ht]

open DeRhamForm

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N]
  [LieRingModule L N'] [IsFlatConnection A L N'] in
theorem curryLeft_compAlternatingMap {p : ℕ} (g : N →ₗ[A] N') (θ : L [⋀^Fin (p + 1)]→ₗ[A] N)
    (x : L) : (g.compAlternatingMap θ).curryLeft x = g.compAlternatingMap (θ.curryLeft x) :=
  rfl

/-- Horizontal maps commute with Lie derivatives. -/
theorem lieDeriv_compAlternatingMap {g : N →ₗ[A] N'} (hg : ∀ (x : L) n, g ⁅x, n⁆ = ⁅x, g n⁆) :
    ∀ (p : ℕ) (x : L) (θ : L [⋀^Fin p]→ₗ[A] N),
      lieDeriv p x (g.compAlternatingMap θ) = g.compAlternatingMap (lieDeriv p x θ)
  | 0, x, θ => ext_zero (by simp [lieDeriv_zero_apply, hg])
  | p + 1, x, θ => AlternatingMap.ext_curryLeft fun y => by
    simp only [curryLeft_lieDeriv, curryLeft_compAlternatingMap, lieDeriv_compAlternatingMap hg p]
    ext v
    simp

/-- **Horizontal maps commute with the de Rham differential.** -/
theorem diff_compAlternatingMap {g : N →ₗ[A] N'} (hg : ∀ (x : L) n, g ⁅x, n⁆ = ⁅x, g n⁆) :
    ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N),
      diff p (g.compAlternatingMap θ) = g.compAlternatingMap (diff p θ)
  | 0, θ => AlternatingMap.ext_curryLeft fun x => by
    simp only [curryLeft_diff_zero, curryLeft_compAlternatingMap, lieDeriv_compAlternatingMap hg]
  | p + 1, θ => AlternatingMap.ext_curryLeft fun x => by
    simp only [curryLeft_diff, curryLeft_compAlternatingMap, lieDeriv_compAlternatingMap hg,
      diff_compAlternatingMap hg p]
    ext v
    simp

end Map

end SatakeTheory.CoarseFunctor.Point
