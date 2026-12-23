import Canon.ClassicalLanglands.LieRinehartDeRham
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tensor products over an algebra with an action of a Lie ring

Let a Lie ring `L` act on a ring `S` and on `S`-modules `E` and `N` by the Leibniz rule.  Then it
acts on `E ⊗ N`, the tensor product over `S`.  If `S` is an algebra over the base `A` of a
Lie–Rinehart ring `L` and `E` and `N` are flat connections over `A`, so is `E ⊗ N`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.IsEquivariantModule`: the Leibniz rule.
* `SatakeTheory.CoarseFunctor.Fibres.lie_tmul`: the action on the tensor product.
* `SatakeTheory.CoarseFunctor.Fibres.lTensor_lie`: it is functorial.
-/

universe u v w

open scoped TensorProduct

open ClassicalLanglands

namespace SatakeTheory.CoarseFunctor.Fibres

/-- The action of a Lie ring on a module over a ring on which it acts too satisfies the Leibniz
rule. -/
class IsEquivariantModule (S L N : Type*) [CommRing S] [LieRing L] [LieRingModule L S]
    [AddCommGroup N] [Module S N] [LieRingModule L N] : Prop where
  lie_smul (x : L) (s : S) (n : N) : ⁅x, s • n⁆ = ⁅x, s⁆ • n + s • ⁅x, n⁆

variable {S L : Type*} [CommRing S] [LieRing L] [LieRingModule L S]
  {E N N' : Type*} [AddCommGroup E] [Module S E] [LieRingModule L E] [IsEquivariantModule S L E]
  [AddCommGroup N] [Module S N] [LieRingModule L N] [IsEquivariantModule S L N]
  [AddCommGroup N'] [Module S N'] [LieRingModule L N'] [IsEquivariantModule S L N']

variable (E N) in
/-- The action of an element of the Lie ring on a tensor product, by the Leibniz rule. -/
def tensorLie (x : L) : E ⊗[S] N →+ E ⊗[S] N :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun e => AddMonoidHom.mk' (fun n => ⁅x, e⁆ ⊗ₜ[S] n + e ⊗ₜ[S] ⁅x, n⁆)
      fun n n' => by simp only [lie_add, TensorProduct.tmul_add]; abel)
      fun e e' => AddMonoidHom.ext fun n => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, lie_add, TensorProduct.add_tmul]
        abel)
    fun a e n => by
      simp only [AddMonoidHom.mk'_apply, IsEquivariantModule.lie_smul, TensorProduct.add_tmul,
        TensorProduct.tmul_add, TensorProduct.smul_tmul]
      abel

@[simp]
theorem tensorLie_tmul (x : L) (e : E) (n : N) :
    tensorLie E N x (e ⊗ₜ[S] n) = ⁅x, e⁆ ⊗ₜ[S] n + e ⊗ₜ[S] ⁅x, n⁆ :=
  rfl

/-- The tensor product as a module over the Lie ring. -/
abbrev tensorLieRingModule : LieRingModule L (E ⊗[S] N) where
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
    ⁅x, e ⊗ₜ[S] n⁆ = ⁅x, e⁆ ⊗ₜ[S] n + e ⊗ₜ[S] ⁅x, n⁆ :=
  rfl

instance : IsEquivariantModule S L (E ⊗[S] N) where
  lie_smul x a t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e n =>
      rw [TensorProduct.smul_tmul', lie_tmul, lie_tmul, IsEquivariantModule.lie_smul,
        TensorProduct.add_tmul, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        TensorProduct.smul_tmul']
      abel
    | add s t hs ht =>
      simp only [lie_add, smul_add, hs, ht]
      abel

/-- Tensor products of horizontal maps are horizontal. -/
theorem map_lie {E' : Type*} [AddCommGroup E'] [Module S E'] [LieRingModule L E']
    [IsEquivariantModule S L E'] {f : E →ₗ[S] E'} {g : N →ₗ[S] N'}
    (hf : ∀ (x : L) e, f ⁅x, e⁆ = ⁅x, f e⁆) (hg : ∀ (x : L) n, g ⁅x, n⁆ = ⁅x, g n⁆) (x : L)
    (t : E ⊗[S] N) : TensorProduct.map f g ⁅x, t⁆ = ⁅x, TensorProduct.map f g t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e n => simp [hf, hg]
  | add s t hs ht => simp only [lie_add, map_add, hs, ht]

section Base

variable {A : Type*} [CommRing A] [Algebra A S] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [Module A E] [IsScalarTower A S E] [IsFlatConnection A L E] [Module A N]
  [IsScalarTower A S N] [IsFlatConnection A L N]

/-- **The tensor product of flat connections over an algebra on which the Lie–Rinehart ring acts is
a flat connection.** -/
instance : IsFlatConnection A L (E ⊗[S] N) where
  smul_lie a x t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e n =>
      rw [lie_tmul, lie_tmul, IsFlatConnection.smul_lie, IsFlatConnection.smul_lie, smul_add,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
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

end Base

end SatakeTheory.CoarseFunctor.Fibres
