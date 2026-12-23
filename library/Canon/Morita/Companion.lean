/-
The Morita context of an isomorphism of algebras.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Canon.Lemmas.Morita.TensorHom
import Canon.Morita.ContextOps

/-!
# Companions of isomorphisms of algebras

Let `e : A ≃ₐ[k] B` be an isomorphism of algebras over a commutative ring `k`.

## Main definitions

* `Morita.Bimodule.restrict`: restriction of the scalars of a bimodule along two homomorphisms
  of algebras.
* `Morita.Alg2.companion e`, `Morita.Alg2.companionInv e`: the algebra `A` as an
  `(A, B)`-bimodule and as a `(B, A)`-bimodule, `B` acting through `e⁻¹`.
* `Morita.Context.ofAlgEquiv e`: the Morita context between `A` and `B` on these two bimodules,
  with pairings `n ⊗ m ↦ n * m` and `m ⊗ n ↦ e (m * n)`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B A' B' : Type*} [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B'] {X : Type*} [AddCommGroup X]
  [Module k X]

/-- Restriction of scalars: an `(A, B)`-bimodule `X` as an `(A', B')`-bimodule, along a
homomorphism of algebras `φ : A' → A` and a homomorphism `ψ : B'ᵒᵖ → Bᵒᵖ` of the opposite
algebras. -/
def restrict (s : Bimodule k A B X) (φ : A' →ₐ[k] A) (ψ : B'ᵐᵒᵖ →ₐ[k] Bᵐᵒᵖ) :
    Bimodule k A' B' X where
  lsmul := s.lsmul.comp φ
  rsmul := s.rsmul.comp ψ
  lsmul_rsmul a b x := s.lsmul_rsmul (φ a) (ψ b) x

@[simp]
theorem restrict_lsmul_apply (s : Bimodule k A B X) (φ : A' →ₐ[k] A) (ψ : B'ᵐᵒᵖ →ₐ[k] Bᵐᵒᵖ)
    (a : A') (x : X) : (s.restrict φ ψ).lsmul a x = s.lsmul (φ a) x :=
  rfl

@[simp]
theorem restrict_rsmul_apply (s : Bimodule k A B X) (φ : A' →ₐ[k] A) (ψ : B'ᵐᵒᵖ →ₐ[k] Bᵐᵒᵖ)
    (b : B'ᵐᵒᵖ) (x : X) : (s.restrict φ ψ).rsmul b x = s.rsmul (ψ b) x :=
  rfl

end Bimodule

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The companion of an isomorphism of algebras `e : A ≃ₐ[k] B`: the algebra `A` as an
`(A, B)`-bimodule, with `a · x · b = a * x * e⁻¹ b`. -/
def companion (e : A.carrier ≃ₐ[k] B.carrier) : A ⟶ B :=
  BimoduleCat.of (X := A.carrier)
    ((Bimodule.regular k A.carrier).restrict (AlgHom.id k A.carrier) (AlgHom.op e.symm.toAlgHom))

/-- The inverse companion of an isomorphism of algebras `e : A ≃ₐ[k] B`: the algebra `A` as a
`(B, A)`-bimodule, with `b · x · a = e⁻¹ b * x * a`. -/
def companionInv (e : A.carrier ≃ₐ[k] B.carrier) : B ⟶ A :=
  BimoduleCat.of (X := A.carrier)
    ((Bimodule.regular k A.carrier).restrict e.symm.toAlgHom (AlgHom.id k A.carrierᵐᵒᵖ))

@[simp]
theorem companion_lsmul_apply (e : A.carrier ≃ₐ[k] B.carrier) (a : A) (x : A) :
    (companion e).str.lsmul a x = a * x :=
  rfl

@[simp]
theorem companion_rsmul_apply (e : A.carrier ≃ₐ[k] B.carrier) (b : Bᵐᵒᵖ) (x : A) :
    (companion e).str.rsmul b x = x * e.symm b.unop :=
  rfl

@[simp]
theorem companionInv_lsmul_apply (e : A.carrier ≃ₐ[k] B.carrier) (b : B) (x : A) :
    (companionInv e).str.lsmul b x = e.symm b * x :=
  rfl

@[simp]
theorem companionInv_rsmul_apply (e : A.carrier ≃ₐ[k] B.carrier) (a : Aᵐᵒᵖ) (x : A) :
    (companionInv e).str.rsmul a x = x * a.unop :=
  rfl

/-- The pairing `n ⊗ m ↦ n * m` of the companion and the inverse companion of `e`, an
isomorphism onto `A`. -/
def companionCounit (e : A.carrier ≃ₐ[k] B.carrier) : companion e ≫ companionInv e ≅ 𝟙 A :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap
      (Tensor.lift (s := (companion e).str) (t := (companionInv e).str) (LinearMap.mul k A.carrier)
        fun b (n : A.carrier) (m : A.carrier) => by
          show n * e.symm b * m = n * (e.symm b * m)
          exact mul_assoc n _ m)
      ((tmul (companion e).str (companionInv e).str).flip (1 : A.carrier))
      (LinearMap.ext fun (a : A.carrier) => mul_one a)
      (Tensor.ext (LinearMap.ext₂ fun (n : A.carrier) (m : A.carrier) => by
        have h := tmul_rsmul (s := (companion e).str) (t := (companionInv e).str) (e m) n
          (1 : A.carrier)
        simp only [companion_rsmul_apply, companionInv_lsmul_apply, unop_op,
          AlgEquiv.symm_apply_apply, mul_one] at h
        exact h)))
    (Tensor.isHom_of_tmul (fun a (n : A.carrier) (m : A.carrier) => mul_assoc a n m)
      fun a (n : A.carrier) (m : A.carrier) => (mul_assoc n m a.unop).symm)

/-- The pairing `m ⊗ n ↦ e (m * n)` of the inverse companion and the companion of `e`, an
isomorphism onto `B`. -/
def companionUnitInv (e : A.carrier ≃ₐ[k] B.carrier) : companionInv e ≫ companion e ≅ 𝟙 B :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap
      (Tensor.lift (s := (companionInv e).str) (t := (companion e).str)
        ((LinearMap.mul k A.carrier).compr₂ e.toLinearMap)
        fun a (m : A.carrier) (n : A.carrier) => by
          show e (m * a * n) = e (m * (a * n))
          rw [mul_assoc])
      (((tmul (companionInv e).str (companion e).str).flip (1 : A.carrier)).comp
        e.symm.toLinearMap)
      (LinearMap.ext fun (b : B.carrier) => by
        show e (e.symm b * 1) = b
        rw [mul_one, AlgEquiv.apply_symm_apply])
      (Tensor.ext (LinearMap.ext₂ fun (m : A.carrier) (n : A.carrier) => by
        have h := tmul_rsmul (s := (companionInv e).str) (t := (companion e).str) n m
          (1 : A.carrier)
        simp only [companionInv_rsmul_apply, companion_lsmul_apply, unop_op, mul_one] at h
        show tmul (companionInv e).str (companion e).str (e.symm (e (m * n))) (1 : A.carrier) = _
        rw [AlgEquiv.symm_apply_apply]
        exact h)))
    (Tensor.isHom_of_tmul
      (fun b (m : A.carrier) (n : A.carrier) => by
        show e (e.symm b * m * n) = b * e (m * n)
        rw [mul_assoc, map_mul, AlgEquiv.apply_symm_apply])
      fun b (m : A.carrier) (n : A.carrier) => by
        show e (m * (n * e.symm b.unop)) = e (m * n) * b.unop
        rw [← mul_assoc, map_mul, AlgEquiv.apply_symm_apply])

@[simp]
theorem companionCounit_hom_tmul (e : A.carrier ≃ₐ[k] B.carrier) (n m : A.carrier) :
    (companionCounit e).hom (tmul (companion e).str (companionInv e).str n m) = n * m :=
  rfl

@[simp]
theorem companionUnitInv_hom_tmul (e : A.carrier ≃ₐ[k] B.carrier) (m n : A.carrier) :
    (companionUnitInv e).hom (tmul (companionInv e).str (companion e).str m n) = e (m * n) :=
  rfl

end Alg2

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The Morita context of an isomorphism of algebras `e : A ≃ₐ[k] B`: both bimodules are the
algebra `A`, on which `B` acts through `e⁻¹`; the counit is `n ⊗ m ↦ n * m` and the unit is
inverse to `m ⊗ n ↦ e (m * n)`. -/
def ofAlgEquiv (e : A.carrier ≃ₐ[k] B.carrier) : Context A B :=
  ofPairing (Alg2.companionInv e) (Alg2.companion e) (Alg2.companionCounit e)
    (Alg2.companionUnitInv e)
    (Alg2.hom₂_ext₃ fun (m : A.carrier) (n : A.carrier) (m' : A.carrier) => by
      show m * (n * m') = e.symm (e (m * n)) * m'
      rw [AlgEquiv.symm_apply_apply, mul_assoc])
    (Alg2.hom₂_ext₃' fun (n : A.carrier) (m : A.carrier) (n' : A.carrier) => by
      show n * m * n' = n * e.symm (e (m * n'))
      rw [AlgEquiv.symm_apply_apply, mul_assoc])

end Context

end Morita
