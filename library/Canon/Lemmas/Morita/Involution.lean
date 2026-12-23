/-
The stellar structure of an algebra with an anti-involution.
-/
import Mathlib.Algebra.Module.LinearMap.Basic
import Canon.Morita.Companion
import Canon.Morita.ConjugateMap

/-!
# Morita contexts from anti-involutions

Let `A` be an algebra over a commutative ring `k` and `τ : A ≃ₐ[k] Aᵒᵖ` an isomorphism onto the
opposite algebra that is an involution: `τ (τ a) = a`, reading `Aᵒᵖ` as `A` (a `∗`-structure).

* `Morita.Context.smulIso c s`: for a unit `c` of `k`, the automorphism `(c, c⁻¹)` of a Morita
  context `s`.
* `Morita.Context.ofInvolution τ hτ`: the isomorphism from the Morita context of `τ` to its
  conjugate given by `x ↦ τ x` on both bimodules; composed with its conjugate it is the canonical
  isomorphism onto the double conjugate (`Morita.Context.ofInvolution_conjMap`).
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The automorphism `(c, c⁻¹)` of a Morita context `(M, N, ε, η)`, for a unit `c` of the ground
ring: `m ↦ c • m` on `M` and `n ↦ c⁻¹ • n` on `N`. -/
def smulIso (c : kˣ) (s : Context A B) : s ≅ s :=
  isoMk
    (BimoduleCat.isoMk (LinearEquiv.smulOfUnit c)
      ⟨fun a x => (map_smul (s.M.str.lsmul a) (c : k) x).symm,
        fun b x => (map_smul (s.M.str.rsmul b) (c : k) x).symm⟩)
    (BimoduleCat.isoMk (LinearEquiv.smulOfUnit c⁻¹)
      ⟨fun a x => (map_smul (s.N.str.lsmul a) ((c⁻¹ : kˣ) : k) x).symm,
        fun b x => (map_smul (s.N.str.rsmul b) ((c⁻¹ : kˣ) : k) x).symm⟩)
    (Alg2.hom₂_ext₂ fun m n => by
      show s.unit.inv (tmul s.M.str s.N.str ((c : k) • m) (((c⁻¹ : kˣ) : k) • n)) = _
      simp only [map_smul, LinearMap.smul_apply, smul_smul, Units.inv_mul, one_smul])
    (Alg2.hom₂_ext₂ fun n m => by
      show s.counit.hom (tmul s.N.str s.M.str (((c⁻¹ : kˣ) : k) • n) ((c : k) • m)) = _
      simp only [map_smul, LinearMap.smul_apply, smul_smul, Units.mul_inv, one_smul])

@[simp]
theorem smulIso_hom_f_apply (c : kˣ) (s : Context A B) (m : s.M.carrier) :
    Hom.f (smulIso c s).hom m = (c : k) • m :=
  rfl

@[simp]
theorem smulIso_hom_g_apply (c : kˣ) (s : Context A B) (n : s.N.carrier) :
    Hom.g (smulIso c s).hom n = ((c⁻¹ : kˣ) : k) • n :=
  rfl

/-- The automorphism `(c, c⁻¹)` commutes with every morphism of Morita contexts. -/
theorem smulIso_hom_comp (c : kˣ) {s s' : Context A B} (p : s ⟶ s') :
    (smulIso c s).hom ≫ p = p ≫ (smulIso c s').hom :=
  Hom.ext (Alg2.hom₂_ext_apply fun m => map_smul p.f (c : k) m)
    (Alg2.hom₂_ext_apply fun n => map_smul p.g ((c⁻¹ : kˣ) : k) n)

/-- For a unit `c` with `c * c = 1`, the automorphism `(c, c⁻¹)` is an involution. -/
theorem smulIso_hom_comp_self (c : kˣ) (hc : c * c = 1) (s : Context A B) :
    (smulIso c s).hom ≫ (smulIso c s).hom = 𝟙 s := by
  have h₁ : (c : k) * (c : k) = 1 := by rw [← Units.val_mul, hc, Units.val_one]
  have h₂ : ((c⁻¹ : kˣ) : k) * ((c⁻¹ : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← mul_inv, hc, inv_one, Units.val_one]
  refine Hom.ext (Alg2.hom₂_ext_apply fun m => ?_) (Alg2.hom₂_ext_apply fun n => ?_)
  · show (c : k) • (c : k) • m = m
    rw [smul_smul, h₁, one_smul]
  · show ((c⁻¹ : kˣ) : k) • ((c⁻¹ : kˣ) : k) • n = n
    rw [smul_smul, h₂, one_smul]

/-- The conjugate of the automorphism `(c, c⁻¹)` of a Morita context between `A` and `Aᵒᵖ` is
the automorphism `(c, c⁻¹)` of the conjugate context. -/
theorem conjMap_smulIso_hom (c : kˣ) (s : Context A A.op) :
    conjMap (smulIso c s).hom = (smulIso c s.conj).hom :=
  Hom.ext (Alg2.hom₂_ext_apply fun _ => rfl) (Alg2.hom₂_ext_apply fun _ => rfl)

/-- The composite with its conjugate of the twist `(c, c⁻¹) ≫ σ` of an isomorphism
`σ : s ≅ s̄`: the automorphism `(c, c⁻¹)` twice, then `σ` and its conjugate. -/
theorem smulIso_trans_conjMap (c : kˣ) {s : Context A A.op} (σ : s ≅ s.conj) :
    (smulIso c s ≪≫ σ).hom ≫ conjMap (smulIso c s ≪≫ σ).hom =
      (smulIso c s).hom ≫ (smulIso c s).hom ≫ σ.hom ≫ conjMap σ.hom := by
  rw [Iso.trans_hom, conjMap_comp, conjMap_smulIso_hom, Category.assoc,
    ← Category.assoc σ.hom, ← smulIso_hom_comp, Category.assoc]

variable (τ : A.carrier ≃ₐ[k] A.op.carrier)

/-- The map `x ↦ τ x` of an isomorphism `τ : A ≃ₐ[k] Aᵒᵖ`, read as a `k`-linear bijection of
`A`. It reverses products. -/
def involution : A.carrier ≃ₗ[k] A.carrier :=
  τ.toLinearEquiv.trans (Alg2.opEquiv A).symm

/-- The map `x ↦ τ x` reverses products. -/
theorem involution_mul (x y : A.carrier) :
    involution τ (x * y) = involution τ y * involution τ x := by
  show (Alg2.opEquiv A).symm (τ (x * y)) = _
  rw [map_mul]
  rfl

variable (hτ : ∀ a : A.carrier, τ (involution τ a) = Alg2.opEquiv A a)
include hτ

/-- For an involution `τ`, the map `x ↦ τ x` is its own inverse. -/
theorem involution_involution (a : A.carrier) : involution τ (involution τ a) = a := by
  show (Alg2.opEquiv A).symm (τ (involution τ a)) = a
  rw [hτ, LinearEquiv.symm_apply_apply]

/-- For an involution `τ`, the inverse of `τ` is `a ↦ τ a` as well. -/
theorem symm_opEquiv (a : A.carrier) : τ.symm (Alg2.opEquiv A a) = involution τ a := by
  rw [← hτ, AlgEquiv.symm_apply_apply]

/-- For an involution `τ : A ≃ₐ[k] Aᵒᵖ`, the isomorphism from the Morita context of `τ` to its
conjugate: the map `x ↦ τ x` on both bimodules. -/
def ofInvolution : ofAlgEquiv τ ≅ (ofAlgEquiv τ).conj :=
  isoMk (c := ofAlgEquiv τ) (c' := (ofAlgEquiv τ).conj)
    (BimoduleCat.isoMk (M := Alg2.companionInv τ) (N := Alg2.conjOp (Alg2.companionInv τ))
      (involution τ)
      ⟨fun (b : A.op.carrier) (x : A.carrier) => by
          show involution τ (τ.symm b * x) = involution τ x * (Alg2.opEquiv A).symm b
          rw [involution_mul]
          show _ * (Alg2.opEquiv A).symm (τ (τ.symm b)) = _
          rw [AlgEquiv.apply_symm_apply],
        fun (a : A.carrierᵐᵒᵖ) (x : A.carrier) => by
          show involution τ (x * a.unop) = τ.symm (Alg2.opEquiv A a.unop) * involution τ x
          rw [involution_mul, symm_opEquiv τ hτ]⟩)
    (BimoduleCat.isoMk (M := Alg2.companion τ) (N := Alg2.conj (Alg2.companion τ))
      (involution τ)
      ⟨fun (a : A.carrier) (x : A.carrier) => by
          show involution τ (a * x) = involution τ x * τ.symm (Alg2.opEquiv A a)
          rw [involution_mul, symm_opEquiv τ hτ],
        fun (b : A.op.carrierᵐᵒᵖ) (x : A.carrier) => by
          show involution τ (x * τ.symm b.unop) = (Alg2.opEquiv A).symm b.unop * involution τ x
          rw [involution_mul]
          show (Alg2.opEquiv A).symm (τ (τ.symm b.unop)) * _ = _
          rw [AlgEquiv.apply_symm_apply]⟩)
    (Alg2.hom₂_ext₂ fun (m : A.carrier) (n : A.carrier) => by
      show Alg2.opEquiv A (involution τ n * involution τ m) = τ (m * n)
      rw [← involution_mul]
      exact (Alg2.opEquiv A).apply_symm_apply _)
    (Alg2.hom₂_ext₂ fun (n : A.carrier) (m : A.carrier) => by
      show involution τ (involution τ m * involution τ n) = n * m
      rw [← involution_mul, involution_involution τ hτ])

@[simp]
theorem ofInvolution_hom_f_apply (m : A.carrier) :
    Hom.f (ofInvolution τ hτ).hom m = involution τ m :=
  rfl

@[simp]
theorem ofInvolution_hom_g_apply (n : A.carrier) :
    Hom.g (ofInvolution τ hτ).hom n = involution τ n :=
  rfl

/-- The isomorphism of an involution, composed with its conjugate, is the canonical isomorphism
onto the double conjugate. -/
theorem ofInvolution_conjMap :
    (ofInvolution τ hτ).hom ≫ conjMap (ofInvolution τ hτ).hom =
      (conjConj (ofAlgEquiv τ)).hom :=
  Hom.ext (Alg2.hom₂_ext_apply fun (m : A.carrier) => involution_involution τ hτ m)
    (Alg2.hom₂_ext_apply fun (n : A.carrier) => involution_involution τ hτ n)

end Context

end Morita
