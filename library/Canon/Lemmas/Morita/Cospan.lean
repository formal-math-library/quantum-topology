/-
Bimodules of cospans of commutative algebras.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Morita.SymmetricMonoidal

/-!
# Cospans of commutative algebras as bimodules

A cospan `φ : C → R ← D : ψ` of algebras with `R` commutative makes `R` a `(C, D)`-bimodule,
`c · x · d = φ c * x * ψ d`.  The relative tensor product of two such bimodules is that of the
pushout of the cospans, and the tensor product over `k` that of the tensor product of the cospans.

## Main definitions

* `Morita.Alg2.cospan φ ψ`: the bimodule of a cospan.
* `Morita.Alg2.cospanComp`: the composite of two cospans with a given pushout.
* `Morita.Alg2.cospanCompRight`, `Morita.Alg2.cospanCompLeft`: composites with a leg that is an
  identity.
* `Morita.Alg2.companionCospanInv`: the companion of an isomorphism as a cospan with the second
  leg an identity.
* `Morita.Alg2.associatorCospan`, `Morita.Alg2.braidingCospan` and their companions for the
  unitors: the structure 1-cells of the monoidal Morita bicategory as cospans.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Morita.Alg2

open Bimodule

variable {k : Type u} [CommRing k]

section

variable {C D E : Alg2.{u} k} {R R' Q : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing Q] [Algebra k Q]

/-- The bimodule of a cospan of algebras with commutative middle algebra. -/
def cospan (φ : C.carrier →ₐ[k] R) (ψ : D.carrier →ₐ[k] R) : C ⟶ D :=
  BimoduleCat.of (X := R) ((Bimodule.regular k R).restrict φ (AlgHom.op ψ))

@[simp]
theorem cospan_lsmul (φ : C.carrier →ₐ[k] R) (ψ : D.carrier →ₐ[k] R) (c : C.carrier) (x : R) :
    (cospan φ ψ).str.lsmul c x = φ c * x :=
  rfl

@[simp]
theorem cospan_rsmul (φ : C.carrier →ₐ[k] R) (ψ : D.carrier →ₐ[k] R) (d : D.carrierᵐᵒᵖ) (x : R) :
    (cospan φ ψ).str.rsmul d x = x * ψ d.unop :=
  rfl

variable {φ : C.carrier →ₐ[k] R} {ψ : D.carrier →ₐ[k] R} {φ' : D.carrier →ₐ[k] R'}
  {ψ' : E.carrier →ₐ[k] R'} {f : R →ₐ[k] Q} {g : R' →ₐ[k] Q} {χ : C.carrier →ₐ[k] Q}
  {χ' : E.carrier →ₐ[k] Q}

/-- The composite of two cospans is the cospan through a pushout `Q`, given by a section `s` of
the multiplication `R ⊗_D R' → Q`. -/
def cospanComp (h : ∀ d, f (ψ d) = g (φ' d)) (s : Q →ₗ[k] R ⊗[k] R')
    (hs : ∀ q, TensorProduct.lift ((LinearMap.mul k Q).compl₁₂ f.toLinearMap g.toLinearMap) (s q) =
      q)
    (hs' : ∀ (x : R) (y : R'),
      Submodule.mkQ (balancing (cospan φ ψ).str (cospan φ' ψ').str) (s (f x * g y)) =
        tmul (cospan φ ψ).str (cospan φ' ψ').str x y)
    (hχ : ∀ c, f (φ c) = χ c) (hχ' : ∀ e, g (ψ' e) = χ' e) :
    cospan φ ψ ≫ cospan φ' ψ' ≅ cospan χ χ' :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap
      (Tensor.lift (s := (cospan φ ψ).str) (t := (cospan φ' ψ').str)
        ((LinearMap.mul k Q).compl₁₂ f.toLinearMap g.toLinearMap) fun d (x : R) (y : R') => by
          show f (x * ψ d) * g y = f x * g (φ' d * y)
          rw [map_mul, map_mul, h]
          ring)
      ((Submodule.mkQ (balancing (cospan φ ψ).str (cospan φ' ψ').str)).comp s)
      (LinearMap.ext fun q => hs q)
      (Tensor.ext (LinearMap.ext₂ fun x y => hs' x y)))
    (Tensor.isHom_of_tmul
      (fun c (x : R) (y : R') => by
        show f (φ c * x) * g y = χ c * (f x * g y)
        rw [map_mul, hχ]
        ring)
      fun e (x : R) (y : R') => by
        show f x * g (y * ψ' e.unop) = f x * g y * χ' e.unop
        rw [map_mul, hχ']
        ring)

/-- Composing with a cospan whose first leg is an identity moves the second leg. -/
def cospanCompRight (φ : C.carrier →ₐ[k] R) {D : Type u} [CommRing D] [Algebra k D]
    (ψ : D →ₐ[k] R) (ψ' : E.carrier →ₐ[k] D) :
    cospan (D := of k D) φ ψ ≫ cospan (AlgHom.id k D) ψ' ≅ cospan φ (ψ.comp ψ') :=
  cospanComp (f := AlgHom.id k R) (g := ψ) (fun _ => rfl) ((TensorProduct.mk k R D).flip 1)
    (fun q => by
      show q * ψ 1 = q
      rw [map_one, mul_one])
    (fun x y => by
      refine (tmul_rsmul (s := (cospan (D := of k D) φ ψ).str)
        (t := (cospan (C := of k D) (AlgHom.id k D) ψ').str) y x (1 : D)).trans ?_
      show tmul _ _ x (y * 1) = _
      rw [mul_one]
      rfl)
    (fun _ => rfl) fun _ => rfl

/-- Composing with a cospan whose second leg is an identity moves the first leg. -/
def cospanCompLeft {D : Type u} [CommRing D] [Algebra k D] (φ : C.carrier →ₐ[k] D)
    (φ' : D →ₐ[k] R') (ψ' : E.carrier →ₐ[k] R') :
    cospan φ (AlgHom.id k D) ≫ cospan (C := of k D) φ' ψ' ≅ cospan (φ'.comp φ) ψ' :=
  cospanComp (f := φ') (g := AlgHom.id k R') (fun _ => rfl) ((TensorProduct.mk k D R') 1)
    (fun q => by
      show φ' 1 * q = q
      rw [map_one, one_mul])
    (fun x y => by
      refine (tmul_rsmul (s := (cospan (D := of k D) φ (AlgHom.id k D)).str)
        (t := (cospan (C := of k D) φ' ψ').str) x (1 : D) y).symm.trans ?_
      show tmul _ _ (1 * x) y = _
      rw [one_mul]
      rfl)
    (fun _ => rfl) fun _ => rfl

end

/-- The companion of an isomorphism of commutative algebras is a cospan whose second leg is an
identity, by the isomorphism itself. -/
def companionCospanInv {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (e : A ≃ₐ[k] B) :
    (companion (A := of k A) (B := of k B) e) ≅
      cospan (C := of k A) (D := of k B) e.toAlgHom (AlgHom.id k B) :=
  BimoduleCat.isoMk e.toLinearEquiv
    ⟨fun a (x : A) => map_mul e a x, fun b (x : A) => by
      show e (x * e.symm b.unop) = e x * b.unop
      rw [map_mul, e.apply_symm_apply]⟩

/-- The companion of an isomorphism of commutative algebras is a cospan whose first leg is an
identity. -/
def companionCospan {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (e : A ≃ₐ[k] B) :
    (companion (A := of k A) (B := of k B) e) ≅
      cospan (C := of k A) (D := of k B) (AlgHom.id k A) e.symm.toAlgHom :=
  BimoduleCat.isoMk (LinearEquiv.refl k A) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The tensor product of two cospans is the cospan of their tensor products. -/
def cospanTensor {C D C' D' : Alg2.{u} k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : C.carrier →ₐ[k] R) (ψ : D.carrier →ₐ[k] R) (φ' : C'.carrier →ₐ[k] R')
    (ψ' : D'.carrier →ₐ[k] R') :
    tensorHom (cospan φ ψ) (cospan φ' ψ') ≅
      cospan (C := tensorObj C C') (D := tensorObj D D') (Algebra.TensorProduct.map φ φ')
        (Algebra.TensorProduct.map ψ ψ') :=
  BimoduleCat.isoMk (LinearEquiv.refl k (R ⊗[k] R'))
    (isHom_of_tmul
      (fun (c : C.carrier) (c' : C'.carrier) =>
        TensorProduct.ext' fun (x : R) (x' : R') => by
          show (φ c * x) ⊗ₜ[k] (φ' c' * x') = (φ c ⊗ₜ[k] φ' c') * (x ⊗ₜ[k] x')
          exact (Algebra.TensorProduct.tmul_mul_tmul _ x _ x').symm)
      fun (d : D.carrier) (d' : D'.carrier) =>
        TensorProduct.ext' fun (x : R) (x' : R') => by
          show (x * ψ d) ⊗ₜ[k] (x' * ψ' d') = (x ⊗ₜ[k] x') * (ψ d ⊗ₜ[k] ψ' d')
          exact (Algebra.TensorProduct.tmul_mul_tmul x (ψ d) x' (ψ' d')).symm)

/-- Equal legs give isomorphic cospans. -/
def cospanCongr {C D : Alg2.{u} k} {R : Type u} [CommRing R] [Algebra k R]
    {φ φ' : C.carrier →ₐ[k] R} {ψ ψ' : D.carrier →ₐ[k] R} (h : φ = φ') (h' : ψ = ψ') :
    cospan φ ψ ≅ cospan φ' ψ' :=
  eqToIso (h ▸ h' ▸ rfl)

/-- The identity 1-cell of a commutative algebra is a cospan. -/
def idCospan {A : Type u} [CommRing A] [Algebra k A] :
    𝟙 (of k A) ≅ cospan (C := of k A) (D := of k A) (AlgHom.id k A) (AlgHom.id k A) :=
  BimoduleCat.isoMk (LinearEquiv.refl k A) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The tensor product of the monoidal structure of the Morita bicategory, on 1-cells. -/
theorem tensorAssociator_tensorHom {C D C' D' : Alg2.{u} k} (f : C ⟶ D) (g : C' ⟶ D') :
    (tensorAssociator k).tensorHom f g = tensorHom f g :=
  rfl

/-- A composite of two 1-cells that are isomorphic to two given ones with a given composite. -/
def compIso {X Y Z : Alg2.{u} k} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h : X ⟶ Z} (i : f ≅ f')
    (j : g ≅ g') (l : f' ≫ g' ≅ h) : f ≫ g ≅ h :=
  whiskerRightIso i g ≪≫ whiskerLeftIso f' j ≪≫ l

section Structure

variable (A B C : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C]

/-- Tensoring a cospan with an identity on the left. -/
def idTensorCospan {X Y : Alg2.{u} k} {R : Type u} [CommRing R] [Algebra k R]
    (φ : X.carrier →ₐ[k] R) (ψ : Y.carrier →ₐ[k] R) :
    (tensorAssociator k).tensorHom (𝟙 (of k A)) (cospan φ ψ) ≅
      cospan (C := tensorObj (of k A) X) (D := tensorObj (of k A) Y)
        (Algebra.TensorProduct.map (AlgHom.id k A) φ)
        (Algebra.TensorProduct.map (AlgHom.id k A) ψ) :=
  (tensorAssociator k).tensorHomIso (idCospan (A := A)) (Iso.refl (cospan φ ψ)) ≪≫
    eqToIso (tensorAssociator_tensorHom _ _) ≪≫
    cospanTensor (C := of k A) (D := of k A) (AlgHom.id k A) (AlgHom.id k A) φ ψ

/-- Tensoring a cospan with an identity on the right. -/
def tensorIdCospan {X Y : Alg2.{u} k} {R : Type u} [CommRing R] [Algebra k R]
    (φ : X.carrier →ₐ[k] R) (ψ : Y.carrier →ₐ[k] R) :
    (tensorAssociator k).tensorHom (cospan φ ψ) (𝟙 (of k A)) ≅
      cospan (C := tensorObj X (of k A)) (D := tensorObj Y (of k A))
        (Algebra.TensorProduct.map φ (AlgHom.id k A))
        (Algebra.TensorProduct.map ψ (AlgHom.id k A)) :=
  (tensorAssociator k).tensorHomIso (Iso.refl (cospan φ ψ)) (idCospan (A := A)) ≪≫
    eqToIso (tensorAssociator_tensorHom _ _) ≪≫
    cospanTensor (C' := of k A) (D' := of k A) φ ψ (AlgHom.id k A) (AlgHom.id k A)

/-- The inverse of the right unitor as a cospan. -/
def rightUnitorInvCospan :
    (tensorUnit k).rInvApp (of k A) ≅
      cospan (C := of k A) (D := tensorObj (of k A) (of k k))
        (Algebra.TensorProduct.rid k k A).symm.toAlgHom (AlgHom.id k (A ⊗[k] k)) :=
  companionCospanInv (Algebra.TensorProduct.rid k k A).symm

/-- The right unitor as a cospan. -/
def rightUnitorCospan :
    (tensorUnit k).rApp (of k A) ≅
      cospan (C := tensorObj (of k A) (of k k)) (D := of k A) (AlgHom.id k (A ⊗[k] k))
        (Algebra.TensorProduct.rid k k A).symm.toAlgHom :=
  companionCospan (Algebra.TensorProduct.rid k k A)

/-- The inverse of the left unitor as a cospan. -/
def leftUnitorInvCospan :
    (tensorUnit k).leftUnitor.inv.app (of k A) ≅
      cospan (C := of k A) (D := tensorObj (of k k) (of k A))
        (Algebra.TensorProduct.lid k A).symm.toAlgHom (AlgHom.id k (k ⊗[k] A)) :=
  companionCospanInv (Algebra.TensorProduct.lid k A).symm

/-- The left unitor as a cospan. -/
def leftUnitorCospan :
    (tensorUnit k).lApp (of k A) ≅
      cospan (C := tensorObj (of k k) (of k A)) (D := of k A) (AlgHom.id k (k ⊗[k] A))
        (Algebra.TensorProduct.lid k A).symm.toAlgHom :=
  companionCospan (Algebra.TensorProduct.lid k A)

/-- The associator as a cospan. -/
def associatorCospan :
    (tensorAssociator k).assocApp (of k A) (of k B) (of k C) ≅
      cospan (C := tensorObj (tensorObj (of k A) (of k B)) (of k C))
        (D := tensorObj (of k A) (tensorObj (of k B) (of k C)))
        (AlgHom.id k ((A ⊗[k] B) ⊗[k] C))
        (Algebra.TensorProduct.assoc k k k A B C).symm.toAlgHom :=
  companionCospan (Algebra.TensorProduct.assoc k k k A B C)

/-- The inverse of the associator as a cospan. -/
def associatorInvCospan :
    (tensorAssociator k).assocInvApp (of k A) (of k B) (of k C) ≅
      cospan (C := tensorObj (of k A) (tensorObj (of k B) (of k C)))
        (D := tensorObj (tensorObj (of k A) (of k B)) (of k C))
        (AlgHom.id k (A ⊗[k] (B ⊗[k] C)))
        (Algebra.TensorProduct.assoc k k k A B C).toAlgHom :=
  companionCospan (Algebra.TensorProduct.assoc k k k A B C).symm

/-- The braiding as a cospan. -/
def braidingCospan :
    (braiding k).bApp (of k A) (of k B) ≅
      cospan (C := tensorObj (of k A) (of k B)) (D := tensorObj (of k B) (of k A))
        (AlgHom.id k (A ⊗[k] B)) (Algebra.TensorProduct.comm k A B).symm.toAlgHom :=
  companionCospan (Algebra.TensorProduct.comm k A B)

end Structure

end Morita.Alg2
