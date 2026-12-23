/-
Isomorphisms of algebras and markings for the structure cells of the Morita bicategory.
-/
import Canon.Lemmas.Morita.Coherence

/-!
# Isomorphisms of algebras behind the structure cells of the tensor product

Each structure 2-cell of the symmetric monoidal Morita bicategory connects two composites of
companions of isomorphisms of algebras that agree as isomorphisms of algebras. This file names
these isomorphisms, marks tensor products of companions by tensor products of isomorphisms, and
proves the equations between the composites.

## Main definitions

* `Morita.Alg2.assocEquiv`, `Morita.Alg2.leftEquiv`, `Morita.Alg2.rightEquiv`,
  `Morita.Alg2.braidEquiv`, `Morita.Alg2.tensorEquiv`.
* `Morita.Alg2.Marking.tensor`: the marking of a tensor product.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Morita

namespace Alg2

open Bimodule
open Based (base)

variable {k : Type u} [CommRing k]

variable (A B C D : Alg2.{u} k)

/-- The isomorphism `(A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C)` of algebras. -/
def assocEquiv : ((tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj A B) C).carrier ≃ₐ[k]
    ((tensorAssociator k).tensorObj A ((tensorAssociator k).tensorObj B C)).carrier :=
  Algebra.TensorProduct.assoc k k k A.carrier B.carrier C.carrier

/-- The isomorphism `k ⊗ A ≃ A` of algebras. -/
def leftEquiv : ((tensorAssociator k).tensorObj (tensorUnit k).unit A).carrier ≃ₐ[k] A.carrier :=
  Algebra.TensorProduct.lid k A.carrier

/-- The isomorphism `A ⊗ k ≃ A` of algebras. -/
def rightEquiv : ((tensorAssociator k).tensorObj A (tensorUnit k).unit).carrier ≃ₐ[k] A.carrier :=
  Algebra.TensorProduct.rid k k A.carrier

/-- The isomorphism `A ⊗ B ≃ B ⊗ A` of algebras. -/
def braidEquiv : ((tensorAssociator k).tensorObj A B).carrier ≃ₐ[k] ((tensorAssociator k).tensorObj B A).carrier :=
  Algebra.TensorProduct.comm k A.carrier B.carrier

/-- The tensor product of two isomorphisms of algebras. -/
def tensorEquiv {A B A' B' : Alg2.{u} k} (e : A.carrier ≃ₐ[k] B.carrier)
    (e' : A'.carrier ≃ₐ[k] B'.carrier) :
    ((tensorAssociator k).tensorObj A A').carrier ≃ₐ[k] ((tensorAssociator k).tensorObj B B').carrier :=
  Algebra.TensorProduct.congr e e'

namespace Preserves

/-! The structure 1-cells are companions, so they are marked by their isomorphisms of algebras. -/

variable (A B C : Alg2.{u} k)

instance markingAssoc :
    Preserves
    (Marking.refl (f := (tensorAssociator k).assocApp A B C) (assocEquiv A B C)).hom :=
  ⟨rfl⟩

instance markingAssocInv :
    Preserves
    (Marking.refl (f := (tensorAssociator k).assocInvApp A B C) (assocEquiv A B C).symm).hom :=
  ⟨rfl⟩

instance markingLeft :
    Preserves
    (Marking.refl (f := (tensorUnit k).lApp A) (leftEquiv A)).hom :=
  ⟨rfl⟩

instance markingRight :
    Preserves
    (Marking.refl (f := (tensorUnit k).rApp A) (rightEquiv A)).hom :=
  ⟨rfl⟩

instance markingBraid :
    Preserves
    (Marking.refl (f := (braiding k).bApp A B) (braidEquiv A B)).hom :=
  ⟨rfl⟩

instance markingBraidInv :
    Preserves
    (Marking.refl (f := (braiding k).bInvApp A B) (braidEquiv A B).symm).hom :=
  ⟨rfl⟩

end Preserves

section Tensor

variable {A B A' B' : Alg2.{u} k} (e : A.carrier ≃ₐ[k] B.carrier)
  (e' : A'.carrier ≃ₐ[k] B'.carrier)

/-- The identity of `A ⊗ A'` is a map of bimodules from the tensor product of two companions to
the companion of the tensor product of the isomorphisms. -/
theorem companionTensor_isHom :
    IsHom ((tensorAssociator k).tensorHom (companion e) (companion e')).str
      (companion (tensorEquiv e e')).str (LinearEquiv.refl k (A.carrier ⊗[k] A'.carrier)).toLinearMap :=
  isHom_of_tmul
    (fun (a : A.carrier) (a' : A'.carrier) =>
      TensorProduct.ext' fun (x : A.carrier) (x' : A'.carrier) => by
        show (a * x) ⊗ₜ[k] (a' * x') = (a ⊗ₜ[k] a') * (x ⊗ₜ[k] x')
        exact (Algebra.TensorProduct.tmul_mul_tmul a x a' x').symm)
    fun (b : B.carrier) (b' : B'.carrier) =>
      TensorProduct.ext' fun (x : A.carrier) (x' : A'.carrier) => by
        show (x * e.symm b) ⊗ₜ[k] (x' * e'.symm b') =
          (x ⊗ₜ[k] x') * (e.symm b ⊗ₜ[k] e'.symm b')
        exact (Algebra.TensorProduct.tmul_mul_tmul x (e.symm b) x' (e'.symm b')).symm

variable {e e'}

/-- A tensor product of marked 1-cells is marked by the tensor product. -/
def Marking.tensor {f : A ⟶ B} {g : A' ⟶ B'} (φ : Marking f e) (ψ : Marking g e') :
    Marking ((tensorAssociator k).tensorHom f g) (tensorEquiv e e') :=
  (tensorAssociator k).tensorHomIso φ ψ ≪≫
    BimoduleCat.isoMk (LinearEquiv.refl k (A.carrier ⊗[k] A'.carrier)) (companionTensor_isHom e e')

namespace Preserves

instance markingTensor {f : A ⟶ B} {g : A' ⟶ B'} [Based f] [Based g] (φ : Marking f e)
    (ψ : Marking g e') [Preserves φ.hom] [Preserves ψ.hom] : Preserves (φ.tensor ψ).hom := by
  unfold Marking.tensor
  have : Preserves (BimoduleCat.isoMk (LinearEquiv.refl k (A.carrier ⊗[k] A'.carrier))
      (companionTensor_isHom e e') :
      (tensorAssociator k).tensorHom (companion e) (companion e') ≅
        companion (tensorEquiv e e')).hom := ⟨rfl⟩
  infer_instance

end Preserves

end Tensor

/-! ### The equations between isomorphisms of algebras -/

/-- The pentagon of associativity isomorphisms of algebras commutes. -/
theorem pentagon_equiv :
    ((tensorEquiv (assocEquiv A B C) (AlgEquiv.refl (A₁ := D.carrier))).trans
      ((assocEquiv A ((tensorAssociator k).tensorObj B C) D).trans
        (tensorEquiv (AlgEquiv.refl (A₁ := A.carrier)) (assocEquiv B C D)))).toLinearMap =
    ((assocEquiv ((tensorAssociator k).tensorObj A B) C D).trans
      (assocEquiv A B ((tensorAssociator k).tensorObj C D))).toLinearMap :=
  TensorProduct.ext_fourfold fun _ _ _ _ => rfl

/-- The left triangle of unit isomorphisms of algebras commutes. -/
theorem twoUnitorLeft_equiv :
    ((assocEquiv (tensorUnit k).unit A B).trans (leftEquiv ((tensorAssociator k).tensorObj A B))).toLinearMap =
      (tensorEquiv (leftEquiv A) (AlgEquiv.refl (A₁ := B.carrier))).toLinearMap :=
  TensorProduct.ext_threefold fun (r : k) _ _ => (TensorProduct.smul_tmul' r _ _)

/-- The middle triangle of unit isomorphisms of algebras commutes. -/
theorem twoUnitorMiddle_equiv :
    ((assocEquiv A (tensorUnit k).unit B).trans (tensorEquiv (AlgEquiv.refl (A₁ := A.carrier)) (leftEquiv B))).toLinearMap =
      (tensorEquiv (rightEquiv A) (AlgEquiv.refl (A₁ := B.carrier))).toLinearMap :=
  TensorProduct.ext_threefold fun _ (r : k) _ => (TensorProduct.smul_tmul r _ _).symm

/-- The right triangle of unit isomorphisms of algebras commutes. -/
theorem twoUnitorRight_equiv :
    ((assocEquiv A B (tensorUnit k).unit).trans (tensorEquiv (AlgEquiv.refl (A₁ := A.carrier)) (rightEquiv B))).toLinearMap =
      (rightEquiv ((tensorAssociator k).tensorObj A B)).toLinearMap :=
  TensorProduct.ext_threefold fun _ _ (r : k) => TensorProduct.tmul_smul r _ _

/-- The first hexagon of isomorphisms of algebras commutes. -/
theorem hexagonR_equiv :
    ((assocEquiv A B C).trans
      ((braidEquiv A ((tensorAssociator k).tensorObj B C)).trans (assocEquiv B C A))).toLinearMap =
    ((tensorEquiv (braidEquiv A B) (AlgEquiv.refl (A₁ := C.carrier))).trans
      ((assocEquiv B A C).trans (tensorEquiv (AlgEquiv.refl (A₁ := B.carrier)) (braidEquiv A C)))).toLinearMap :=
  TensorProduct.ext_threefold fun _ _ _ => rfl

/-- The second hexagon of isomorphisms of algebras commutes. -/
theorem hexagonS_equiv :
    ((assocEquiv A B C).symm.trans
      ((braidEquiv ((tensorAssociator k).tensorObj A B) C).trans (assocEquiv C A B).symm)).toLinearMap =
    ((tensorEquiv (AlgEquiv.refl (A₁ := A.carrier)) (braidEquiv B C)).trans
      ((assocEquiv A C B).symm.trans (tensorEquiv (braidEquiv A C) (AlgEquiv.refl (A₁ := B.carrier))))).toLinearMap :=
  TensorProduct.ext <| LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => rfl

/-- The exchange of two factors is inverse to the exchange in the other order. -/
theorem syllepsis_equiv :
    (braidEquiv A B).toLinearMap = (braidEquiv B A).symm.toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

end Alg2

end Morita
