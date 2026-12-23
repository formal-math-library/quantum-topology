/-
Computation rules for the monoidal product of the Morita bicategory.
-/
import Canon.Morita.Monoidal

/-!
# Computing with the monoidal product of the Morita bicategory

How the tensor product over the ground ring of maps of bimodules and the structure isomorphisms
of the homomorphism `Morita.Alg2.tensor` act on pure tensors.
-/

universe u

open scoped TensorProduct
open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C A' B' C' : Alg2.{u} k}

@[simp]
theorem tensorHom_lsmul_tmul (M : A ⟶ B) (M' : A' ⟶ B') (a : A) (a' : A') (x : M.carrier)
    (x' : M'.carrier) :
    (tensorHom M M').str.lsmul (a ⊗ₜ[k] a') (x ⊗ₜ[k] x') =
      M.str.lsmul a x ⊗ₜ[k] M'.str.lsmul a' x' :=
  rfl

@[simp]
theorem tensorHom_rsmul_tmul (M : A ⟶ B) (M' : A' ⟶ B') (b : B) (b' : B') (x : M.carrier)
    (x' : M'.carrier) :
    (tensorHom M M').str.rsmul (op (b ⊗ₜ[k] b')) (x ⊗ₜ[k] x') =
      M.str.rsmul (op b) x ⊗ₜ[k] M'.str.rsmul (op b') x' :=
  rfl

@[simp]
theorem tensorHom₂_tmul {M N : A ⟶ B} {M' N' : A' ⟶ B'} (f : M ⟶ N) (f' : M' ⟶ N')
    (x : M.carrier) (x' : M'.carrier) : tensorHom₂ f f' (x ⊗ₜ[k] x') = f x ⊗ₜ[k] f' x' :=
  rfl

@[simp]
theorem tensorId_hom_apply (A A' : Alg2.{u} k) (x : A ⊗[k] A') : (tensorId A A').hom x = x :=
  rfl

@[simp]
theorem tensorId_inv_apply (A A' : Alg2.{u} k) (x : A ⊗[k] A') : (tensorId A A').inv x = x :=
  rfl

@[simp]
theorem tensorComp_hom_tmul (M : A ⟶ B) (N : B ⟶ C) (M' : A' ⟶ B') (N' : B' ⟶ C')
    (x : M.carrier) (y : N.carrier) (x' : M'.carrier) (y' : N'.carrier) :
    (tensorComp M N M' N').hom (tmul M.str N.str x y ⊗ₜ[k] tmul M'.str N'.str x' y') =
      tmul (tensorHom M M').str (tensorHom N N').str (x ⊗ₜ[k] x') (y ⊗ₜ[k] y') :=
  rfl

@[simp]
theorem tensorComp_inv_tmul (M : A ⟶ B) (N : B ⟶ C) (M' : A' ⟶ B') (N' : B' ⟶ C')
    (x : M.carrier) (y : N.carrier) (x' : M'.carrier) (y' : N'.carrier) :
    (tensorComp M N M' N').inv
        (tmul (tensorHom M M').str (tensorHom N N').str (x ⊗ₜ[k] x') (y ⊗ₜ[k] y')) =
      tmul M.str N.str x y ⊗ₜ[k] tmul M'.str N'.str x' y' :=
  rfl

@[simp]
theorem tensor_obj (X : Alg2.{u} k × Alg2.{u} k) : (tensor k).obj X = tensorObj X.1 X.2 :=
  rfl

@[simp]
theorem tensor_map {X Y : Alg2.{u} k × Alg2.{u} k} (f : X ⟶ Y) :
    (tensor k).map f = tensorHom f.1 f.2 :=
  rfl

@[simp]
theorem tensor_map₂ {X Y : Alg2.{u} k × Alg2.{u} k} {f g : X ⟶ Y} (η : f ⟶ g) :
    (tensor k).map₂ η = tensorHom₂ η.1 η.2 :=
  rfl

end Alg2

end Morita
