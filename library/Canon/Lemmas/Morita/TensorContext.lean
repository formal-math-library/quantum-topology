/-
Tensor products of Morita contexts.
-/
import Canon.Lemmas.Frobenius.TensorTriple
import Canon.Lemmas.Morita.Compatible
import Canon.Morita.Companion
import Canon.Morita.Monoidal

/-!
# Tensor products of Morita contexts

The tensor product over the ground ring of two Morita contexts is a Morita context between the
tensor products of the algebras. It is compatible with the tensor products of the forms if the two
contexts are compatible with the forms. So is the Morita context of an isomorphism of algebras that
carries the one form to the other.

## Main definitions and results

* `Morita.Context.tensor f f'`: the tensor product of two Morita contexts.
* `Morita.Context.IsCompatible.tensor`, `Morita.Context.isCompatible_ofAlgEquiv`
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct

namespace Morita.Context

open Alg2 Bimodule

variable {k : Type u} [CommRing k] {A B A' B' : Alg2.{u} k}

/-- The tensor product of two isomorphisms of bimodules. -/
def tensorIso {M N : A ⟶ B} {M' N' : A' ⟶ B'} (e : M ≅ N) (e' : M' ≅ N') :
    tensorHom M M' ≅ tensorHom N N' where
  hom := tensorHom₂ e.hom e'.hom
  inv := tensorHom₂ e.inv e'.inv
  hom_inv_id := by rw [← tensorHom₂_comp, e.hom_inv_id, e'.hom_inv_id, tensorHom₂_id]
  inv_hom_id := by rw [← tensorHom₂_comp, e.inv_hom_id, e'.inv_hom_id, tensorHom₂_id]

/-- The tensor product of two Morita contexts. -/
def tensor (f : Context A B) (f' : Context A' B') : Context (tensorObj A A') (tensorObj B B') :=
  ofPairing (tensorHom f.M f'.M) (tensorHom f.N f'.N)
    ((tensorComp f.N f.M f'.N f'.M).symm ≪≫ tensorIso f.counit f'.counit ≪≫ tensorId A A')
    ((tensorComp f.M f.N f'.M f'.N).symm ≪≫ tensorIso f.unit.symm f'.unit.symm ≪≫ tensorId B B')
    (by
      ext m m' n n' p p'
      exact congrArg₂ (· ⊗ₜ[k] ·) (f.rsmul_counit m n p) (f'.rsmul_counit m' n' p'))
    (by
      ext n n' m m' p p'
      exact congrArg₂ (· ⊗ₜ[k] ·) (f.lsmul_counit n m p) (f'.lsmul_counit n' m' p'))

/-- The tensor product of two compatible Morita contexts is compatible with the tensor products of
the forms. -/
theorem IsCompatible.tensor {f : Context A B} {f' : Context A' B'} {lA : A.carrier →ₗ[k] k}
    {lB : B.carrier →ₗ[k] k} {lA' : A'.carrier →ₗ[k] k} {lB' : B'.carrier →ₗ[k] k}
    (h : f.IsCompatible lA lB) (h' : f'.IsCompatible lA' lB') :
    (f.tensor f').IsCompatible (LinearMap.mul' k k ∘ₗ TensorProduct.map lA lA')
      (LinearMap.mul' k k ∘ₗ TensorProduct.map lB lB') := by
  let F := f.tensor f'
  have key : (tmul F.M.str F.N.str).compr₂ ((LinearMap.mul' k k ∘ₗ TensorProduct.map lB lB') ∘ₗ
        BimoduleCat.Hom.toLinearMap F.unit.inv) =
      ((tmul F.N.str F.M.str).compr₂ ((LinearMap.mul' k k ∘ₗ TensorProduct.map lA lA') ∘ₗ
        BimoduleCat.Hom.toLinearMap F.counit.hom)).flip := by
    refine TensorProduct.ext' fun m m' => TensorProduct.ext' fun n n' => ?_
    exact congrArg₂ (· * ·) (h.pairing m n) (h'.pairing m' n')
  exact isCompatible_of_pairing (f := F)
    (Frobenius.tensor_form_mul_comm h.symmetric h'.symmetric) fun m n =>
      LinearMap.congr_fun₂ key m n

/-- The Morita context of an isomorphism of algebras that carries the one form to the other is
compatible with the forms. -/
theorem isCompatible_ofAlgEquiv {e : A.carrier ≃ₐ[k] B.carrier} {lA : A.carrier →ₗ[k] k}
    {lB : B.carrier →ₗ[k] k} (hB : ∀ x y, lB (x * y) = lB (y * x)) (h : ∀ a, lB (e a) = lA a) :
    (ofAlgEquiv e).IsCompatible lA lB :=
  isCompatible_of_pairing hB fun (m : A.carrier) (n : A.carrier) => by
    show lB (e (m * n)) = lA (n * m)
    rw [map_mul, hB, ← map_mul, h]

end Morita.Context
