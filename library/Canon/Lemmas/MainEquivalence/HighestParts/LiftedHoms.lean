import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Maps to a sub-bialgebra

Over a field a map of bialgebras with values in the image of an injective one lifts along it.
-/

open Coalgebra

/-- **Maps of bialgebras lift** along an injective one whose image contains their values. -/
theorem BialgHom.exists_lift {k A B C : Type*} [Field k] [CommRing A] [Bialgebra k A]
    [CommRing B] [Bialgebra k B] [CommRing C] [Bialgebra k C] {m : B →ₐc[k] C}
    (hm : Function.Injective m) (f : A →ₐc[k] C) (h : ∀ a, ∃ b, m b = f a) :
    ∃ f' : A →ₐc[k] B, ∀ a, m (f' a) = f a := by
  let e := AlgEquiv.ofInjective (m : B →ₐ[k] C) hm
  let f' : A →ₐ[k] B := e.symm.toAlgHom.comp ((f : A →ₐ[k] C).codRestrict _ h)
  have hf' (a : A) : m (f' a) = f a := congrArg Subtype.val (e.apply_symm_apply ⟨f a, h a⟩)
  have hm' : Function.Injective (TensorProduct.map (m : B →ₗ[k] C) (m : B →ₗ[k] C)) :=
    TensorProduct.map_injective_of_flat_flat _ _ hm hm
  have hff : (m : B →ₗ[k] C) ∘ₗ f'.toLinearMap = (f : A →ₗ[k] C) := LinearMap.ext hf'
  refine ⟨.ofAlgHom f' (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => hm' ?_), hf'⟩
  · have h₁ := CoalgHomClass.counit_comp_apply m (f' a)
    rw [hf', CoalgHomClass.counit_comp_apply f] at h₁
    exact h₁.symm
  · change TensorProduct.map _ _ (TensorProduct.map f'.toLinearMap f'.toLinearMap (comul a)) =
      TensorProduct.map _ _ (comul (f' a))
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hff]
    refine (CoalgHomClass.map_comp_comul_apply f a).trans ?_
    rw [← hf']
    exact (CoalgHomClass.map_comp_comul_apply m (f' a)).symm
