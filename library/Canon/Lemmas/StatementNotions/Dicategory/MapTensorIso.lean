/-
Images of isomorphisms with tensor products under symmetric monoidal functors.
-/
import Canon.Lemmas.StatementNotions.Dicategory.SymmetricMonoidal

/-!
# Images of isomorphisms with tensor products

A symmetric monoidal functor takes an isomorphism of an object with a tensor product to an
isomorphism of the image with the tensor product of the images.

## Main definitions

* `StatementNotions.Smc.mapTensorIso`: the image of an isomorphism with a tensor product.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.Smc

attribute [local instance] monoidal symmetric braided

variable {X Y : smc.{u, v}.Obj} (m : X ⟶ Y) {x a b : X.carrier} (e : x ≅ a ⊗ b)

/-- An isomorphism of `x` with a tensor product, under a symmetric monoidal functor: an isomorphism
of the image of `x` with the tensor product of the images. -/
def mapTensorIso : m.toFunctor.obj x ≅ m.toFunctor.obj a ⊗ m.toFunctor.obj b :=
  m.toFunctor.mapIso e ≪≫ (tensorator m a b).symm

/-- Followed by the comparison of tensor products it is the image of the isomorphism. -/
theorem mapTensorIso_hom_tensorator :
    (mapTensorIso m e).hom ≫ (tensorator m a b).hom = m.toFunctor.map e.hom := by
  simp [mapTensorIso]

variable {m e} in
/-- If it is an identity, the image of the isomorphism is the comparison of tensor products. -/
theorem isEqUpTo_tensorator_of_isEqToHom (h : IsEqToHom (mapTensorIso m e).hom) :
    IsEqUpTo (m.toFunctor.map e.hom) (tensorator m a b).hom := by
  obtain ⟨h, h'⟩ := h
  rw [← mapTensorIso_hom_tensorator, h']
  exact ⟨h, rfl, by simp⟩

end StatementNotions.Smc
