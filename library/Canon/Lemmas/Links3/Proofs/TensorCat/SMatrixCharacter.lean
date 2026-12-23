import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.Links3.Proofs.TensorCat.GrothendieckRing
import Canon.Other.Proofs.Lemmas.Category.Modular.CharacterTable
import Canon.Published3.TensorCat.SMatrixCharacter

/-!
# The characters given by the rows of the S-matrix

Some proofs use the character `Canon.sMatrixChar X` of the Grothendieck ring of a ribbon fusion
category: the row of the S-matrix of the class `X`, divided by the dimension of `X`. The official
character is `Published3.sMatrixCharacter`. It is the same ring homomorphism, once the two
constructions of the Grothendieck ring are identified.

## Main results

* `Published3.Links.SMatrixCharacter.sMatrixCharacter_eq`: the characters agree.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Published3.Links.SMatrixCharacter

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [Finite (Canon.SimpleClass C)]

/-- **The character of a row of the S-matrix.** The official character of a ribbon fusion category,
for the class of a simple object, is the character of the proofs, composed with the isomorphism of
the two Grothendieck rings. -/
theorem sMatrixCharacter_eq (X : Canon.SimpleClass C) :
    sMatrixCharacter (k := k)
        ⟨TensorCat.IsFusion.of_otherFusionCategory k C, TensorCat.isRibbon_otherTwist C⟩
        (TensorCat.otherSimpleClassEquiv X) =
      (Canon.sMatrixChar X).comp (GrothendieckRing.equiv k C).toRingHom := by
  have h : TensorCat.IsPremodular k (TensorCat.otherTwist C) :=
    ⟨TensorCat.IsFusion.of_otherFusionCategory k C, TensorCat.isRibbon_otherTwist C⟩
  have hS := TensorCat.otherSMatrix_eq k (TensorCat.isRibbon_otherTwist C)
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at hS
  have hd := TensorCat.qdim_eq_ribbonScalarDim k (TensorCat.isRibbon_otherTwist C) X.rep
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at hd
  refine (existsUnique_sMatrixCharacter h (TensorCat.otherSimpleClassEquiv X)).unique
    (existsUnique_sMatrixCharacter h _).choose_spec.1 fun b => ?_
  obtain ⟨Y, rfl⟩ := TensorCat.otherSimpleClassEquiv.surjective b
  refine (congrArg (Canon.sMatrixChar X) ((GrothendieckRing.equiv_mk k C Y.rep).trans
    (Canon.GrothendieckRing.classOf_rep k Y))).trans ?_
  rw [Canon.sMatrixChar_basis, hd]
  exact congrArg (· / _) (congrFun (congrFun hS X) Y)

end Published3.Links.SMatrixCharacter
