import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.TensorCat.ModularRep
import Canon.TensorCat.ModularTensorCategory

/-!
# Modular data of two definitions of ribbon categories

`Canon.RibbonCategory` is a class that holds the twist of a ribbon category, and
`TensorCat.IsRibbon θ` is a property of an automorphism `θ` of the identity functor.  The twist
`TensorCat.otherTwist C` of a ribbon category is such an automorphism, and more generally a pivotal
structure on a braided category has the twist `TensorCat.pivotalTwist`.  The theorems say that the
numerical invariants and the property of being modular are the same for both definitions.

## Main results

* `isModularCategory_iff`: modular categories.
* `sMatrix_eq`, `sMatrixDual_eq`: the two S-matrices of a pivotal
  structure on a braided category.
* `pivotalTwist_eq_otherTwist`: for a ribbon category the twist of its pivotal
  structure is its twist.
* `tMatrix_eq`: the T-matrix.
* `gaussSum_eq`: the Gauss sum `τ⁺` of a pre-modular category.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.ModularData

section Pivotal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The trace of an endomorphism for a pivotal structure `ψ` on a braided category is its trace
with respect to the twist `u⁻¹ ∘ ψ`, with `u` the Drinfeld morphism. -/
theorem catTrace_eq_ribbonTrace [Canon.PivotalCategory C] {X : C} (f : X ⟶ X) :
    Canon.catTrace f = TensorCat.ribbonTrace (TensorCat.pivotalTwist C
      Canon.PivotalCategory.pivotalIso Canon.PivotalCategory.pivotalIso_naturality) f := by
  have h : (TensorCat.pivotalTwist C Canon.PivotalCategory.pivotalIso
      Canon.PivotalCategory.pivotalIso_naturality).hom.app X ≫ TensorCat.drinfeldMorphism X =
        (Canon.PivotalCategory.pivotalIso X).hom := by
    simp [TensorCat.pivotalTwist]
  rw [TensorCat.ribbonTrace, h]
  rfl

/-- For the pivotal structure `u ∘ θ` of a ribbon category with twist `θ`, the twist `u⁻¹ ∘ ψ` is
`θ` again. -/
theorem pivotalTwist_eq_otherTwist [Canon.RibbonCategory C] :
    TensorCat.pivotalTwist C Canon.PivotalCategory.pivotalIso
      Canon.PivotalCategory.pivotalIso_naturality = TensorCat.otherTwist C := by
  ext X
  show ((Canon.RibbonCategory.twist X).hom ≫ TensorCat.drinfeldMorphism X) ≫
    inv (TensorCat.drinfeldMorphism X) = (Canon.RibbonCategory.twist X).hom
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [Canon.HasScalarEnd_o k (𝟙_ C)]

/-- The S-matrix `Canon.sMatrix` of a pivotal structure `ψ` on a braided category is the S-matrix
`TensorCat.sMatrix` of its twist `u⁻¹ ∘ ψ`, once the two sets of classes of simple objects are
identified. -/
theorem sMatrix_eq [Canon.PivotalCategory C] :
    (Canon.sMatrix k C).reindex TensorCat.otherSimpleClassEquiv TensorCat.otherSimpleClassEquiv =
      TensorCat.sMatrix k (TensorCat.pivotalTwist C Canon.PivotalCategory.pivotalIso
        Canon.PivotalCategory.pivotalIso_naturality) := by
  ext a b
  show Canon.endScalar k (Canon.catTrace _) = TensorCat.endScalar k (TensorCat.ribbonTrace _ _)
  rw [catTrace_eq_ribbonTrace, TensorCat.otherEndScalar_eq]
  rfl

/-- The S-matrix `Canon.sMatrixDual`, with a dual in the row index, of a pivotal structure `ψ` on a
braided category is the S-matrix `TensorCat.dualSMatrix` of its twist `u⁻¹ ∘ ψ`, once the two sets
of classes of simple objects are identified. -/
theorem sMatrixDual_eq [Canon.PivotalCategory C] :
    (Canon.sMatrixDual k C).reindex TensorCat.otherSimpleClassEquiv
        TensorCat.otherSimpleClassEquiv =
      TensorCat.dualSMatrix k (TensorCat.pivotalTwist C Canon.PivotalCategory.pivotalIso
        Canon.PivotalCategory.pivotalIso_naturality) := by
  ext a b
  show Canon.endScalar k (Canon.catTrace _) = TensorCat.endScalar k (TensorCat.ribbonTrace _ _)
  rw [catTrace_eq_ribbonTrace, TensorCat.otherEndScalar_eq]
  rfl

end Pivotal

section Ribbon

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Canon.RibbonCategory C]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- The T-matrix `Canon.tMatrix` of a ribbon category whose simple objects have scalar endomorphisms
is the T-matrix `TensorCat.twistMatrix` of its twist, once the two sets of classes of simple objects
are identified. -/
theorem tMatrix_eq [DecidableEq (TensorCat.SimpleClass C)] :
    (Canon.tMatrix k C).reindex TensorCat.otherSimpleClassEquiv TensorCat.otherSimpleClassEquiv =
      TensorCat.twistMatrix k (TensorCat.otherTwist C) := by
  rw [Canon.tMatrix, TensorCat.twistMatrix, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext a
  exact TensorCat.otherEndScalar_eq k _

/-- The Gauss sum `Canon.gaussSum` of a ribbon category is the Gauss sum `τ⁺` of its twist, in the
sense of `TensorCat.gaussSum`, whenever that twist makes the category pre-modular. -/
theorem gaussSum_eq [Canon.HasScalarEnd_o k (𝟙_ C)] [Finite (Canon.SimpleClass C)]
    (h : TensorCat.IsPremodular k (TensorCat.otherTwist C)) :
    Canon.gaussSum k C = TensorCat.gaussSum k (TensorCat.otherTwist C) 1 := by
  have e := TensorCat.otherGaussSum_eq k (TensorCat.isRibbon_otherTwist C) h
  rwa [TensorCat.toOtherRibbonCategory_otherTwist] at e

end Ribbon

section Modular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- A ribbon category is modular in the sense of `Canon.IsModularCategory` exactly when it is, with
its twist, a modular tensor category in the sense of `TensorCat.IsModularTensorCategory`. -/
theorem isModularCategory_iff :
    Canon.IsModularCategory k C ↔
      TensorCat.IsModularTensorCategory k (TensorCat.otherTwist C) := by
  classical
  constructor
  · intro h
    obtain ⟨hp, hfin, hS⟩ := TensorCat.isModular_of_otherModular (k := k) (C := C)
    let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
    refine ⟨hp, inferInstance, ?_⟩
    convert (TensorCat.nondegenerate_iff_isUnit k _).1 hS
  · rintro ⟨hp, hfin, hS⟩
    have h : TensorCat.IsModular k (TensorCat.otherTwist C) :=
      ⟨hp, inferInstance, by
        convert (TensorCat.nondegenerate_iff_isUnit k _).2 hS⟩
    have e := h.toOtherModular
    rwa [TensorCat.toOtherRibbonCategory_otherTwist] at e

end Modular

end Published3.Links.ModularData
