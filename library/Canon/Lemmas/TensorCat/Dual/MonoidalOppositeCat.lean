/-
The monoidal opposite of a finite tensor category.
-/
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Canon.TensorCat.TC.Cells
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# The monoidal opposite of a finite tensor category

The monoidal opposite `Cᴹᵒᵖ` of a monoidal category `C` has the same objects and morphisms
and the tensor product in the reverse order. For a finite tensor category `C` over a field
`k` it is again a finite tensor category (`TensorCat.FinTensorCat.mop`): it has the additive
and linear structure of `C`, it is finite abelian because it is equivalent to `C`, its tensor
product is right exact linear in each variable because that of `C` is, and right and left
duals in `C` are left and right duals in `Cᴹᵒᵖ`. In the symmetric monoidal 3-category of
finite tensor categories it is the dual of `C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

universe w v u

section Linear

variable (C : Type u) [Category.{v} C]

/-- The additive structure of the monoidal opposite of a preadditive category: morphisms are
added as morphisms of the category. -/
@[instance_reducible]
def mopPreadditiveStructure [Preadditive C] : Preadditive Cᴹᵒᵖ :=
  Preadditive.ofFullyFaithful (unmopEquiv C).fullyFaithfulFunctor

/-- The linear structure of the monoidal opposite of a linear category: morphisms are
multiplied by scalars as morphisms of the category. -/
@[instance_reducible]
def mopLinearStructure (k : Type w) [Semiring k] [Preadditive C] [Linear k C] :
    @Linear k _ Cᴹᵒᵖ _ (mopPreadditiveStructure C) :=
  letI := mopPreadditiveStructure C
  { homModule := fun _ _ => (unmopEquiv C).fullyFaithfulFunctor.homEquiv.module k
    smul_comp := fun _ _ _ _ _ _ => (unmopEquiv C).fullyFaithfulFunctor.map_injective (by
      simp only [Equiv.smul_def, Functor.map_comp, Functor.FullyFaithful.homEquiv_apply,
        Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage,
        Linear.smul_comp])
    comp_smul := fun _ _ _ _ _ _ => (unmopEquiv C).fullyFaithfulFunctor.map_injective (by
      simp only [Equiv.smul_def, Functor.map_comp, Functor.FullyFaithful.homEquiv_apply,
        Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage,
        Linear.comp_smul]) }

end Linear

section Functors

variable (C : Type u) [Category.{v} C] [Preadditive C]

attribute [local instance] mopPreadditiveStructure mopLinearStructure

/-- The functor from the monoidal opposite to the category is additive. -/
theorem unmopFunctor_additive : (unmopFunctor C).Additive :=
  (unmopEquiv C).fullyFaithfulFunctor.additive_ofFullyFaithful

/-- The functor from a category to its monoidal opposite is additive. -/
theorem mopFunctor_additive : (mopFunctor C).Additive :=
  Equivalence.additive_inverse_of_FullyFaithful (unmopEquiv C)

/-- The functor from the monoidal opposite to the category is linear. -/
theorem unmopFunctor_linear (k : Type w) [Semiring k] [Linear k C] :
    haveI := unmopFunctor_additive C
    (unmopFunctor C).Linear k :=
  haveI := unmopFunctor_additive C
  ⟨fun {X Y} f r => by
    exact (unmopEquiv C).fullyFaithfulFunctor.map_preimage (r • f.unmop)⟩

/-- The functor from a category to its monoidal opposite is linear. -/
theorem mopFunctor_linear (k : Type w) [Semiring k] [Linear k C] :
    haveI := mopFunctor_additive C
    (mopFunctor C).Linear k :=
  haveI := mopFunctor_additive C
  haveI := unmopFunctor_additive C
  haveI := unmopFunctor_linear C k
  ⟨fun {X Y} f r => (unmopEquiv C).fullyFaithfulFunctor.map_injective (by
    change (unmopFunctor C).map ((mopFunctor C).map (r • f)) =
      (unmopFunctor C).map (r • (mopFunctor C).map f)
    rw [(unmopFunctor C).map_smul]
    rfl)⟩

end Functors

section Tensor

variable {k : Type w} [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

attribute [local instance] mopPreadditiveStructure mopLinearStructure

/-- The functor from the monoidal opposite to the category is right exact linear. -/
theorem isRightExactLinear_unmopFunctor : IsRightExactLinear k (unmopFunctor C) :=
  haveI : (unmopEquiv C).functor.Additive := unmopFunctor_additive C
  haveI : (unmopEquiv C).functor.Linear k := unmopFunctor_linear C k
  isRightExactLinear_of_equivalence k (unmopEquiv C)

/-- The functor from a category to its monoidal opposite is right exact linear. -/
theorem isRightExactLinear_mopFunctor : IsRightExactLinear k (mopFunctor C) :=
  haveI : (mopEquiv C).functor.Additive := mopFunctor_additive C
  haveI : (mopEquiv C).functor.Linear k := mopFunctor_linear C k
  isRightExactLinear_of_equivalence k (mopEquiv C)

variable [MonoidalCategory C]

/-- The tensor product of the monoidal opposite is right exact linear in each variable when
that of the category is. -/
theorem isRightExactBilinear_curriedTensor_mop (h : IsRightExactBilinear k (curriedTensor C)) :
    IsRightExactBilinear k (curriedTensor Cᴹᵒᵖ) := by
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · exact IsRightExactLinear.of_iso
      (F := unmopFunctor C ⋙ (curriedTensor C).flip.obj (unmop X) ⋙ mopFunctor C)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
      ((isRightExactLinear_unmopFunctor C).comp ((h.2 _).comp (isRightExactLinear_mopFunctor C)))
  · exact IsRightExactLinear.of_iso
      (F := unmopFunctor C ⋙ (curriedTensor C).obj (unmop Y) ⋙ mopFunctor C)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
      ((isRightExactLinear_unmopFunctor C).comp ((h.1 _).comp (isRightExactLinear_mopFunctor C)))

end Tensor

namespace FinTensorCat

variable {k : Type w} [Field k]

/-- The monoidal opposite of a finite tensor category: the same linear category with the
tensor product in the reverse order. It is a finite tensor category; a right dual of an
object of `C` is a left dual of it in the monoidal opposite, and conversely. -/
def mop (C : FinTensorCat.{w, v, u} k) : FinTensorCat.{w, v, u} k :=
  letI := mopPreadditiveStructure C.carrier
  letI := mopLinearStructure C.carrier k
  { carrier := C.carrierᴹᵒᵖ
    preadditive := mopPreadditiveStructure C.carrier
    linear := mopLinearStructure C.carrier k
    isFiniteAbelian :=
      haveI : (mopEquiv C.carrier).functor.Additive := mopFunctor_additive C.carrier
      haveI : (mopEquiv C.carrier).functor.Linear k := mopFunctor_linear C.carrier k
      IsFiniteAbelian.of_equivalence k (mopEquiv C.carrier)
    tensor_bilinear := isRightExactBilinear_curriedTensor_mop C.carrier C.tensor_bilinear
    rigid := by
      obtain ⟨r⟩ := C.rigid
      exact ⟨{ toRightRigidCategory := rightRigidCategoryMop C.carrier
               toLeftRigidCategory := leftRigidCategoryMop C.carrier }⟩ }

/-- The monoidal opposite of a semisimple finite tensor category is semisimple. -/
theorem isSemisimple_mop (C : FinTensorCat.{w, v, u} k) [IsSemisimple C.carrier] :
    IsSemisimple C.mop.carrier :=
  letI := mopPreadditiveStructure C.carrier
  (isSemisimple_congr (mopEquiv C.carrier)).1 inferInstance

end FinTensorCat

end TensorCat
