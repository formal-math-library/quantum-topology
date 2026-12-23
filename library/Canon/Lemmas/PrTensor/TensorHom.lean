/-
Tensoring with a vector space as an endomorphism of the identity centered bimodule category
of the regular central algebra of the category of vector spaces.
-/
import Canon.Lemmas.PrTensor.CenteredTensorRight
import Canon.Lemmas.PrTensor.IndCompletion
import Canon.Lemmas.PrTensor.ModuleCompact
import Canon.PrTensor.IndCompletion

/-!
# Tensoring with a vector space as a centered bimodule functor

Every object of a symmetric tensor category is transparent, so tensoring on the right with a
vector space `V` is a centered bimodule functor from the identity centered bimodule category
of the regular central algebra of the category of vector spaces to itself. It preserves
compact objects exactly when `V` is finite-dimensional.

## Main results

* `PrTensorLemmas.tensorCenteredHom V`: the centered bimodule functor `- ⊗ V`; its underlying
  bimodule functor is `PrTensor.BimodCatB.tensorRightHom (BrTensCat.vect k) V`.
* `PrTensorLemmas.tensorCenteredHomIsoTensorLeft V`: its underlying functor is isomorphic to
  `V ⊗ -`.
* `PrTensorLemmas.preservesCompactObjects_tensorCenteredHom_iff`: it preserves compact objects
  if and only if `V` is finite-dimensional.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]

/-- Tensoring on the right with a vector space `V`, as a centered bimodule functor from the
identity centered bimodule of the regular central algebra of the category of vector spaces
to itself. -/
noncomputable def tensorCenteredHom (V : ModuleCat.{u} k) :
    CenteredBimod.regular (regularCentralAlg (BrTensCat.vect k)) ⟶
      CenteredBimod.regular (regularCentralAlg (BrTensCat.vect k)) :=
  (⟨BimodCatB.tensorRightHom (BrTensCat.vect k) V, by
    obtain ⟨F, hF⟩ := (CenteredBimod.exists_hom_toHom_eq_tensorRightHom_iff
      (BrTensCat.vect k) V).2 fun b : ModuleCat.{u} k => SymmetricCategory.symmetry b V
    exact hF ▸ F.centering_comm⟩ : CenteredBimod.Hom _ _)

/-- The bimodule functor underlying `tensorCenteredHom V` is tensoring on the right with
`V`. -/
theorem tensorCenteredHom_toHom (V : ModuleCat.{u} k) :
    (tensorCenteredHom V).toHom = BimodCatB.tensorRightHom (BrTensCat.vect k) V :=
  rfl

/-- The functor underlying `tensorCenteredHom V` is `- ⊗ V`. -/
theorem tensorCenteredHom_toFunctor (V : ModuleCat.{u} k) :
    (tensorCenteredHom V).toHom.toBimoduleFunctor.toFunctor =
      tensorRight (C := ModuleCat.{u} k) V :=
  rfl

/-- The functor underlying `tensorCenteredHom V` is isomorphic to `V ⊗ -`, by the symmetry. -/
noncomputable def tensorCenteredHomIsoTensorLeft (V : ModuleCat.{u} k) :
    (tensorCenteredHom V).toHom.toBimoduleFunctor.toFunctor ≅
      tensorLeft (C := ModuleCat.{u} k) V :=
  (BraidedCategory.tensorLeftIsoTensorRight V).symm

/-- The composite of `tensorCenteredHom V` and `tensorCenteredHom W` sends `m` to
`(m ⊗ V) ⊗ W`. -/
theorem tensorCenteredHom_comp_obj (V W m : ModuleCat.{u} k) :
    (tensorCenteredHom V ≫ tensorCenteredHom W).toHom.toBimoduleFunctor.toFunctor.obj m =
      ((m ⊗ V) ⊗ W : ModuleCat.{u} k) :=
  rfl

/-- Tensoring on the right with a vector space `V` preserves compact objects exactly when
`V` is finite-dimensional. -/
theorem preservesCompactObjects_tensorRight_moduleCat_iff (V : ModuleCat.{u} k) :
    PreservesCompactObjects (tensorRight V) ↔ Module.Finite k V := by
  constructor
  · intro h
    have h1 := h (𝟙_ (ModuleCat.{u} k)) (isFinitelyPresentable_regular k)
    have h2 : Module.Finite k (TensorProduct k k V) := moduleFinite_of_isFinitelyPresentable _ h1
    exact Module.Finite.equiv (TensorProduct.lid k V)
  · intro hV X hX
    have hX' : Module.Finite k X := moduleFinite_of_isFinitelyPresentable _ hX
    have : Module.Finite k (TensorProduct k X V) := inferInstance
    exact isFinitelyPresentable_of_finite k (X ⊗ V)

/-- The centered bimodule functor `tensorCenteredHom V` preserves compact objects exactly
when `V` is finite-dimensional. -/
theorem preservesCompactObjects_tensorCenteredHom_iff (V : ModuleCat.{u} k) :
    PreservesCompactObjects (tensorCenteredHom V).toHom.toBimoduleFunctor.toFunctor ↔
      Module.Finite k V :=
  preservesCompactObjects_tensorRight_moduleCat_iff V

end PrTensorLemmas
