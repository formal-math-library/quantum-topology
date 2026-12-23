/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Pullback
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.StalkTensors

/-!
# Inverse images and tensor products on stalks

The inverse image along a map of smooth schemes, and its tensor product with a fixed D-module, are
tensor products on stalks with one module over the functions, naturally.

## Main results

* `SatakeTheory.isTensorAt_modulePullback`, `SatakeTheory.isTensorAt_tensorPullback`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  LanglandsSatake TensorProduct

namespace SatakeTheory

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] (f : Z ⟶ X)

omit [Smooth Z.hom] in
/-- Inverse images are tensor products on stalks. -/
theorem isTensorAt_modulePullback (z : Z.left) :
    IsTensorAt (modulePullback f) (f.left z) z := by
  let := (f.left.stalkMap z).hom.toAlgebra
  obtain ⟨e, he⟩ := exists_transferStalkEquiv f z
  exact ⟨Z.left.presheaf.stalk z, inferInstance, inferInstance,
    fun N => (e N).toAddEquiv, fun N N' g t => he N N' g t⟩

omit [CharZero k] [Smooth Z.hom] in
/-- The identification of the stalks of tensor products is natural. -/
theorem tensorStalkMap_naturality (P : SheafOfModules.{u} (differentialOperatorSheaf Z))
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (g : N ⟶ N') (z : Z.left)
    (t : dStalk P z ⊗[Z.left.presheaf.stalk z] dStalk N z) :
    tensorStalkMap P N' z ((stalkLinearMap g z).lTensor _ t) =
      stalkLinearMap ((tensorModules Z).map ((𝟙 P, g) : (P, N) ⟶ (P, N'))) z
        (tensorStalkMap P N z t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact (map_zero (stalkLinearMap ((tensorModules Z).map ((𝟙 P, g) : (P, N) ⟶ (P, N'))) z)).symm
  | add t t' h h' =>
    rw [map_add, map_add, map_add, h, h']
    exact (map_add (stalkLinearMap
      ((tensorModules Z).map ((𝟙 P, g) : (P, N) ⟶ (P, N'))) z) _ _).symm
  | tmul a b =>
    obtain ⟨U, hz, m, n, -, rfl, rfl, -⟩ := exists_two_germs P N a b 0
    rw [LinearMap.lTensor_tmul, stalkLinearMap_germ, tensorStalkMap_germ, tensorStalkMap_germ]
    refine Eq.trans ?_ (stalkLinearMap_germ _ hz _).symm
    exact congrArg _ (tensorModules_map_sectionTensor (𝟙 P) g m n).symm

/-- Tensor products with inverse images are tensor products on stalks. -/
theorem isTensorAt_tensorPullback (P : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (z : Z.left) : IsTensorAt (modulePullback f ⋙ (Functor.curry.obj (tensorModules Z)).obj P)
      (f.left z) z := by
  let := (f.left.stalkMap z).hom.toAlgebra
  let : Module (X.left.presheaf.stalk (f.left z)) (dStalk P z) :=
    Module.compHom _ (f.left.stalkMap z).hom
  have : IsScalarTower (X.left.presheaf.stalk (f.left z)) (Z.left.presheaf.stalk z) (dStalk P z) :=
    ⟨fun a b p => mul_smul _ _ _⟩
  obtain ⟨e, he⟩ := exists_transferStalkEquiv f z
  let a (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (X.left.presheaf.stalk (f.left z))
      (Z.left.presheaf.stalk z) (Z.left.presheaf.stalk z) (dStalk P z)
        (dStalk N (f.left z))).symm.toAddEquiv
  let b (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    (TensorProduct.congr (LinearEquiv.refl (Z.left.presheaf.stalk z) (dStalk P z))
      (e N)).toAddEquiv
  let c (N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    AddEquiv.ofBijective (tensorStalkMap P N z) (bijective_tensorStalkMap P N z)
  refine ⟨dStalk P z, inferInstance, inferInstance, fun N => ((a N).trans (b N)).trans (c _),
    fun N N' g t => ?_⟩
  refine (congrArg (tensorStalkMap P _ z) ?_).trans
    (tensorStalkMap_naturality P ((modulePullback f).map g) z (b N (a N t)))
  change b N' (a N' ((stalkLinearMap g (f.left z)).lTensor (dStalk P z) t)) = _
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' h h' => simp only [map_add, h, h']
  | tmul p n =>
    have h := he N N' g (1 ⊗ₜ n)
    rw [LinearMap.baseChange_tmul] at h
    rw [LinearMap.lTensor_tmul]
    exact congrArg (p ⊗ₜ[Z.left.presheaf.stalk z] ·) h

end SatakeTheory
