import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.BaseChangeTor
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSection

/-!
# The inverse image of a tensor product with a module from a factor has no higher Tor

Let `f : Z' ⟶ Z` and `q : Z ⟶ T` be maps such that `q` and `f q` are flat, `P` a D-module on `Z`
with stalks flat over the functions and `B` one on `T`. Then `P ⊗ q^* B` has no higher Tor with
the transfer bimodule of `f`: this effaces the derived inverse images of exterior products.

## Main results

* `LanglandsSatake.exists_stalkTensorEquiv`
* `LanglandsSatake.isTorAcyclicAt_tensor_transferPullback`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **The stalks of a tensor product over the functions, linearly.** -/
theorem exists_stalkTensorEquiv [Smooth X.hom]
    (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left) :
    Nonempty (StalkProduct M N x ≃ₗ[X.left.presheaf.stalk x]
      ↑(TopCat.Presheaf.stalk (tensorOverFunctions M N).val.presheaf x)) :=
  ⟨(AddEquiv.ofBijective _ (bijective_tensorStalkMap M N x)).toLinearEquiv
    (tensorStalkMap_smul M N x)⟩

variable {Z' Z T : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth T.hom] (f : Z' ⟶ Z)
  (q : Z ⟶ T) [Flat q.left] [Flat (f ≫ q).left]

/-- **No higher Tor.** The tensor product of a module with stalks flat over the functions with the
inverse image of any module from `T` has no higher Tor with the transfer bimodule of `f`. -/
theorem isTorAcyclicAt_tensor_transferPullback
    (P : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (B : SheafOfModules.{u} (differentialOperatorSheaf T)) (z : Z'.left)
    (hP : Module.Flat (Z.left.presheaf.stalk (f.left z))
      ↑(TopCat.Presheaf.stalk P.val.presheaf (f.left z))) :
    (transferBimodule f).IsTorAcyclicAt z
      ((DerivedTensor.moduleStalk (differentialOperatorSheaf Z).obj (f.left z)).obj
        (tensorOverFunctions P (transferPullback q B)).val) := by
  let A := Z.left.presheaf.stalk (f.left z)
  let R := T.left.presheaf.stalk (q.left (f.left z))
  let C := Z'.left.presheaf.stalk z
  let : Algebra R A := (q.left.stalkMap (f.left z)).hom.toAlgebra
  let := stalkPullbackModule f z
  let : Module R C := Module.compHom C (algebraMap R A)
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat R A := Flat.stalkMap q.left (f.left z)
  have : Module.Flat R C := by
    have h := Flat.stalkMap (f ≫ q).left z
    rw [show (f ≫ q).left.stalkMap z = q.left.stalkMap (f.left z) ≫ f.left.stalkMap z from
      Scheme.Hom.stalkMap_comp f.left q.left z] at h
    exact h
  obtain ⟨e, -⟩ := exists_transferStalkEquiv q (f.left z)
  obtain ⟨w⟩ := exists_stalkTensorEquiv P (transferPullback q B) (f.left z)
  have hN : IsBaseChangeAcyclic R A ↑(TopCat.Presheaf.stalk
      (tensorOverFunctions P (transferPullback q B)).val.presheaf (f.left z)) :=
    (IsBaseChangeAcyclic.tensor_baseChange (R := R) (A := A)
        ↑(TopCat.Presheaf.stalk P.val.presheaf (f.left z))
        ↑(TopCat.Presheaf.stalk B.val.presheaf (q.left (f.left z)))).of_linearEquiv
      (w.symm.trans (TensorProduct.congr (LinearEquiv.refl A _) (e B).symm))
  obtain ⟨U, hzU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Z) (f.left z)
  let Φ := stalkFrame Z hU c hzU
  have hT := isInducedRight_transferStalk f hU c hzU
  refine (transferBimodule f).isTorAcyclicAt_of_exact _ fun Pr i => ?_
  let M := fun j => (Pr.augmentedX j : Type u)
  let _ : ∀ j, Module A (M j) := fun j => Module.compHom (M j) Φ.coeff
  have hM0 : IsBaseChangeAcyclic R A (M 0) := hN
  have : ∀ j, Module.Flat A (M (j + 1)) := fun j =>
    have := Pr.projective_augmentedX j
    Φ.isFlatLeft_of_projective
  let d : ∀ j, M (j + 1) →ₗ[A] M j := fun j =>
    { toFun := Pr.augmentedD j
      map_add' := map_add (Pr.augmentedD j)
      map_smul' := fun r m => (Pr.augmentedD j).map_smul _ m }
  have hlin : ∀ j (r : A) (y : M j), Φ.coeff r • (show Pr.augmentedX j from y) = r • y :=
    fun _ _ _ => rfl
  have key := hM0.exact_lTensor C M d Pr.augmentedD_zero_surjective Pr.exact_augmentedD i
  have hd : ∀ j y, hT.tensorEquiv (hlin j) (BalancedTensorProduct.map
      (M := (transferBimodule f).RightStalk z) LinearMap.id (Pr.augmentedD j) y) =
      (d j).lTensor C (hT.tensorEquiv (hlin (j + 1)) y) := fun j y =>
    hT.tensorEquiv_map (hlin (j + 1)) (hlin j) (Pr.augmentedD j) (d j) (fun _ => rfl) y
  intro y
  constructor
  · intro hy
    obtain ⟨t, ht⟩ := (key (hT.tensorEquiv (hlin (i + 1)) y)).1 (by rw [← hd, hy, map_zero])
    refine ⟨(hT.tensorEquiv (hlin (i + 1 + 1))).symm t,
      (hT.tensorEquiv (hlin (i + 1))).injective ?_⟩
    rw [hd, AddEquiv.apply_symm_apply, ht]
  · rintro ⟨t, rfl⟩
    refine (hT.tensorEquiv (hlin i)).injective ?_
    rw [hd, hd, key.apply_apply_eq_zero, map_zero]

end SatakePackage.LanglandsSatake

end
