import Canon.Lemmas.LanglandsSatake.ExternalProduct.TensorAdditive
import Canon.Lemmas.LanglandsSatake.Fibre.TensorFunctions
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.KFlatTensor
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.TensorUnderlying

/-!
# The tensor product of D-modules over the functions

The tensor product of D-modules on a scheme is additive in both variables, and its tensors of
sections obey the Leibniz rule.  On a smooth scheme over a field of characteristic zero the module
that underlies the tensor product of quasi-coherent D-modules is the tensor product of the
underlying modules.

The constructions are made for an arbitrary functor of pairs, as the tensor product of D-modules is
expensive to unfold.

## Main definitions and results

* `SatakeTheory.dModuleTensor`: the tensor product as a functor of two variables.
* `SatakeTheory.nonempty_dModuleProduct`: the products of sections.
* `SatakeTheory.IsTotalTensor`: tensor products of K-flat complexes.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake
  TensorProduct
open AlgebraicGeometry.Scheme.Modules (tensorObj tensorMap tensorProductSection)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}

section Pairs

/-- A functor of pairs that is additive in the first variable. -/
theorem additive_curry {A B D : Type*} [Category* A] [Category* B] [Category* D] [Preadditive A]
    [Preadditive D] {T : A × B ⥤ D} (h : ∀ (x : B) {y y' : A} (f f' : y ⟶ y'),
      T.map ((f + f', 𝟙 x) : (y, x) ⟶ (y', x)) =
        T.map ((f, 𝟙 x) : (y, x) ⟶ (y', x)) + T.map ((f', 𝟙 x) : (y, x) ⟶ (y', x))) :
    (Functor.curry.obj T).Additive where
  map_add {_ _ f f'} := NatTrans.ext (funext fun x => h x f f')

/-- A functor of pairs that is additive in the second variable. -/
theorem additive_curry_obj_of_pairs {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Preadditive B] [Preadditive D] {T : A × B ⥤ D} {x : A} (h : ∀ {y y' : B} (f f' : y ⟶ y'),
      T.map ((𝟙 x, f + f') : (x, y) ⟶ (x, y')) =
        T.map ((𝟙 x, f) : (x, y) ⟶ (x, y')) + T.map ((𝟙 x, f') : (x, y) ⟶ (x, y'))) :
    ((Functor.curry.obj T).obj x).Additive where
  map_add {_ _ f f'} := h f f'

/-- Products of sections for a functor of pairs of D-modules. -/
theorem nonempty_dModuleProduct_curry {T : SheafOfModules.{u} (differentialOperatorSheaf Z) ×
      SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {α : ∀ M N, tensorObj ((forgetAction Z).obj M) ((forgetAction Z).obj N) ⟶
      (forgetAction Z).obj (T.obj (M, N))}
    (hα : ∀ {M M' N N'} (f : M ⟶ M') (g : N ⟶ N'),
      tensorMap ((forgetAction Z).map f) ((forgetAction Z).map g) ≫ α M' N' =
        α M N ≫ (forgetAction Z).map (T.map ((f, g) : (M, N) ⟶ (M', N'))))
    {t : ∀ (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) (U : Z.left.Opens),
      DSections M U → DSections N U → DSections (T.obj (M, N)) U}
    (ht : ∀ M N U (m : DSections M U) (n : DSections N U),
      (α M N).app U (tensorProductSection ((forgetAction Z).obj M) ((forgetAction Z).obj N) U
        (m ⊗ₜ n)) = t M N U m n)
    (hd : ∀ M N U (v : differentialOperatorsOn Z U), IsVectorField v →
      ∀ (m : DSections M U) (n : DSections N U), operatorSMul (T.obj (M, N)) v (t M N U m n) =
        t M N U (operatorSMul M v m) n + t M N U m (operatorSMul N v n))
    (hi : ∀ M N, isQuasicoherentDModule Z M → isQuasicoherentDModule Z N → IsIso (α M N)) :
    Nonempty (DModuleProduct (Functor.curry.obj T)) :=
  ⟨{ hom := α
     naturality_left := fun f N => (congrArg (fun i => tensorMap _ i ≫ α _ N)
       ((forgetAction Z).map_id N).symm).trans (hα f (𝟙 N))
     naturality_right := fun M _ _ g => (congrArg (fun i => tensorMap i _ ≫ α M _)
       ((forgetAction Z).map_id M).symm).trans (hα (𝟙 M) g)
     leibniz := fun M N U v hv m n =>
       ((congrArg (operatorSMul (T.obj (M, N)) v) (ht M N U m n)).trans (hd M N U v hv m n)).trans
         (congrArg₂ (· + ·) (ht M N U _ n).symm (ht M N U m _).symm)
     isIso := hi }⟩

end Pairs

variable (Z) in
/-- The tensor product of D-modules over the functions, `LanglandsSatake.tensorFunctor`, as a
constant that need not be unfolded. -/
def dModuleTensor : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z) :=
  tensorFunctor Z

instance additive_dModuleTensor : (dModuleTensor Z).Additive :=
  additive_curry fun N _ _ f g => tensorModules_map_add_left f g (𝟙 N)

instance additive_dModuleTensor_obj (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ((dModuleTensor Z).obj M).Additive :=
  additive_curry_obj_of_pairs fun f g => tensorModules_map_add_right (𝟙 M) f g

variable (Z) in
/-- **The tensor product over the functions is a tensor product of D-modules.** -/
theorem nonempty_dModuleProduct [CharZero k] [Smooth Z.hom] :
    Nonempty (DModuleProduct (dModuleTensor Z)) :=
  nonempty_dModuleProduct_curry tensorUnderlyingHom_naturality tensorUnderlyingHom_app
    (fun _ _ _ _ hv m n => operatorSMul_sectionTensor_of_isVectorField hv m n)
    fun _ _ hM hN => isIso_tensorUnderlyingHom hM hN

/-- A functor of two K-flat complexes of D-modules that is given by the total complexes of the
tensor product over the functions. -/
structure IsTotalTensor (m : (isKFlatDModuleComplex Z).FullSubcategory ×
    (isKFlatDModuleComplex Z).FullSubcategory ⥤ (isKFlatDModuleComplex Z).FullSubcategory) :
    Prop where
  /-- The natural isomorphism with total complexes. -/
  nonempty_iso : Nonempty (m ⋙ (isKFlatDModuleComplex Z).ι ≅
    (isKFlatDModuleComplex Z).ι.prod (isKFlatDModuleComplex Z).ι ⋙ totalPairs (dModuleTensor Z))

end SatakeTheory

end
