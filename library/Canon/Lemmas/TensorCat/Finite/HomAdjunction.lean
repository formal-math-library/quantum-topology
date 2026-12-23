/-
The adjunction between the tensor product with an object carrying an action of an algebra
and the functor of morphisms out of that object, on finitely generated modules.
-/
import Canon.Lemmas.TensorCat.FiniteModules.EilenbergWatts
import Canon.Lemmas.TensorCat.FiniteModules.Universal
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The tensor–hom adjunction for an object with an action of an algebra

Let `R` be a finite-dimensional algebra over a field `k`, let `L` be a `k`-linear category
with finite colimits and finite-dimensional morphism spaces, and let `Z` be an object of
`L` with a right action `a : R → (End Z)ᵐᵒᵖ` of `R`.

* `homFunctorFG k Z a`: the functor `W ↦ (Z ⟶ W)` from `L` to finitely generated left
  `R`-modules.
* `actionTensor k Z a`: the functor `X ↦ X ⊗_R Z` from finitely generated left `R`-modules
  to `L`, the left adjoint of the functor of morphisms out of `Z` relative to the inclusion
  of finitely generated modules.
* `actionTensorAdjunction k Z a`: the adjunction between the two.
* `actionTensorRingIso k Z a`: the isomorphism `R ⊗_R Z ≅ Z`.
* `unit_app_ring_comp`: the unit of the adjunction at the module `R`, followed by the map
  induced by `R ⊗_R Z ≅ Z`, sends `r` to the action of `r` on `Z`.

Everything is stated in Mathlib's terms and those of
`Canon.Lemmas.TensorCat.FiniteModules.EilenbergWatts`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe v u₂ w

namespace TensorCat.FiniteModules

section HomFunctorFG

variable (k : Type w) [Field k] {R : Type v} [Ring R] [Algebra k R]
variable {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
variable (Z : L) (a : R →ₐ[k] (End Z)ᵐᵒᵖ)

/-- The action of the algebra on the morphisms out of `Z` restricts to the scalar action of
the ground field: the scalar `c` acts as the element `c • 1` of the algebra. -/
theorem actionModule_algebraMap_smul (W : L) (c : k) (g : Z ⟶ W) :
    (a (algebraMap k R c)).unop ≫ g = c • g := by
  rw [AlgHom.commutes]
  change (c • 𝟙 Z) ≫ g = c • g
  rw [Linear.smul_comp, Category.id_comp]

/-- If the space of morphisms from `Z` to `W` is finite dimensional over the ground field,
then it is a finitely generated module over the algebra acting on `Z`. -/
theorem finite_homObj (W : L) [Module.Finite k (Z ⟶ W)] :
    Module.Finite R (homObj k Z a W) := by
  let _ : Module R (Z ⟶ W) := actionModule k Z a W
  have : IsScalarTower k R (Z ⟶ W) := by
    refine ⟨fun c r g => ?_⟩
    change (a (c • r)).unop ≫ g = c • ((a r).unop ≫ g)
    rw [map_smul, MulOpposite.unop_smul, Linear.smul_comp]
  exact Module.Finite.of_restrictScalars_finite k R (Z ⟶ W)

variable [∀ W : L, Module.Finite k (Z ⟶ W)]

/-- The functor `W ↦ (Z ⟶ W)` from `L` to finitely generated left modules over an algebra
`R` acting on `Z` from the right, when the morphism spaces out of `Z` are finite
dimensional. -/
def homFunctorFG : L ⥤ FGModuleCat.{v} R :=
  ObjectProperty.lift _ (homFunctor k Z a) fun W => finite_homObj k Z a W

/-- The functor of morphisms out of `Z` to finitely generated modules, followed by the
inclusion into all modules, is the functor of morphisms out of `Z`. -/
theorem homFunctorFG_comp_forget :
    homFunctorFG k Z a ⋙ forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R) = homFunctor k Z a :=
  rfl

instance homFunctorFG_additive : (homFunctorFG k Z a).Additive where
  map_add {W W' u u'} := by
    apply ObjectProperty.hom_ext
    exact (homFunctor k Z a).map_add

open ModuleCat in
instance homFunctorFG_linear : (homFunctorFG k Z a).Linear k where
  map_smul {W W'} u c := by
    apply ObjectProperty.hom_ext
    exact homFunctor_map_smul k Z a c u

end HomFunctorFG

section Adjunction

variable (k : Type w) [Field k] {R : Type v} [Ring R] [Algebra k R] [IsNoetherianRing R]
variable {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L]
variable (Z : L) (a : R →ₐ[k] (End Z)ᵐᵒᵖ)

/-- The functor `X ↦ X ⊗_R Z` from finitely generated left `R`-modules to `L`, for an
object `Z` of `L` with a right action of `R`: the left adjoint of the functor of morphisms
out of `Z`, relative to the inclusion of finitely generated modules in all modules. -/
noncomputable def actionTensor : FGModuleCat.{v} R ⥤ L :=
  Functor.relativeLeftAdjoint (homFunctor k Z a)
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)) (leftAdjointObjIsDefined_fgModuleCat k Z a)

/-- Morphisms `X ⊗_R Z ⟶ W` are the module homomorphisms from `X` to the morphisms
`Z ⟶ W`. -/
noncomputable def actionTensorHomEquiv (X : FGModuleCat.{v} R) (W : L) :
    ((actionTensor k Z a).obj X ⟶ W) ≃
      ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X ⟶ (homFunctor k Z a).obj W) :=
  Functor.relativeHomEquiv (homFunctor k Z a)
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)) (leftAdjointObjIsDefined_fgModuleCat k Z a)
    X W

/-- The bijection `(X ⊗_R Z ⟶ W) ≃ (X ⟶ (Z ⟶ W))` is natural in `W`. -/
theorem actionTensorHomEquiv_comp {X : FGModuleCat.{v} R} {W W' : L}
    (f : (actionTensor k Z a).obj X ⟶ W) (g : W ⟶ W') :
    actionTensorHomEquiv k Z a X W' (f ≫ g) =
      actionTensorHomEquiv k Z a X W f ≫ (homFunctor k Z a).map g :=
  Functor.relativeHomEquiv_comp _ _ _ f g

/-- The bijection `(X ⊗_R Z ⟶ W) ≃ (X ⟶ (Z ⟶ W))` is natural in `X`. -/
theorem actionTensorHomEquiv_map_comp {X X' : FGModuleCat.{v} R} {W : L} (f : X ⟶ X')
    (g : (actionTensor k Z a).obj X' ⟶ W) :
    actionTensorHomEquiv k Z a X W ((actionTensor k Z a).map f ≫ g) =
      f.hom ≫ actionTensorHomEquiv k Z a X' W g :=
  Functor.relativeHomEquiv_map_comp _ _ _ f g

instance actionTensor_additive : (actionTensor k Z a).Additive :=
  haveI : (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).Additive := ⟨rfl⟩
  Functor.additive_relativeLeftAdjoint _ _ _

instance actionTensor_preservesFiniteColimits : PreservesFiniteColimits (actionTensor k Z a) :=
  Functor.preservesFiniteColimits_relativeLeftAdjoint _ _ _

open ModuleCat in
instance actionTensor_linear : (actionTensor k Z a).Linear k :=
  haveI : (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).Additive := ⟨rfl⟩
  haveI : (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).Linear k := ⟨fun _ _ => rfl⟩
  haveI : (homFunctor k Z a).Linear k := ⟨fun u c => homFunctor_map_smul k Z a c u⟩
  ⟨fun f c => Functor.relativeLeftAdjoint_map_smul _ _ _ k f c⟩

omit [IsNoetherianRing R] [HasFiniteColimits L] in
/-- The universal element of the module `R`: the module homomorphism from `R` to the
endomorphisms of `Z` that sends `r` to the action of `r`. -/
def ringActionHom :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj (FGModuleCat.of R R) ⟶
      (homFunctor k Z a).obj Z :=
  (corepresentableByRing k Z a).homEquiv (𝟙 Z)

omit [IsNoetherianRing R] [HasFiniteColimits L] in
/-- The universal element sends `r` to the action of `r` on `Z`. -/
theorem ringActionHom_apply (r : R) :
    (ringActionHom k Z a).hom r = homObj.ofHom k Z a ((a r).unop) := by
  change homObj.ofHom k Z a ((a r).unop ≫ 𝟙 Z) = _
  rw [Category.comp_id]

/-- The isomorphism `R ⊗_R Z ≅ Z`: both objects corepresent the functor that sends `W` to
the module homomorphisms from `R` to the morphisms `Z ⟶ W`. -/
noncomputable def actionTensorRingIso : (actionTensor k Z a).obj (FGModuleCat.of R R) ≅ Z where
  hom := (actionTensorHomEquiv k Z a (FGModuleCat.of R R) Z).symm (ringActionHom k Z a)
  inv := (corepresentableByRing k Z a).homEquiv.symm
    (actionTensorHomEquiv k Z a (FGModuleCat.of R R) _ (𝟙 _))
  hom_inv_id := by
    apply (actionTensorHomEquiv k Z a (FGModuleCat.of R R) _).injective
    rw [actionTensorHomEquiv_comp, Equiv.apply_symm_apply]
    exact ((corepresentableByRing k Z a).homEquiv_comp _ (𝟙 Z)).symm.trans
      ((congrArg (corepresentableByRing k Z a).homEquiv (Category.id_comp _)).trans
        (Equiv.apply_symm_apply _ _))
  inv_hom_id := by
    apply (corepresentableByRing k Z a).homEquiv.injective
    refine ((corepresentableByRing k Z a).homEquiv_comp _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    refine (actionTensorHomEquiv_comp k Z a (𝟙 _) _).symm.trans ?_
    rw [Category.id_comp]
    exact Equiv.apply_symm_apply _ _

/-- Under the adjunction bijection, the isomorphism `R ⊗_R Z ≅ Z` is the universal element
of the module `R`. -/
theorem actionTensorHomEquiv_actionTensorRingIso_hom :
    actionTensorHomEquiv k Z a (FGModuleCat.of R R) Z (actionTensorRingIso k Z a).hom =
      ringActionHom k Z a :=
  Equiv.apply_symm_apply _ _

variable [∀ W : L, Module.Finite k (Z ⟶ W)]

/-- Morphisms of finitely generated modules into the module of morphisms out of `Z` are the
morphisms of modules into it. -/
def fgHomEquiv (X : FGModuleCat.{v} R) (W : L) :
    (X ⟶ (homFunctorFG k Z a).obj W) ≃
      ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X ⟶ (homFunctor k Z a).obj W) where
  toFun f := f.hom
  invFun g := ObjectProperty.homMk g
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tensor–hom adjunction: the functor `X ↦ X ⊗_R Z` from finitely generated left
`R`-modules to `L` is left adjoint to the functor `W ↦ (Z ⟶ W)`. -/
noncomputable def actionTensorAdjunction : actionTensor k Z a ⊣ homFunctorFG k Z a :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X W => (actionTensorHomEquiv k Z a X W).trans (fgHomEquiv k Z a X W).symm
      homEquiv_naturality_left_symm := fun {X' X W} f g => by
        apply (actionTensorHomEquiv k Z a X' W).injective
        rw [actionTensorHomEquiv_map_comp]
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        rfl
      homEquiv_naturality_right := fun {X W W'} f g => by
        apply (fgHomEquiv k Z a X W').injective
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        exact actionTensorHomEquiv_comp k Z a f g }

/-- The adjunction bijection of the tensor–hom adjunction is the bijection of the relative
left adjoint. -/
theorem actionTensorAdjunction_homEquiv_hom (X : FGModuleCat.{v} R) (W : L)
    (f : (actionTensor k Z a).obj X ⟶ W) :
    ((actionTensorAdjunction k Z a).homEquiv X W f).hom = actionTensorHomEquiv k Z a X W f := by
  rw [actionTensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The unit of the tensor–hom adjunction at the module `R`, followed by the map induced by
`R ⊗_R Z ≅ Z`, is the universal element `r ↦` (the action of `r` on `Z`). -/
theorem unit_app_ring_comp :
    ((actionTensorAdjunction k Z a).unit.app (FGModuleCat.of R R) ≫
        (homFunctorFG k Z a).map (actionTensorRingIso k Z a).hom).hom =
      ringActionHom k Z a := by
  have h : (actionTensorAdjunction k Z a).unit.app (FGModuleCat.of R R) ≫
      (homFunctorFG k Z a).map (actionTensorRingIso k Z a).hom =
        (actionTensorAdjunction k Z a).homEquiv _ _ (actionTensorRingIso k Z a).hom :=
    (Adjunction.homEquiv_unit (actionTensorAdjunction k Z a) _ _ _).symm
  rw [h, actionTensorAdjunction_homEquiv_hom, actionTensorHomEquiv_actionTensorRingIso_hom]

/-- If the algebra `R` acts on `Z` through a bijection onto the endomorphisms of `Z`, then
the unit of the tensor–hom adjunction at the module `R` is an isomorphism. -/
theorem isIso_unit_app_ring (ha : Function.Bijective a) :
    IsIso ((actionTensorAdjunction k Z a).unit.app (FGModuleCat.of R R)) := by
  have h1 : IsIso ((actionTensorAdjunction k Z a).unit.app (FGModuleCat.of R R) ≫
      (homFunctorFG k Z a).map (actionTensorRingIso k Z a).hom) := by
    apply isIso_of_bijective
    rw [unit_app_ring_comp]
    constructor
    · intro r s hrs
      have hr := ringActionHom_apply k Z a r
      have hs := ringActionHom_apply k Z a s
      exact ha.1 (MulOpposite.unop_injective (hr.symm.trans (hrs.trans hs)))
    · intro g
      obtain ⟨r, hr⟩ := ha.2 (MulOpposite.op (homObj.toHom k Z a g))
      refine ⟨r, (ringActionHom_apply k Z a r).trans ?_⟩
      rw [hr]
      rfl
  exact IsIso.of_isIso_comp_right _ ((homFunctorFG k Z a).map (actionTensorRingIso k Z a).hom)

end Adjunction

end TensorCat.FiniteModules
