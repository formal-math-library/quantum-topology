import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicActions
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Functors to modules on which an algebra acts

Let `H` be a linear functor to modules over an algebra `D` from a category that is linear over an
algebra `R`.  Then `R` acts on the values of `H`, which are modules over `R ⊗ D`.

## Main definitions and results

* `ModuleCat.linearAction`: the action.
* `ModuleCat.tensorValues`: the functor to modules over `R ⊗ D`.
-/

open CategoryTheory Limits TensorProduct Pretriangulated
open scoped ModuleCat

universe u

noncomputable section

namespace ModuleCat

attribute [local instance] TensorProduct.Algebra.module

variable (k : Type*) {C : Type*} (R : Type u) {D : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring D] [Algebra k D] [Category* C] [Preadditive C] [Linear k C] [Linear R C]
  [∀ X : C, IsScalarTower k R (End X)] (H : C ⥤ ModuleCat.{u} D) [H.Additive] [H.Linear k]

/-- The action of an algebra on the values of a linear functor. -/
def linearAction (X : C) : R →ₐ[k] End (H.obj X) :=
  (H.mapEndAlgHom X).comp (IsScalarTower.toAlgHom k R (End X))

/-- **The functor to modules over the tensor product.** -/
def tensorValues : C ⥤ ModuleCat.{u} (R ⊗[k] D) where
  obj X :=
    let := actionModule (linearAction k R H X)
    have := isScalarTower_actionModule (linearAction k R H X)
    have := smulCommClass_actionModule (linearAction k R H X)
    ModuleCat.of (R ⊗[k] D) (H.obj X)
  map {X Y} f :=
    let := actionModule (linearAction k R H X)
    have := isScalarTower_actionModule (linearAction k R H X)
    have := smulCommClass_actionModule (linearAction k R H X)
    let := actionModule (linearAction k R H Y)
    have := isScalarTower_actionModule (linearAction k R H Y)
    have := smulCommClass_actionModule (linearAction k R H Y)
    ModuleCat.ofHom (X := H.obj X) (Y := H.obj Y)
      { (H.map f).hom.toAddMonoidHom with
        map_smul' := (H.map f).hom.map_tensor_smul fun r x => by
          have h : H.map (r • 𝟙 X) ≫ H.map f = H.map f ≫ H.map (r • 𝟙 Y) := by
            rw [← H.map_comp, ← H.map_comp]
            simp
          exact ConcreteCategory.congr_hom h x }
  map_id X := by
    ext x
    exact congrArg (fun f => f.hom x) (H.map_id X)
  map_comp f g := by
    ext x
    exact congrArg (fun f => f.hom x) (H.map_comp f g)

variable {k R H}

theorem tmul_smul_tensorValues {X : C} (r : R) (d : D) (x : H.obj X) :
    (r ⊗ₜ[k] d) • (show (tensorValues k R H).obj X from x) = H.map (r • 𝟙 X) (d • x) :=
  let := actionModule (linearAction k R H X)
  have := isScalarTower_actionModule (linearAction k R H X)
  have := smulCommClass_actionModule (linearAction k R H X)
  TensorProduct.Algebra.smul_def r d x

/-- Finitely generated values, on an isomorphic module with the action of the algebra. -/
theorem finite_of_tensorValues {X : C} {M : ModuleCat.{u} D} (α : R →ₐ[k] End M) (e : H.obj X ≅ M)
    (he : ∀ r : R, H.map (r • 𝟙 X) ≫ e.hom = e.hom ≫ α r)
    [Module.Finite (R ⊗[k] D) ((tensorValues k R H).obj X)] :
    letI := actionModule α
    haveI := isScalarTower_actionModule α
    haveI := smulCommClass_actionModule α
    Module.Finite (R ⊗[k] D) M :=
  letI := actionModule α
  haveI := isScalarTower_actionModule α
  haveI := smulCommClass_actionModule α
  letI := actionModule (linearAction k R H X)
  haveI := isScalarTower_actionModule (linearAction k R H X)
  haveI := smulCommClass_actionModule (linearAction k R H X)
  let f : (tensorValues k R H).obj X →ₗ[R ⊗[k] D] M :=
    { e.hom.hom.toAddMonoidHom with
      map_smul' := e.hom.hom.map_tensor_smul fun r x => ConcreteCategory.congr_hom (he r) x }
  Module.Finite.of_surjective f (ConcreteCategory.bijective_of_isIso e.hom).2

instance : (tensorValues k R H).Additive where
  map_add {X Y f g} := by
    ext x
    exact congrArg (fun f => f.hom x) (H.map_add (f := f) (g := g))

instance [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [H.IsHomological] : (tensorValues k R H).IsHomological where
  exact T hT := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      ((shortComplexOfDistTriangle T hT).map H)).1 (H.map_distinguished_exact T hT))

instance (J : Type u) [SmallCategory J] [PreservesColimitsOfShape J H] :
    PreservesColimitsOfShape J (tensorValues k R H) := by
  let e : H ⋙ forget₂ _ AddCommGrpCat ≅ tensorValues k R H ⋙ forget₂ _ AddCommGrpCat.{u} :=
    NatIso.ofComponents fun X => Iso.refl _
  have := preservesColimitsOfShape_of_natIso (J := J) e
  have : ReflectsColimitsOfShape J (forget₂ (ModuleCat.{u} (R ⊗[k] D)) AddCommGrpCat) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves (tensorValues k R H)
    (forget₂ (ModuleCat (R ⊗[k] D)) AddCommGrpCat)

end ModuleCat

end
