/-
The braided monoidal functor from the Drinfeld centre of a category to the Drinfeld centre of
the dual category with the reversed tensor product.
-/
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Canon.Lemmas.TensorCat.CenterAction
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The centre maps to the centre of the dual category

Let `C` act on `M`. A central object `Z` gives the module endofunctor `Z ⊙ₗ -`, and the module
structure `H (Z ⊙ₗ n) ≅ Z ⊙ₗ H n` of a module endofunctor `H` is a half-braiding of it in the
monoidal opposite of the category of module endofunctors. This is a braided monoidal functor
`TensorCat.DoubleCentralizer.centerFunctor k C M`, from the centre of `C` to the centre of
`(ModuleEnd k C M)ᴹᵒᵖ`. On underlying objects it is the composite of the monoidal functor
`Z ↦ Z ⊙ₗ -` to the module endofunctors with the monoidal functor from a braided category to
its monoidal opposite.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxMonoidal Functor.OplaxMonoidal MonoidalOpposite

noncomputable section

namespace TensorCat.DoubleCentralizer

variable (k : Type w) [Ring k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- The functor `Z ↦ Z ⊙ₗ -` from the centre to the module endofunctors. -/
def toModuleEnd : Center C ⥤ ModuleEnd k C M where
  obj Z := centerObj k M Z
  map f := centerMap k M f
  map_id Z := by ext n; simp
  map_comp f g := by ext n; simp

/-- The functor `Z ↦ Z ⊙ₗ -` is monoidal, by the constraints of the action. -/
instance : (toModuleEnd k C M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := centerUnitIso k M
      μIso := fun Z Z' => centerTensorIso k M Z Z'
      μIso_hom_natural_left := fun {Z Z'} f W => by
        refine ModuleEnd.hom_ext fun n => ?_
        change f.f ⊵ₗ (W.1 ⊙ₗ n) ≫ (αₗ Z'.1 W.1 n).inv = (αₗ Z.1 W.1 n).inv ≫ (f.f ▷ W.1) ⊵ₗ n
        simp
      μIso_hom_natural_right := fun {Z Z'} W f => by
        refine ModuleEnd.hom_ext fun n => ?_
        change W.1 ⊴ₗ f.f ⊵ₗ n ≫ (αₗ W.1 Z'.1 n).inv = (αₗ W.1 Z.1 n).inv ≫ (W.1 ◁ f.f) ⊵ₗ n
        simp
      associativity := fun X Y Z => by
        refine ModuleEnd.hom_ext fun n => ?_
        change (αₗ X.1 Y.1 (Z.1 ⊙ₗ n)).inv ≫ (αₗ (X.1 ⊗ Y.1) Z.1 n).inv ≫
            (α_ X.1 Y.1 Z.1).hom ⊵ₗ n =
          𝟙 _ ≫ X.1 ⊴ₗ (αₗ Y.1 Z.1 n).inv ≫ (αₗ X.1 (Y.1 ⊗ Z.1) n).inv
        simp [associator_hom_actionHomLeft]
      left_unitality := fun X => by
        refine ModuleEnd.hom_ext fun n => ?_
        change 𝟙 _ = (λₗ (X.1 ⊙ₗ n)).inv ≫ (αₗ (𝟙_ C) X.1 n).inv ≫ (λ_ X.1).hom ⊵ₗ n
        simp
      right_unitality := fun X => by
        refine ModuleEnd.hom_ext fun n => ?_
        change 𝟙 _ = X.1 ⊴ₗ (λₗ n).inv ≫ (αₗ X.1 (𝟙_ C) n).inv ≫ (ρ_ X.1).hom ⊵ₗ n
        simp }

/-- The functor from the centre to the module endofunctors with the reversed tensor product:
the braiding identifies the centre with its monoidal opposite. -/
def toModuleEndMop : Center C ⥤ (ModuleEnd k C M)ᴹᵒᵖ :=
  mopFunctor (Center C) ⋙ (toModuleEnd k C M).mopLift

instance : (toModuleEndMop k C M).Monoidal :=
  inferInstanceAs (mopFunctor (Center C) ⋙ (toModuleEnd k C M).mopLift).Monoidal

/-- The unit constraint of `toModuleEndMop`. -/
theorem natTrans_ε_toModuleEndMop_app (n : M) :
    (ModuleEnd.natTrans (ε (toModuleEndMop k C M)).unmop).app n = (λₗ n).inv := by
  change (λₗ n).inv ≫ 𝟙 (𝟙_ C) ⊵ₗ n = _
  simp

variable {C M}

/-- The module structure of `H` as an isomorphism `H ∘ (Z ⊙ₗ -) ≅ (Z ⊙ₗ -) ∘ H`. -/
def swapIso (Z : Center C) (H : ModuleEnd k C M) :
    H ⊗ centerObj k M Z ≅ centerObj k M Z ⊗ H :=
  ModuleEnd.isoMk (NatIso.ofComponents
    (fun n => ⟨δₗ H.toFunctor Z.1 n, μₗ H.toFunctor Z.1 n,
      δₗ_comp_μₗ _ _ _, μₗ_comp_δₗ _ _ _⟩)
    (fun {n n'} g => by
      change H.toFunctor.map (Z.1 ⊴ₗ g) ≫ δₗ H.toFunctor Z.1 n' =
        δₗ H.toFunctor Z.1 n ≫ Z.1 ⊴ₗ H.toFunctor.map g
      simp))
    (fun c n => by
      change (H.toFunctor.map (centerAction Z c n).inv ≫ δₗ H.toFunctor c (Z.1 ⊙ₗ n)) ≫
          c ⊴ₗ δₗ H.toFunctor Z.1 n =
        δₗ H.toFunctor Z.1 (c ⊙ₗ n) ≫ Z.1 ⊴ₗ δₗ H.toFunctor c n ≫
          (centerAction Z c (H.toFunctor.obj n)).inv
      simp only [centerAction_inv, Functor.map_comp, Category.assoc]
      rw [← δₗ_associativity, δₗ_naturality_left_assoc, ← reassoc_of% δₗ_associativity_inv])

/-- The half-braiding of `Z ⊙ₗ -` in the module endofunctors with the reversed tensor product. -/
def centerHalfBraiding (Z : Center C) :
    HalfBraiding (C := (ModuleEnd k C M)ᴹᵒᵖ) (mop (centerObj k M Z)) where
  β U := (swapIso k Z U.unmop).mop
  monoidal U U' := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n => by
    change U'.unmop.toFunctor.map (δₗ U.unmop.toFunctor Z.1 n) ≫
        δₗ U'.unmop.toFunctor Z.1 (U.unmop.toFunctor.obj n) =
      𝟙 _ ≫ U'.unmop.toFunctor.map (δₗ U.unmop.toFunctor Z.1 n) ≫
        𝟙 _ ≫ δₗ U'.unmop.toFunctor Z.1 (U.unmop.toFunctor.obj n) ≫ 𝟙 _
    simp)
  naturality f := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n =>
    (ModuleEnd.δₗ_natTrans f.unmop Z.1 n).symm)

variable (C M)

/-- The functor from the centre of `C` to the centre of the dual category with the reversed
tensor product, on objects and morphisms. -/
def centerFunctor : Center C ⥤ Center (ModuleEnd k C M)ᴹᵒᵖ where
  obj Z := ⟨mop (centerObj k M Z), centerHalfBraiding k Z⟩
  map f :=
    { f := (centerMap k M f).mop
      comm := fun U => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n =>
        δₗ_naturality_left U.unmop.toFunctor f.f n) }
  map_id Z := Center.ext _ _ (Quiver.Hom.unmop_inj ((toModuleEnd k C M).map_id Z))
  map_comp f g := Center.ext _ _ (Quiver.Hom.unmop_inj ((toModuleEnd k C M).map_comp f g))

/-- The unit constraint commutes with the half-braidings. -/
theorem ε_comm (U : (ModuleEnd k C M)ᴹᵒᵖ) :
    ε (toModuleEndMop k C M) ▷ U ≫ (((centerFunctor k C M).obj (𝟙_ (Center C))).2.β U).hom =
      ((𝟙_ (Center (ModuleEnd k C M)ᴹᵒᵖ)).2.β U).hom ≫ U ◁ ε (toModuleEndMop k C M) := by
  refine Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n => ?_)
  change U.unmop.toFunctor.map ((ModuleEnd.natTrans (ε (toModuleEndMop k C M)).unmop).app n) ≫
      δₗ U.unmop.toFunctor (𝟙_ C) n =
    (𝟙 _ ≫ 𝟙 _) ≫
      (ModuleEnd.natTrans (ε (toModuleEndMop k C M)).unmop).app (U.unmop.toFunctor.obj n)
  rw [natTrans_ε_toModuleEndMop_app, natTrans_ε_toModuleEndMop_app, Category.comp_id]
  exact (δₗ_unitality_inv U.unmop.toFunctor n).symm.trans (Category.id_comp _).symm

/-- The tensorator commutes with the half-braidings. -/
theorem μ_comm (X Y : Center C) (U : (ModuleEnd k C M)ᴹᵒᵖ) :
    μ (toModuleEndMop k C M) X Y ▷ U ≫ (((centerFunctor k C M).obj (X ⊗ Y)).2.β U).hom =
      (((centerFunctor k C M).obj X ⊗ (centerFunctor k C M).obj Y).2.β U).hom ≫
        U ◁ μ (toModuleEndMop k C M) X Y := by
  refine Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n => ?_)
  change U.unmop.toFunctor.map ((αₗ Y.1 X.1 n).inv ≫ (Y.2.β X.1).hom ⊵ₗ n) ≫
      δₗ U.unmop.toFunctor (X.1 ⊗ Y.1) n =
    (𝟙 _ ≫ δₗ U.unmop.toFunctor Y.1 (X.1 ⊙ₗ n) ≫ 𝟙 _ ≫
      Y.1 ⊴ₗ δₗ U.unmop.toFunctor X.1 n ≫ 𝟙 _) ≫
      (αₗ Y.1 X.1 (U.unmop.toFunctor.obj n)).inv ≫
        (Y.2.β X.1).hom ⊵ₗ U.unmop.toFunctor.obj n
  simp only [Category.id_comp, Category.comp_id, Category.assoc, Functor.map_comp]
  rw [δₗ_naturality_left, ← reassoc_of% δₗ_associativity_inv]

/-- The unit constraint in the centre. -/
def centerFunctorεIso : 𝟙_ (Center (ModuleEnd k C M)ᴹᵒᵖ) ≅ (centerFunctor k C M).obj (𝟙_ _) :=
  haveI : IsIso (Center.Hom.f (X := 𝟙_ (Center (ModuleEnd k C M)ᴹᵒᵖ))
      (Y := (centerFunctor k C M).obj (𝟙_ _))
      ⟨ε (toModuleEndMop k C M), ε_comm k C M⟩) :=
    inferInstanceAs (IsIso (ε (toModuleEndMop k C M)))
  Center.isoMk ⟨ε (toModuleEndMop k C M), ε_comm k C M⟩

/-- The tensorator in the centre. -/
def centerFunctorμIso (X Y : Center C) :
    (centerFunctor k C M).obj X ⊗ (centerFunctor k C M).obj Y ≅
      (centerFunctor k C M).obj (X ⊗ Y) :=
  haveI : IsIso (Center.Hom.f
      (X := (centerFunctor k C M).obj X ⊗ (centerFunctor k C M).obj Y)
      (Y := (centerFunctor k C M).obj (X ⊗ Y))
      ⟨μ (toModuleEndMop k C M) X Y, μ_comm k C M X Y⟩) :=
    inferInstanceAs (IsIso (μ (toModuleEndMop k C M) X Y))
  Center.isoMk ⟨μ (toModuleEndMop k C M) X Y, μ_comm k C M X Y⟩

/-- The functor between the centres is monoidal. -/
instance centerFunctorMonoidal : (centerFunctor k C M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := centerFunctorεIso k C M
      μIso := centerFunctorμIso k C M
      μIso_hom_natural_left := fun f X =>
        Center.ext _ _ (μ_natural_left (toModuleEndMop k C M) f X)
      μIso_hom_natural_right := fun X f =>
        Center.ext _ _ (μ_natural_right (toModuleEndMop k C M) X f)
      associativity := fun X Y Z =>
        Center.ext _ _ (Functor.LaxMonoidal.associativity (toModuleEndMop k C M) X Y Z)
      left_unitality := fun X =>
        Center.ext _ _ (Functor.LaxMonoidal.left_unitality (toModuleEndMop k C M) X)
      right_unitality := fun X =>
        Center.ext _ _ (Functor.LaxMonoidal.right_unitality (toModuleEndMop k C M) X) }

/-- **The functor between the centres is braided.** -/
instance centerFunctorBraided : (centerFunctor k C M).Braided where
  braided X Y := by
    refine Center.ext _ _ (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n => ?_))
    change ((αₗ Y.1 X.1 n).inv ≫ (Y.2.β X.1).hom ⊵ₗ n) ≫ (X.2.β Y.1).hom ⊵ₗ n =
      (centerAction Y X.1 n).inv ≫ (αₗ X.1 Y.1 n).inv ≫ (X.2.β Y.1).hom ⊵ₗ n
    rw [centerAction_inv]
    simp

end TensorCat.DoubleCentralizer
