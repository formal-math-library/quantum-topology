/-
Free modules of the reverse braiding among right modules.
-/
import Canon.Lemmas.Links5.Proofs.LocalModules.Retracts
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence

/-!
# Free modules with maps of modules among the right modules

Let `A` be a commutative algebra of a braided monoidal category `C`.  In the tensor product of
`TensorCat.RightMod A` the algebra passes an object `W` by `c_{A,W}`, in that of
`Canon.FreeModule (centralOf A)` by `c_{W,A}⁻¹`.  So the free right modules are, monoidally,
`Canon.FreeModule (centralOf A)` for the reverse braiding of `C`.

## Main definitions

* `Links5.freeRight A`: the functor from the free modules of the reverse braiding to the right
  modules, full, faithful and monoidal.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits

namespace Links5

open Canon Canon.CentralAlgebra TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (A : C) [MonObj A]

/-- The free modules of the reverse braiding as right modules. -/
def freeRight : FreeModule (centralOf (RevBraided.of A)) ⥤ RightMod A where
  obj X := RightMod.free A (X.of : C)
  map {X Y} f := ⟨f.map, ((Category.assoc _ _ _).trans f.comm.symm)⟩

instance : (freeRight A).Faithful where
  map_injective h := FreeModule.hom_ext (congrArg Subtype.val h)

instance : (freeRight A).Full where
  map_surjective f := ⟨⟨f.1, f.2.symm.trans (Category.assoc _ _ _)⟩, rfl⟩

/-- Extending to maps of modules and forgetting the rest is the functor of the free right
modules. -/
theorem extendFree_comp_freeRight_map {V W : FreeMod (RevBraided.of A)} (f : V ⟶ W) :
    (freeRight A).map ((extendFree (RevBraided.of A)).map f) = (RightMod.freeFunctor A).map f :=
  rfl

variable [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The functor to the right modules commutes with whiskering on the right. -/
theorem freeRight_map_whiskerRight {X Y : FreeModule (centralOf (RevBraided.of A))} (f : X ⟶ Y)
    (Z : FreeModule (centralOf (RevBraided.of A))) :
    (freeRight A).map f ▷ (freeRight A).obj Z ≫
        (RightMod.freeTensorIso A (Y.of : C) (Z.of : C)).hom =
      (RightMod.freeTensorIso A (X.of : C) (Z.of : C)).hom ≫ (freeRight A).map (f ▷ Z) := by
  obtain ⟨g, rfl⟩ : ∃ g : X.of ⟶ Y.of ⊗ RevBraided.of A,
      FreeModule.extend (A := centralOf (RevBraided.of A)) g = f :=
    ⟨FreeModule.restrict f, FreeModule.extend_restrict f⟩
  have h := Functor.LaxMonoidal.μ_natural_left (RightMod.freeFunctor A)
    (⟨g⟩ : (⟨X.of⟩ : FreeMod (RevBraided.of A)) ⟶ ⟨Y.of⟩) ⟨Z.of⟩
  refine Eq.trans h (congrArg (_ ≫ ·) ?_)
  exact congrArg (freeRight A).map (extendFree_map_whiskerRight (RevBraided.of A)
    (⟨g⟩ : (⟨X.of⟩ : FreeMod (RevBraided.of A)) ⟶ ⟨Y.of⟩) ⟨Z.of⟩)

/-- The functor to the right modules commutes with whiskering on the left. -/
theorem freeRight_map_whiskerLeft (Z : FreeModule (centralOf (RevBraided.of A)))
    {X Y : FreeModule (centralOf (RevBraided.of A))} (f : X ⟶ Y) :
    (freeRight A).obj Z ◁ (freeRight A).map f ≫
        (RightMod.freeTensorIso A (Z.of : C) (Y.of : C)).hom =
      (RightMod.freeTensorIso A (Z.of : C) (X.of : C)).hom ≫ (freeRight A).map (Z ◁ f) := by
  obtain ⟨g, rfl⟩ : ∃ g : X.of ⟶ Y.of ⊗ RevBraided.of A,
      FreeModule.extend (A := centralOf (RevBraided.of A)) g = f :=
    ⟨FreeModule.restrict f, FreeModule.extend_restrict f⟩
  have h := Functor.LaxMonoidal.μ_natural_right (RightMod.freeFunctor A) ⟨Z.of⟩
    (⟨g⟩ : (⟨X.of⟩ : FreeMod (RevBraided.of A)) ⟶ ⟨Y.of⟩)
  refine Eq.trans h (congrArg (_ ≫ ·) ?_)
  exact congrArg (freeRight A).map (extendFree_map_whiskerLeft (RevBraided.of A) ⟨Z.of⟩
    (⟨g⟩ : (⟨X.of⟩ : FreeMod (RevBraided.of A)) ⟶ ⟨Y.of⟩))

noncomputable instance : (freeRight A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := RightMod.unitFreeIso A
      μIso := fun X Y => RightMod.freeTensorIso A (X.of : C) (Y.of : C)
      μIso_hom_natural_left := fun f Z => freeRight_map_whiskerRight A f Z
      μIso_hom_natural_right := fun Z f => freeRight_map_whiskerLeft A Z f
      associativity := fun X Y Z =>
        (congrArg (fun t => _ ≫ _ ≫ (freeRight A).map t)
          (extendFree_map_inc (RevBraided.of A) (α_ X.of Y.of Z.of).hom)).symm.trans
            (Functor.LaxMonoidal.associativity (RightMod.freeFunctor A) ⟨X.of⟩ ⟨Y.of⟩ ⟨Z.of⟩)
      left_unitality := fun X =>
        (Functor.LaxMonoidal.left_unitality (RightMod.freeFunctor A) ⟨X.of⟩).trans
          (congrArg (fun t => _ ≫ _ ≫ (freeRight A).map t)
            (extendFree_map_inc (RevBraided.of A) (λ_ X.of).hom))
      right_unitality := fun X =>
        (Functor.LaxMonoidal.right_unitality (RightMod.freeFunctor A) ⟨X.of⟩).trans
          (congrArg (fun t => _ ≫ _ ≫ (freeRight A).map t)
            (extendFree_map_inc (RevBraided.of A) (ρ_ X.of).hom)) }

end Links5
