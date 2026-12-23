import Canon.Lemmas.InfinityCat.ModuleCategory.OrderedStrictAction
import Canon.Lemmas.InfinityCat.ModuleCategory.StrictModule
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.Families
import Canon.Lemmas.InfinityCat.OrderedAction

/-!
# The infinity-category of a monoid acting on a set

A monoid `P` acting on a set `X` is a left module among the sets with the cartesian product.  Taking
subsets, it gives the ordered monoid of the subsets of `P`, which acts on the subsets of `X`.

## Main definitions and results

* `InfinityCat.PowerSets.actionStrict`, `InfinityCat.PowerSets.monoidStrict`: the subsets of the
  families of the action, as those of the ordered monoid.
* `InfinityCat.PowerSets.isModuleCategory`: the module is the action of the subsets.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open FoundationalLemmas.MonoidAction FurtherNotions.AssociatedMap InfinityCat.MonoidBar
open scoped Pointwise

noncomputable section

namespace InfinityCat.PowerSets

/-- The products of larger subsets are larger. -/
instance isOrderedSMul (P X : Type) [Monoid P] [MulAction P X] : IsOrderedSMul (Set P) (Set X) where
  smul_le_smul_left _ _ h _ := Set.smul_subset_smul_left h
  smul_le_smul_right _ _ h _ := Set.smul_subset_smul_right h

variable (P X : Type) [Monoid P] [MulAction P X]

/-- Taking the subsets of the families of an action. -/
abbrev forgetSubsets : actionFam P X ⋙ functor ⟶ monoidFam P ⋙ functor :=
  Functor.whiskerRight (forgetX P X) functor

/-- The diagram of the module of an action is the strict diagram of its subsets. -/
theorem moduleDiagram_actionModule :
    moduleDiagram TypeProd.proj map (actionModule P X) =
      SSet.uliftFunctor.{1, 0}.map (KanExtension.timesJoin (DeltaN.{0} 1)ᵒᵖ 1) ≫
        strictDiagram (products (forgetSubsets P X)) := by
  refine moduleDiagram_eq_strictDiagram (forgetSubsets P X) ?_
  have h : (β_ _ _).hom ≫ MonoidalClosed.uncurry (actionModule P X ≫ Subcomplex.ι _) =
      forgetHomotopy P X := by
    rw [actionModule, Subcomplex.lift_ι, edgesMap, MonoidalClosed.uncurry_curry]
    rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ map) (forgetHomotopy_fst P X)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ CoherentNerve.ofNerve _) ?_)
  exact nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _

/-- The elements of a functor to partial orders over an object. -/
def fibreEquiv {B : Type} [Category.{0} B] (F : B ⥤ PartOrd.{0}) (b : B) :
    F.obj b ≃ OrderedElements.Fibre F b :=
  ⟨OrderedElements.Fibre.mk, OrderedElements.Fibre.val, fun _ => rfl, fun _ => rfl⟩

/-- The subsets of the families `(P, …, P, X)` are families of subsets of `P` with one of `X`. -/
def actionIso (i : (DeltaN.{0} 1)ᵒᵖ) :
    ((level (products (forgetSubsets P X)) 0).obj i).carrier ≅
      nerve (OrderedElements.Fibre (OrderedAction.actFunctor (Set P) (Set X)) i) :=
  piNerveIso
    (Q := fun c => Set (((actionFam P X).obj ((DeltaN.changeUniverse.{1, 0} 1).obj i)).mem c))
    ((split ((DeltaN.changeUniverse.{1, 0} 1).obj i)).trans
      (fibreEquiv (OrderedAction.actFunctor (Set P) (Set X)) i))
    (fun h => ⟨monotone_split _ h⟩) fun h => monotone_split_symm _ h.down

/-- The subsets of the families `(P, …, P)` are families of subsets of `P`. -/
def monoidIso (i : (DeltaN.{0} 1)ᵒᵖ) :
    ((level (products (forgetSubsets P X)) 1).obj i).carrier ≅
      nerve (OrderedElements.Fibre (orderedBarFunctor (Set P)) i) :=
  piNerveIso (Q := fun _ : Fin ((monoidFam P).obj ((DeltaN.changeUniverse.{1, 0} 1).obj i)).card =>
      Set P)
    { toFun := fun s => ⟨fun l => s (cell _ l l.2)⟩
      invFun := fun y c => y.val ⟨c, cell_lt c⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun h => ⟨fun _ => h _⟩) fun h _ => h.down _

/-- The action of the subsets of `P` on those of `X`. -/
def actionStrict : StrictAction (level (products (forgetSubsets P X)) 0)
    (OrderedAction.proj (Set P) (Set X) ≫ orderedBarProj (Set P)) :=
  OrderedElements.strictAction (actionIso P X) fun f x =>
    split_imageFamily ((DeltaN.changeUniverse.{1, 0} 1).map f) fun c => elements (x c)

/-- The multiplication of the subsets of `P`. -/
def monoidStrict : StrictAction (level (products (forgetSubsets P X)) 1) (orderedBarProj (Set P)) :=
  OrderedElements.strictAction (monoidIso P X) fun f x => funext fun l =>
    image_monoidFam ((DeltaN.changeUniverse.{1, 0} 1).map f) (fun c => elements (x c)) l

/-- The subsets of the families `(P, …, P)` under those of `(P, …, P, X)`. -/
theorem elements_raise (i : (DeltaN.{0} 1)ᵒᵖ)
    (x : ((products (forgetSubsets P X)).obj (i, 0)).carrier _⦋0⦌)
    (c : Fin ((monoidFam P).obj ((DeltaN.changeUniverse.{1, 0} 1).obj i)).card) :
    elements ((show ((products (forgetSubsets P X)).obj (i, 0)).carrier ⟶
        ((products (forgetSubsets P X)).obj (i, 1)).carrier from
      (products (forgetSubsets P X)).map (raise i)).app (op ⦋0⦌) x c) =
        image ((forgetX P X).app ((DeltaN.changeUniverse.{1, 0} 1).obj i)) c
          fun i => elements (x i.1) :=
  congrArg (fun φ : (products (forgetSubsets P X)).obj (i, 0) ⟶
      (products (forgetSubsets P X)).obj (i, 1) =>
    elements ((show ((products (forgetSubsets P X)).obj (i, 0)).carrier ⟶
      ((products (forgetSubsets P X)).obj (i, 1)).carrier from φ).app (op ⦋0⦌) x c))
    (products_map_raise (forgetSubsets P X) i)

/-- Leaving out the subset of `X` commutes with the actions. -/
theorem raise_act (i : (DeltaN.{0} 1)ᵒᵖ) :
    (show ((products (forgetSubsets P X)).obj (i, 0)).carrier ⟶
        ((products (forgetSubsets P X)).obj (i, 1)).carrier from
      (products (forgetSubsets P X)).map (raise i)) ▷ nerve (Under i) ≫ (monoidStrict P X).act i =
      (actionStrict P X).act i ≫ OrderedAction.proj (Set P) (Set X) := by
  refine OrderedElements.nerve_hom_ext _ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((monoidStrict P X).act_proj i)).trans ((whiskerRight_snd_assoc _ _ _).trans
      (((actionStrict P X).act_proj i).symm.trans (Category.assoc _ _ _).symm)))) fun ⟨x, v⟩ => ?_
  refine (OrderedElements.act_app_vertex (monoidIso P X) i _ v).trans
    (Eq.trans ?_ (congrArg ((OrderedAction.proj (Set P) (Set X)).app (op ⦋0⦌))
      (OrderedElements.act_app_vertex (actionIso P X) i x v)).symm)
  refine Eq.trans ?_ (nerveMap_app_mk₀ _ _).symm
  refine congrArg nerveEquiv.symm (congrArg (OrderedElements.mk _)
    (congrArg ((orderedBarFunctor (Set P)).map (nerveEquiv v).hom) (funext fun l => ?_)))
  exact (elements_raise P X i x _).trans (image_forgetX (fun c => elements (x c)) l)

/-- **The module of an action**: the subsets of `P` act on the subsets of `X`. -/
theorem isModuleCategory : IsModuleCategory (moduleDiagram TypeProd.proj map (actionModule P X))
    (orderedBarProj (Set P)) (OrderedAction.proj (Set P) (Set X)) :=
  ⟨OrderedAction.isLeftTensored _ _, isAssociatedMap_of_strictAction (raise_act P X)
    (isDeltaMonoidal_orderedBarProj _).isCoCartesianFibration
    (OrderedElements.isCoCartesianFibration_nerveMap_π _)
    (OrderedAction.isCoCartesianEdge_proj _ _) (by
      rw [moduleDiagram_actionModule]
      exact areNaturallyEquivalent_refl _)⟩

end InfinityCat.PowerSets
