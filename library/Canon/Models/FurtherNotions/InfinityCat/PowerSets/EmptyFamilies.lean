import Canon.Models.FurtherNotions.InfinityCat.PowerSets.Module
import Mathlib.Algebra.Order.PUnit

/-!
# A functor that is not lax symmetric monoidal

A functor may send every family of sets to the empty family of presentable infinity-categories.  It
does not lie over the pointed finite sets, so it is not lax symmetric monoidal.  Still it turns
every action of a monoid into a left-tensored infinity-category: the point, on which the point acts.

## Main definitions and results

* `InfinityCat.PowerSets.emptyMap`, `InfinityCat.PowerSets.not_isOperadMap_emptyMap`
* `InfinityCat.PowerSets.isModuleCategory_emptyMap`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FoundationalLemmas.MonoidAction FurtherNotions.AssociatedMap InfinityCat.MonoidBar

noncomputable section

namespace InfinityCat.PowerSets

/-- All families of sets go to the empty family. -/
def toEmpty : TypeProd ⥤ TypeProd := (Functor.const TypeProd).obj ⟨0, Fin.elim0⟩

/-- All families of sets go to the empty family of presentable infinity-categories. -/
def emptyMap : nerve TypeProd ⟶ PrLTensor.{0, 0} := nerveMap toEmpty ≫ map

/-- **It is not lax symmetric monoidal**, as it does not lie over the pointed finite sets. -/
theorem not_isOperadMap_emptyMap : ¬ IsOperadMap TypeProd.proj PrLTensor.proj emptyMap := by
  intro h
  have h' : nerveMap toEmpty ≫ TypeProd.proj = TypeProd.proj := by
    rw [← map_proj, ← Category.assoc]
    exact h.1.trans map_proj.symm
  exact zero_ne_one (congrArg (fun φ : nerve TypeProd ⟶ NFin.{1} => (nerveEquiv
    (φ.app (op ⦋0⦌) (nerveEquiv.symm (⟨1, fun _ => PUnit⟩ : TypeProd)))).card) h')

variable (P X : Type) [Monoid P] [MulAction P X]

/-- The empty families of an action. -/
abbrev forgetEmpty : actionFam P X ⋙ toEmpty ⋙ functor ⟶ monoidFam P ⋙ toEmpty ⋙ functor :=
  Functor.whiskerRight (forgetX P X) (toEmpty ⋙ functor)

/-- The diagram of the module of an action is the strict diagram of the empty families. -/
theorem moduleDiagram_emptyMap :
    moduleDiagram TypeProd.proj emptyMap (actionModule P X) =
      SSet.uliftFunctor.{1, 0}.map (KanExtension.timesJoin (DeltaN.{0} 1)ᵒᵖ 1) ≫
        strictDiagram (products (forgetEmpty P X)) := by
  refine moduleDiagram_eq_strictDiagram (forgetEmpty P X) ?_
  have h : (β_ _ _).hom ≫ MonoidalClosed.uncurry (actionModule P X ≫ Subcomplex.ι _) =
      forgetHomotopy P X := by
    rw [actionModule, Subcomplex.lift_ι, edgesMap, MonoidalClosed.uncurry_curry]
    rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ emptyMap)
    (forgetHomotopy_fst P X)).trans ?_)
  refine (Category.assoc _ (nerveMap (toEmpty ⋙ functor)) _).symm.trans
    (congrArg (· ≫ CoherentNerve.ofNerve _) ?_)
  exact nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _

/-- The ordered monoid with one element. -/
abbrev Point : Type := Multiplicative PUnit.{1}

/-- One family of elements of the point acts on the point. -/
local instance (i : (DeltaN.{0} 1)ᵒᵖ) : Unique ((OrderedAction.actFunctor Point Point).obj i) :=
  ⟨⟨(1, 1)⟩, fun _ => rfl⟩

/-- There is one family of elements of the point. -/
local instance (i : (DeltaN.{0} 1)ᵒᵖ) : Unique ((orderedBarFunctor Point).obj i) :=
  inferInstanceAs (Unique (Fin _ → Point))

/-- There is one family of subsets of the members of the empty family. -/
local instance (A : TypeProd) :
    Unique (∀ c : Fin (toEmpty.obj A).card, Set ((toEmpty.obj A).mem c)) :=
  inferInstanceAs (Unique (∀ c : Fin 0, Set (c.elim0 : Type)))

variable {F : (DeltaN.{0} 1)ᵒᵖ ⥤ PartOrd.{0}}

/-- The product of the empty family is the point. -/
def emptyIso (A : TypeProd) (i : (DeltaN.{0} 1)ᵒᵖ) [Unique (F.obj i)] :
    piSSet (fun c => nerve (Set ((toEmpty.obj A).mem c))) ≅ nerve (OrderedElements.Fibre F i) :=
  piNerveIso ((Equiv.ofUnique _ _).trans (fibreEquiv F i))
    (fun _ => ⟨le_of_eq (Subsingleton.elim (α := F.obj i) _ _)⟩)
    fun _ => le_of_eq (Subsingleton.elim _ _)

/-- If there is one element over every object, then maps to the elements are equal as soon as they
are so on the base. -/
theorem hom_ext_of_unique [∀ i, Unique (F.obj i)] {Z : SSet.{0}}
    {f g : Z ⟶ nerve (OrderedElements F)}
    (h : f ≫ nerveMap (OrderedElements.π F) = g ≫ nerveMap (OrderedElements.π F)) : f = g := by
  refine OrderedElements.nerve_hom_ext F h fun z => nerveEquiv.injective ?_
  have hb : (nerveEquiv (f.app (op ⦋0⦌) z)).base = (nerveEquiv (g.app (op ⦋0⦌) z)).base :=
    congrArg (fun φ : Z ⟶ nerve _ => nerveEquiv (φ.app (op ⦋0⦌) z)) h
  generalize nerveEquiv (f.app (op ⦋0⦌) z) = a at hb ⊢
  generalize nerveEquiv (g.app (op ⦋0⦌) z) = b at hb ⊢
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  obtain rfl : a = b := hb
  exact congrArg _ (Subsingleton.elim x y)

/-- The point acts on the point. -/
def actionEmpty : StrictAction (level (products (forgetEmpty P X)) 0)
    (OrderedAction.proj Point Point ≫ orderedBarProj Point) :=
  OrderedElements.strictAction (fun i => emptyIso _ i) fun _ _ =>
    Subsingleton.elim (α := (OrderedAction.actFunctor Point Point).obj _) _ _

/-- The multiplication of the point. -/
def monoidEmpty : StrictAction (level (products (forgetEmpty P X)) 1) (orderedBarProj Point) :=
  OrderedElements.strictAction (fun i => emptyIso _ i) fun _ _ =>
    Subsingleton.elim (α := (orderedBarFunctor Point).obj _) _ _

/-- Leaving out the set on which the monoid acts commutes with the actions. -/
theorem raise_actEmpty (i : (DeltaN.{0} 1)ᵒᵖ) :
    (show ((products (forgetEmpty P X)).obj (i, 0)).carrier ⟶
        ((products (forgetEmpty P X)).obj (i, 1)).carrier from
      (products (forgetEmpty P X)).map (raise i)) ▷ nerve (Under i) ≫ (monoidEmpty P X).act i =
      (actionEmpty P X).act i ≫ OrderedAction.proj Point Point :=
  hom_ext_of_unique ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((monoidEmpty P X).act_proj i)).trans ((whiskerRight_snd_assoc _ _ _).trans
      (((actionEmpty P X).act_proj i).symm.trans (Category.assoc _ _ _).symm))))

/-- **Every action becomes the point**, on which the point acts. -/
theorem isModuleCategory_emptyMap : IsModuleCategory
    (moduleDiagram TypeProd.proj emptyMap (actionModule P X)) (orderedBarProj Point)
      (OrderedAction.proj Point Point) :=
  ⟨OrderedAction.isLeftTensored _ _, isAssociatedMap_of_strictAction (raise_actEmpty P X)
    (isDeltaMonoidal_orderedBarProj _).isCoCartesianFibration
    (OrderedElements.isCoCartesianFibration_nerveMap_π _)
    (OrderedAction.isCoCartesianEdge_proj _ _) (by
      rw [moduleDiagram_emptyMap]
      exact areNaturallyEquivalent_refl _)⟩

end InfinityCat.PowerSets
