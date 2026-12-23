import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleReadings
import Mathlib.CategoryTheory.Category.ULift

/-!
# Local systems with the tuples of a diagram of modules

A functor to the operators of Hecke actions gives the sets of labels of its modules, and so the
diagram of local systems with a tuple of points for these labels.  If the operations keep all
labels, the set of the entries of the tuple, with the marked ones, does not change.

## Main definitions

* `SatakeTheory.tupleSystems`: the local systems with tuples.
* `SatakeTheory.ModuleMarks.toMarked`: their sets of entries with marks.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry Opposite LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {D : Type (u + 1)} [Category.{0} D] (g : D ⥤ HeckeActionOperad.{u + 1})

/-- The labels of the module of an operator. -/
abbrev TupleLabels (d : D) : Type u :=
  ULift.{u} (Fin (g.obj d).size)

/-- The map of labels of an operation. -/
def labelMap {d d' : D} (f : d ⟶ d') (i : TupleLabels g d) : TupleLabels g d' :=
  ⟨HeckeActionOperad.Hom.label (g.map f) i.down⟩

theorem labelMap_id (d : D) : labelMap g (𝟙 d) = id :=
  funext fun i => congrArg ULift.up
    (congrArg (fun f => HeckeActionOperad.Hom.label f i.down) (g.map_id d))

theorem labelMap_comp {d d' d'' : D} (f : d ⟶ d') (f' : d' ⟶ d'') :
    labelMap g (f ≫ f') = labelMap g f' ∘ labelMap g f :=
  funext fun i => congrArg ULift.up
    (congrArg (fun f => HeckeActionOperad.Hom.label f i.down) (g.map_comp f f'))

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The local systems with tuples** whose indices are the labels of modules. -/
def tupleSystems : (ULiftHom.{u + 1} D)ᵒᵖ ⥤ SSet.{u + 1} where
  obj d := Prestack.dgPoints (localSystemsWithTuples X W (TupleLabels g (ULiftHom.objDown d.unop)))
  map f := Prestack.dgPointsMap (tupleChange X W (labelMap g (ULiftHom.down.map f.unop)))
  map_id d := by
    refine (congrArg Prestack.dgPointsMap ?_).trans (Prestack.dgPointsMap_id _)
    exact (congrArg (tupleChange X W) (labelMap_id g _)).trans (tupleChange_id X W)
  map_comp f f' := by
    refine (congrArg Prestack.dgPointsMap ?_).trans (Prestack.dgPointsMap_comp _ _)
    exact (congrArg (tupleChange X W) (labelMap_comp g _ _)).trans (tupleChange_comp X W _ _)

variable {g} {ι : Type u} (m : ModuleMarks g ι) [∀ d, NeZero (g.obj d).size]

/-- The labels that are marked. -/
def ModuleMarks.label (d : D) (i : ι) : TupleLabels g d :=
  ⟨m.mark d i⟩

variable (hg : ∀ {d d' : D} (f : d ⟶ d'), Function.Surjective (labelMap g f))

/-- The local systems with their set of points and its marks. -/
def ModuleMarks.toMarked : tupleSystems g X W ⟶ (Functor.const (ULiftHom.{u + 1} D)ᵒᵖ).obj
    (Prestack.dgPoints (Prestack.prod (localSystems X W) (markedRan X ι)) : SSet.{u + 1}) where
  app d := Prestack.dgPointsMap (withTuplesMarked X W (m.label (ULiftHom.objDown d.unop)))
  naturality d d' f := by
    refine (Prestack.dgPointsMap_comp _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine congrArg Prestack.dgPointsMap ((tupleChange_withTuplesMarked X W _ (hg _)).trans ?_)
    exact congrArg (withTuplesMarked X W) (funext fun i => congrArg ULift.up (m.label_mark _ i))

end SatakeTheory

end
