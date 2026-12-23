import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.OperatorCategory
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations
import Canon.Lemmas.SatakeTheory.Existence.Representations.EvaluatedFamily

/-!
# Tuples of representations over steps

Tuples of complexes of representations, with the operations of steps with one label at their
positions, are a category over the operators of the factorisation operad.

## Main definitions

* `SatakeTheory.StepTuple k H`: the category, with `SatakeTheory.StepTuple.toSteps` and
  `SatakeTheory.StepTuple.toTuple`.
* `SatakeTheory.StepTuple.toChainObjects`: its chains as chains of steps with objects over them.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsStatement
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [Bialgebra k H]

/-- A tuple of complexes of representations, one for each of several steps. -/
structure StepTuple where
  /-- The tuple. -/
  tuple : ComoduleTuple k H

variable {k H}

namespace StepTuple

/-- A map of tuples along an operation of steps. -/
@[ext]
structure Hom (X Y : StepTuple k H) where
  /-- The operation. -/
  operation : steps.{u + 1} X.tuple.index.card ⟶ steps Y.tuple.index.card
  /-- The map. -/
  map : X.tuple ⟶ Y.tuple
  index_eq : FactorisationOperad.toFinPtd.map operation = (ComoduleTuple.toFinPtd k H).map map

instance : Category (StepTuple k H) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, (CategoryTheory.Functor.map_id _ _).trans
    (CategoryTheory.Functor.map_id _ _).symm⟩
  comp f g := ⟨f.operation ≫ g.operation, f.map ≫ g.map, by
    rw [Functor.map_comp, Functor.map_comp, f.index_eq, g.index_eq]
    rfl⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The steps. -/
def toSteps : StepTuple k H ⥤ FactorisationOperad.{u + 1} where
  obj X := steps X.tuple.index.card
  map f := f.operation

/-- The tuple of complexes. -/
def toTuple : StepTuple k H ⥤ ComoduleTuple k H where
  obj X := X.tuple
  map f := f.map

/-- The positions are those of the steps. -/
theorem toSteps_comp : toSteps ⋙ FactorisationOperad.toFinPtd =
    (toTuple : StepTuple k H ⥤ _) ⋙ ComoduleTuple.toFinPtd k H :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    f.index_eq.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

section Chains

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {V : W.Subcomplex}
  (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
  {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}} (g : nerve (ComoduleTuple k H) ⟶ Q)
  (hg : g ≫ q = ComoduleTuple.proj k H)

/-- The chains of steps. -/
def stepChains : nerve (StepTuple k H) ⟶ (chainsInto ω V : SSet.{u + 1}) where
  app _ := ↾fun F => ⟨F ⋙ toSteps, hV fun _ _ => rfl⟩
  naturality _ _ _ := rfl

/-- The chains of tuples. -/
def tupleChains : nerve (StepTuple k H) ⟶ nerve (ComoduleTuple k H) where
  app _ := ↾fun F => F ⋙ toTuple
  naturality _ _ _ := rfl

include hg in
/-- **A chain of tuples over steps** is a chain of steps with a chain of objects over it. -/
theorem stepChains_comp : stepChains hV ≫ (chainsInto ω V).ι ≫
    (nerveMap FactorisationOperad.toFinPtd : _ ⟶ NFin.{u + 1}) = tupleChains ≫ g ≫ q := by
  rw [hg]
  ext d F
  exact congrArg (F ⋙ ·) toSteps_comp

/-- The chains of tuples over steps as chains of steps with objects over them. -/
def toChainObjects : nerve (StepTuple k H) ⟶ chainObjects ω V q :=
  pullback.lift (stepChains hV) (tupleChains ≫ g)
    ((stepChains_comp hV g hg).trans (Category.assoc _ _ _).symm)

theorem toChainObjects_toChain :
    toChainObjects hV g hg ≫ chainObjects.toChain q = stepChains hV :=
  pullback.lift_fst _ _ _

theorem toChainObjects_toObject :
    toChainObjects hV g hg ≫ chainObjects.toObject q = tupleChains ≫ g :=
  pullback.lift_snd _ _ _

end Chains

end StepTuple

end SatakeTheory
