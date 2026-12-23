import Canon.Lemmas.DerivedGeometry.DG.MultilinearPostcomp
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorLift
import Canon.Lemmas.SatakeTheory.DeRhamLine.ActionOperators
import Canon.Lemmas.SatakeTheory.DeRhamLine.OperatorConnection

/-!
# Base change of an action, with a connection

Let `A` act on complexes of vector spaces.  An element `y` of `A` and a derivation `δ` of a
commutative dg algebra `R` give the connection `δ ⊗ 1 + 1 ⊗ y` on the base changes to `R` of the
complexes, where `y` is zero on the complexes without action.

## Main definitions and results

* `SatakeTheory.ActionTuple.extension δ`: base change to `R`, as a functor of tuples;
* `SatakeTheory.ActionTuple.isHorizontal_extension`: the extended maps are horizontal.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory.ActionTuple

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {R : CommDGAlgCat.{u} k}

/-- The base changes of the members of a tuple of semifree complexes. -/
abbrev baseChangeTuple (R : CommDGAlgCat.{u} k) (V : SemifreeOperators (groundAlgebra k)) :
    SemifreeOperators R :=
  ⟨V.index, fun a => (V.obj a).baseChange (unitMap R).hom⟩

variable (δ : DGDerivation R)

/-- A map of constant connections, without the connections. -/
def ofConstantTuple {V W : SemifreeOperators (groundAlgebra k)}
    (f : constantTuple δ V ⟶ constantTuple δ W) : baseChangeTuple R V ⟶ baseChangeTuple R W :=
  f.1

theorem ofConstantTuple_comp {U V W : SemifreeOperators (groundAlgebra k)}
    (f : constantTuple δ U ⟶ constantTuple δ V) (g : constantTuple δ V ⟶ constantTuple δ W) :
    ofConstantTuple δ (f ≫ g) = ofConstantTuple δ f ≫ ofConstantTuple δ g := rfl

theorem ofConstantTuple_indexHom {V W : SemifreeOperators (groundAlgebra k)} (f : V ⟶ W) :
    (ofConstantTuple δ (constantMap f)).1.indexHom = f.1.indexHom :=
  constantMap_indexHom f

theorem ofConstantTuple_maps {V W : SemifreeOperators (groundAlgebra k)} (f : V ⟶ W)
    (j : Fin W.index.card) (x : ∀ a, ((V.obj a).toDGModule).Homog) :
    ((ofConstantTuple δ (constantMap f)).1.maps j).toFun
        (baseChangeElements V.obj (unitMap R).hom x) =
      (W.obj j).toBaseChange (unitMap R).hom ((f.1.maps j).toFun x) :=
  constantMap_maps f j x

/-- Base change to `R`, as a functor of tuples. -/
def extension : ActionTuple k A ⥤ SemifreeOperators R where
  obj X := baseChangeTuple R ((toComplexes k A).obj X)
  map F := ofConstantTuple δ (constantMap ((toComplexes k A).map F))
  map_id X := congrArg (ofConstantTuple δ) ((toComplexes k A ⋙ constantConnections δ).map_id X)
  map_comp F G := (congrArg (ofConstantTuple δ)
    ((toComplexes k A ⋙ constantConnections δ).map_comp F G)).trans (ofConstantTuple_comp δ _ _)

variable {X Y : ActionTuple k A} (F : X ⟶ Y)

theorem extension_map_indexHom :
    ((extension δ).map F).1.indexHom = ((toComplexes k A).map F).1.indexHom :=
  ofConstantTuple_indexHom δ ((toComplexes k A).map F)

/-- The values of an extended map on the elements `1 ⊗ m`. -/
theorem extension_map_maps (j : Fin Y.index.card)
    (x : ∀ a, ((X.obj a).underlying.toDGModule).Homog) :
    (((extension δ).map F).1.maps j).toFun
        (baseChangeElements (fun a => (X.obj a).underlying) (unitMap R).hom x) =
      (Y.obj j).underlying.toBaseChange (unitMap R).hom
        ((((toComplexes k A).map F).1.maps j).toFun x) :=
  ofConstantTuple_maps δ ((toComplexes k A).map F) j x

/-- **The extended maps keep the action of `A`.** -/
theorem extension_map_operator (b : A) (j : Fin Y.index.card)
    (z : ∀ a, (((X.obj a).underlying.baseChange (unitMap R).hom).toDGModule).Homog) :
    (((extension δ).map F).1.maps j).toFun
        (fun a => applyHomog (ConnectionModule.extendedHom R ((X.obj a).operator b)) (z a)) =
      (ConnectionModule.extendedHom R ((Y.obj j).operator b)).toLinearMap
        ((((extension δ).map F).1.maps j).toFun z) := by
  let G := ((extension δ).map F).1.maps j
  obtain ⟨G', hG'⟩ := G.exists_precompHom fun a =>
    ConnectionModule.extendedHom R ((X.obj a).operator b)
  let G'' := G.postcompHom (ConnectionModule.extendedHom R ((Y.obj j).operator b))
  have h : G' = G'' := multilinearMap_baseChange_ext (fun a => (X.obj a).underlying) fun x => by
    have e : (fun a => applyHomog (ConnectionModule.extendedHom R ((X.obj a).operator b))
        (baseChangeElements (fun a => (X.obj a).underlying) (unitMap R).hom x a)) =
        baseChangeElements (fun a => (X.obj a).underlying) (unitMap R).hom fun a =>
          applyHomog ((X.obj a).operator b) (x a) :=
      funext fun a => DGModule.Homog.ext rfl
        (SemifreeModule.baseChangeHom_toBaseChange (unitMap R).hom _ _)
    refine (hG' _).trans ((congrArg G.toFun e).trans ((extension_map_maps δ F j _).trans ?_))
    refine (congrArg ((Y.obj j).underlying.toBaseChange (unitMap R).hom)
      (toComplexes_map_operator F b j x)).trans ?_
    exact ((congrArg (ConnectionModule.extendedHom R ((Y.obj j).operator b)).toLinearMap
      (extension_map_maps δ F j x)).trans
        (SemifreeModule.baseChangeHom_toBaseChange (unitMap R).hom _ _)).symm
  exact (hG' z).symm.trans (congrArg (fun H => H.toFun z) h)

/-- The base changes of the members of a tuple, with the connection `δ ⊗ 1 + 1 ⊗ y`. -/
abbrev baseTuple (y : A) (X : ActionTuple k A) : ConnectionTuples δ :=
  ⟨X.index, fun a => ConnectionModule.ofOperator δ ((X.obj a).derivation y)⟩

/-- **The extended maps are horizontal.** -/
theorem isHorizontal_extension (y : A) :
    ConnectionTuples.IsHorizontal (X := baseTuple δ y X) (Y := baseTuple δ y Y)
      ((extension δ).map F) := by
  let η := (unitMap R).hom
  let f := (toComplexes k A).map F
  let G : (baseTuple δ y X).toSemifree ⟶ (baseTuple δ y Y).toSemifree := (extension δ).map F
  have hfib : ∀ j : Fin Y.index.card, fibre G.1.indexHom j = fibre f.1.indexHom j := fun j =>
    congrArg (fun α : X.index ⟶ Y.index => fibre α j) (extension_map_indexHom δ F)
  have hval : ∀ j x, (G.1.maps j).toFun (baseChangeElements (fun a => (X.obj a).underlying) η x) =
      (Y.obj j).underlying.toBaseChange η ((f.1.maps j).toFun x) := extension_map_maps δ F
  have key : ∀ (j : Fin Y.index.card) (x : ∀ a, ((X.obj a).underlying.toDGModule).Homog)
      (z : ∀ a, (((baseTuple δ y X).obj a).toSemifree.toDGModule).Homog),
      baseChangeElements (fun a => (X.obj a).underlying) η x = z →
        ((baseTuple δ y Y).obj j).del ((G.1.maps j).toFun z) = ∑ a ∈ fibre G.1.indexHom j,
          (G.1.maps j).toFun (DGModule.slot z a (((baseTuple δ y X).obj a).derive (z a))) := by
    rintro j x z rfl
    refine (congrArg ((baseTuple δ y Y).obj j).del (hval j x)).trans
      ((ConnectionModule.ofOperator_del_toBaseChange δ _ _).trans ?_)
    refine (congrArg ((Y.obj j).underlying.toBaseChange η)
      (toComplexes_map_derivation F y j x)).trans
        ((map_sum ((Y.obj j).underlying.toBaseChange η) _ _).trans ?_)
    refine Finset.sum_congr (hfib j).symm fun a _ => (hval j _).symm.trans ?_
    refine congrArg (G.1.maps j).toFun ((mapTuple_slot _ _ _ a _).trans ?_)
    refine congrArg (DGModule.slot _ a) (DGModule.Homog.ext rfl ?_)
    exact (ConnectionModule.ofOperator_del_toBaseChange δ _ _).symm
  refine ConnectionTuples.isHorizontal_of_generators (X := baseTuple δ y X) (Y := baseTuple δ y Y)
    G fun j i => ?_
  exact key j (genTuple (M := fun a => (X.obj a).underlying) (S := fibre G.1.indexHom j) i) _
    (baseChangeElements_genTuple (fun a => (X.obj a).underlying) η i)

end SatakeTheory.ActionTuple
