import Canon.Lemmas.StatementNotions.Supercohomology.CellExtension
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCellClasses
import Canon.Lemmas.StatementNotions.Supercohomology.ParallelEquivalences
import Canon.Lemmas.StatementNotions.Supercohomology.ThickCells
import Canon.Lemmas.StatementNotions.Supercohomology.Torsors

/-!
# Classes of invertible objects of contexts with a passage

Coherent classes of invertible objects of a context with a passage are a torsor for the cocycles of
degree one with values in `ℤ/2`.  Thick cells have such classes.

## Main definitions

* `StatementNotions.objectClasses`: coherent classes of invertible objects, as cells.
* `StatementNotions.classesAction`: the action of cocycles.
* `StatementNotions.classOf`: the classes of thick cells.

## Main results

* `StatementNotions.classesAction_isTorsor`: the classes are a torsor.
* `StatementNotions.extendFromBoundary_classOf`: thick cells with given classes extend from the
  boundary.
-/

universe w u

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

noncomputable section

namespace StatementNotions

open PassageContext (mapCentral signs)
open InvertibleClasses (AreSigns power)

namespace ObjectClasses

variable {k : Type w} [Field k] {ι : Type} {D D' D'' : LinearGrayCat.{w, u} k ι}

theorem map_id (c : ObjectClasses D) : c.map (𝟙 D) = c :=
  ObjectClasses.ext (funext fun i => funext fun j => by
    change (InvertibleClasses.map (𝟙 D)).map (c.cls i j) = c.cls i j
    generalize c.cls i j = x
    induction x using Quotient.ind
    rfl)

theorem map_comp (Φ : D ⟶ D') (Ψ : D' ⟶ D'') (c : ObjectClasses D) :
    c.map (Φ ≫ Ψ) = (c.map Φ).map Ψ :=
  ObjectClasses.ext (funext fun i => funext fun j => by
    change (InvertibleClasses.map (Φ ≫ Ψ)).map (c.cls i j) =
      (InvertibleClasses.map Ψ).map ((InvertibleClasses.map Φ).map (c.cls i j))
    generalize c.cls i j = x
    induction x using Quotient.ind
    rfl)

variable {κ : ∀ i : InvertibleClasses D, i ⟶ i} (h : AreSigns κ)

theorem shift_zero (c : ObjectClasses D) (h₀) : shift h 0 h₀ c = c :=
  ObjectClasses.ext (funext fun _ => funext fun _ => Category.comp_id _)

theorem shift_add (c : ObjectClasses D) {z z' : ι → ι → ZMod 2} (h₁ h₂ h₃) :
    shift h (z + z') h₁ c = shift h z h₂ (shift h z' h₃ c) :=
  ObjectClasses.ext (funext fun i => funext fun j => by
    change c.cls i j ≫ power (κ j) (z i j + z' i j) =
      (c.cls i j ≫ power (κ j) (z' i j)) ≫ power (κ j) (z i j)
    rw [Category.assoc, ← h.power_add, add_comm])

theorem map_shift {κ' : ∀ i : InvertibleClasses D', i ⟶ i} (h' : AreSigns κ') (Φ : D ⟶ D')
    (hΦ : ∀ i, (InvertibleClasses.map Φ).map (κ i) = κ' i) (c : ObjectClasses D)
    {z : ι → ι → ZMod 2} (hz) : (shift h z hz c).map Φ = shift h' z hz (c.map Φ) :=
  ObjectClasses.ext (funext fun i => funext fun (j : InvertibleClasses D) => by
    refine ((InvertibleClasses.map Φ).map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
    unfold power
    split
    exacts [(InvertibleClasses.map Φ).map_id j, hΦ j])

end ObjectClasses

variable (w : ℂ)

/-- Coherent classes of invertible objects, as cells on contexts with a passage. -/
def objectClasses : SimplicialCells (passageContexts w) where
  cells {n} X := ULift.{1} (ObjectClasses (PassageContext.central (n := n) X).toGrayCat)
  push f c := ⟨c.down.map (mapCentral f).functor⟩
  push_id c := congrArg ULift.up c.down.map_id
  push_comp _ _ c := congrArg ULift.up (c.down.map_comp _ _)
  push_involution c := congrArg ULift.up c.down.map_id
  pull φ _ c := ⟨c.down.restrict φ.unop.toOrderHom⟩
  pull_push _ _ _ _ _ := rfl
  pull_id _ := HEq.rfl
  pull_comp _ _ _ _ := HEq.rfl

variable {w}

theorem shifts_add {n : SimplexCategoryᵒᵖ} (z : Shifts n) (a b c : Fin (n.unop.len + 1)) :
    z.1 a b + z.1 b c = z.1 a c := by
  have h : (2 : ZMod 2) = 0 := rfl
  linear_combination z.2 a b c - z.1 a c * h

theorem KappaPassage.IsMap.map_cls {n : SimplexCategoryᵒᵖ} {X Y : PassageContext w n} (f : X ⟶ Y)
    (i : Fin (n.unop.len + 1)) : (InvertibleClasses.map (mapCentral f).functor).map
      (X.passage.cls i) = Y.passage.cls i :=
  congrArg (Quotient.mk _) (Subtype.ext (f.2.kappa i))

/-- The action of cocycles of degree one on coherent classes. -/
def classesAction : (objectClasses w).ShiftAction where
  act {n} X z c := ⟨ObjectClasses.shift (PassageContext.areSigns (n := n) X) z.1 (shifts_add z)
    c.down⟩
  act_zero _ := congrArg ULift.up (ObjectClasses.shift_zero _ _ _)
  act_add z z' _ := congrArg ULift.up
    (ObjectClasses.shift_add _ _ (shifts_add (z + z')) (shifts_add z) (shifts_add z'))
  push_act {n X Y} f _ _ := congrArg ULift.up (ObjectClasses.map_shift
    (PassageContext.areSigns (n := n) X) (PassageContext.areSigns (n := n) Y) _
      (KappaPassage.IsMap.map_cls f) _ _)
  pull_act _ _ _ _ := rfl

/-- **Coherent classes are a torsor.** -/
theorem classesAction_isTorsor : (classesAction (w := w)).IsTorsor := fun {n} X => by
  have hX := PassageContext.areSigns (n := n) X
  refine ⟨(ObjectClasses.nonempty_of_invertible
    (PassageContext.base (n := n) X).2.2).map ULift.up, fun ⟨c⟩ ⟨c'⟩ => ?_⟩
  obtain ⟨z, hz, h⟩ := ObjectClasses.exists_shift hX c c'
  refine ⟨⟨z, fun a b d => ?_⟩, congrArg ULift.up h, fun z' hz' => Subtype.ext ?_⟩
  · have h₂ : (2 : ZMod 2) = 0 := rfl
    exact (congrArg (z b d + · + z a b) (hz a b d).symm).trans
      (by linear_combination (z a b + z b d) * h₂)
  · exact funext fun a => funext fun b => (hX.existsUnique_power (c.cls a b) (c'.cls a b)).unique
      (congrFun (congrFun (congrArg (fun c => c.down.cls) hz') a) b)
      (congrFun (congrFun (congrArg ObjectClasses.cls h) a) b)

/-- The classes of thick cells. -/
def classOf : (thickCells w).Map (objectClasses w) where
  app c := ⟨c.even.classes⟩
  push _ _ := rfl
  pull _ _ _ := rfl

/-- **Thick cells with given classes extend from the boundary.** -/
theorem extendFromBoundary_classOf : (classOf (w := w)).ExtendFromBoundary := by
  intro n X d c hc hd
  have hX := (PassageContext.base (n := op ⦋n⦌) X).2.1
  obtain ⟨e, he, hce⟩ := EvenCells.exists_of_faces (n := ⦋n⦌) (ℓ := superLines.line) d.down
    (fun φ h => (c φ.op h).even)
    (fun {_ j _ _ _ _} hy hf hg => exists_iso_comp_rightValue (hX j) hy hf hg)
    (fun ψ φ h h' => congrArg ThickCell.even (eq_of_heq (hc φ.op ψ.op h h')))
    (fun φ h => congrArg ULift.down (hd φ.op h))
  obtain ⟨g, hg⟩ := Tuples.exists_of_faces (J := .pairs) (n := ⦋n⦌) (D := fun _ => ZMod 2)
    (fun φ h t => (c φ.op h).cochain t.1 t.2) (fun _ => ⟨0⟩)
    fun ψ φ h h' t => heq_of_eq (congrFun (congrFun
      (congrArg ThickCell.cochain (eq_of_heq (hc φ.op ψ.op h h'))) t.1) t.2)
  refine ⟨⟨fun a b => g (a, b), e⟩, congrArg ULift.up he, fun φ h =>
    ThickCell.ext ?_ (hce φ.unop h)⟩
  exact funext fun a => funext fun b => hg φ.unop h (a, b)

end StatementNotions
