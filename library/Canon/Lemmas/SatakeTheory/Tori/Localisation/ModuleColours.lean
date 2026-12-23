import Canon.Lemmas.SatakeTheory.Tori.Localisation.LastColour

/-!
# Colours beside a module with labels

A module with a non-empty set of labels may become a further colour.  What acts on the module is
then convolved with it.  Here are all operations on modules with this property: the labels of the
module in the target are reached by those of the module and of what acts on it.  Operators with new
labels are a part of them, where the new labels are already reached by those of the module.

## Main definitions

* `SatakeTheory.ModuleColours`: colours beside a module, with `toHecke` to the operators of Hecke
  actions.
* `SatakeTheory.ModuleColours.first`, `SatakeTheory.ModuleColours.last`: the colours with the module as
  a further one.
* `SatakeTheory.LabelledOperator.toModuleColours`: the operators with new labels.
* `SatakeTheory.ModuleColours.positions`: the module takes the position of the further colour.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- Colours beside a module with a non-empty set of labels. -/
structure ModuleColours : Type w where
  /-- The colours. -/
  points : FactorisationOperad.{w}
  /-- One less than the number of labels of the module. -/
  card : ℕ

namespace ModuleColours

/-- They as an operator of Hecke actions. -/
abbrev operator (X : ModuleColours.{w}) : HeckeActionOperad.{w} :=
  ⟨X.points, MarkedFin.of 0, X.card + 1⟩

/-- An operation on the module that is one of colours when the module becomes a further colour. -/
@[ext]
structure Hom (X Y : ModuleColours.{w}) where
  /-- The operation. -/
  action : X.operator ⟶ Y.operator
  /-- The operation of colours. -/
  colours : withModule X.points X.card ⟶ withModule Y.points Y.card
  index_eq : ∀ a, colours.index a = WithModule.index action a
  label_eq : ∀ {a b} (h : colours.index a = some b) (h' : WithModule.index action a = some b) i,
    colours.label a b h i = WithModule.label action a b h' i

variable {X Y Z : ModuleColours.{w}}

instance : Category.{0} ModuleColours.{w} where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, fun a => by
      induction a using Fin.cases with
      | zero => rfl
      | succ a => rfl, fun {a b} h h' i => by
      obtain rfl : a = b := Option.some_injective _ h
      induction a using Fin.cases with
      | zero => rfl
      | succ a => rfl⟩
  comp f g := ⟨f.action ≫ g.action, f.colours ≫ g.colours, fun a => by
      refine Eq.trans ?_ (WithModule.index_comp f.action g.action a).symm
      exact congrArg₂ Option.bind (f.index_eq a) (funext g.index_eq), fun {a c} h h' i => by
      obtain ⟨b, hb, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h
      exact (FactorisationOperad.compLabel_eq f.colours g.colours hb hc i).trans
        ((congrArg _ (f.label_eq hb ((f.index_eq a).symm.trans hb) i)).trans
          ((g.label_eq hc ((g.index_eq b).symm.trans hc) _).trans
            (WithModule.label_comp f.action g.action _ _ h' i).symm))⟩
  id_comp f := Hom.ext (Category.id_comp f.action) (Category.id_comp f.colours)
  comp_id f := Hom.ext (Category.comp_id f.action) (Category.comp_id f.colours)
  assoc f g h := Hom.ext (Category.assoc f.action g.action h.action)
    (Category.assoc f.colours g.colours h.colours)

/-- The operations on the modules. -/
@[simps]
def toHecke : ModuleColours.{w} ⥤ HeckeActionOperad.{w} where
  obj := operator
  map f := Hom.action f

/-- The colours with the module as a further first one. -/
@[simps]
def first : ModuleColours.{w} ⥤ FactorisationOperad.{w} where
  obj X := withModule X.points X.card
  map f := Hom.colours f

/-- The colours with the module as a further last one. -/
def last : ModuleColours.{w} ⥤ FactorisationOperad.{w} :=
  first.copyObj (fun X => withLast X.points X.card) fun X => withModuleIso X.points X.card

end ModuleColours

namespace LabelledOperator

/-- An operator with its new labels. -/
@[simps]
def toModuleColours : LabelledOperator.{w} ⥤ ModuleColours.{w} where
  obj X := ⟨X.operator.points, X.card⟩
  map {X Y} f := (⟨relabelMap f, withModuleMap (relabelMap f) (Hom.surjective f), fun _ => rfl,
    fun _ _ _ => rfl⟩ : ModuleColours.Hom ⟨X.operator.points, X.card⟩ ⟨Y.operator.points, Y.card⟩)
  map_id X := ModuleColours.Hom.ext (relabelMap_id X) (colours.map_id X)
  map_comp f g := ModuleColours.Hom.ext (relabelMap_comp f g) (colours.map_comp f g)

end LabelledOperator

namespace ModuleColours

variable {X Y : ModuleColours.{w}} (f : X ⟶ Y)

/-- The map of positions when the module is the last colour. -/
lemma index_last (a : Fin (X.points.index.card + 1)) :
    FactorisationOperad.Hom.index (last.map f) (firstLast _ a) =
      (WithModule.index (Hom.action f) a).map (firstLast _) := by
  change ((some ((firstLast _).symm (firstLast _ a))).bind
    fun c => ((Hom.colours f).index c).bind (some ∘ firstLast _)) = _
  rw [Equiv.symm_apply_apply, Option.bind_some, Option.map_eq_bind]
  exact congrArg (Option.bind · _) (Hom.index_eq f a)

/-- The maps of labels when the module is the last colour. -/
lemma label_last {a : Fin (X.points.index.card + 1)} {b : Fin (Y.points.index.card + 1)}
    (h : WithModule.index (Hom.action f) a = some b)
    (h' : FactorisationOperad.Hom.index (last.map f) (firstLast _ a) = some (firstLast _ b))
    (i : ((withModule X.points X.card).colour a).Label)
    (i' : ((withLast X.points X.card).colour (firstLast _ a)).Label) (hi : i.val = i'.val) :
    (FactorisationOperad.Hom.label (last.map f) _ _ h' i').val =
      (WithModule.label (Hom.action f) a b h i).val := by
  let e := withModuleIso X.points X.card
  let e' := withModuleIso Y.points Y.card
  have ha : FactorisationOperad.Hom.index e.inv (firstLast _ a) = some a :=
    congrArg some ((firstLast _).symm_apply_apply a)
  have hb : FactorisationOperad.Hom.index e'.hom b = some (firstLast _ b) := rfl
  have hf : FactorisationOperad.Hom.index (first.map f) a = some b := (Hom.index_eq f a).trans h
  have h₁ := FactorisationOperad.compLabel_eq e.inv (first.map f ≫ e'.hom) ha
    (FactorisationOperad.comp_eq_some hf hb) i'
  have h₂ := FactorisationOperad.compLabel_eq (first.map f) e'.hom hf hb
    (FactorisationOperad.Hom.label e.inv _ _ ha i')
  refine (congrArg Fin.val (h₁.trans h₂)).trans ((congrArg Fin.val (Hom.label_eq f hf h
    (FactorisationOperad.Hom.label e.inv _ _ ha i'))).trans ?_)
  exact congrArg (fun j => (WithModule.label (Hom.action f) a b h j).val) (Fin.ext hi.symm)

/-- The positions are those of the operation, where the module takes the place of the further
colour. -/
lemma index_last_eq (p : Fin (X.points.index.card + 1)) :
    FactorisationOperad.Hom.index (last.map f) p = positionsMap (Hom.action f) p := by
  obtain ⟨a, rfl⟩ := (firstLast _).surjective p
  rw [index_last]
  induction a using Fin.cases with
  | zero =>
    refine Eq.symm ((Fin.addCases_right (Fin.last 0)).trans ?_)
    rfl
  | succ a =>
    change _ = HeckeActionOperad.positionsMap (Hom.action f) (Fin.castAdd _ a)
    rw [HeckeActionOperad.positionsMap, Fin.addCases_left]
    by_cases h : ((Hom.action f).act a).isSome
    · rw [WithModule.index_of_act h, if_pos h]
      rfl
    · rw [if_neg h]
      refine (congrArg (Option.map _) (if_neg h)).trans ?_
      rw [Option.map_map]
      rfl

/-- The module takes the position of the further colour. -/
def positions : PositionEmbedding toHecke (last.{w} ⋙ FactorisationOperad.toFinPtd)
    HeckeActionOperad.toFinPtd where
  toFun _ a := a
  strictMono _ := strictMono_id
  map_eq_some f p b := by
    refine (Eq.congr_left (index_last_eq f p)).trans ⟨fun h => ⟨p, rfl, h⟩, ?_⟩
    rintro ⟨_, rfl, h⟩
    exact h

end ModuleColours

end SatakeTheory

end
