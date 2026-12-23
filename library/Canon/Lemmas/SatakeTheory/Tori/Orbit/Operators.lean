import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleColour
import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Operators with a set of labels under those of the module

The operators of Hecke actions without scalar colours, each with a map from the labels of its module
to a non-empty finite set: objects of the module may be pulled back along it, and are then compared
with the values of colours with these labels on a fixed object without labels.

## Main definitions

* `SatakeTheory.PlainOperator`: the operators without scalar colours, with `toHecke` to all operators.
* `SatakeTheory.LabelledOperator`: those with a map of labels, fibred over them by `proj`.
* `SatakeTheory.LabelledOperator.relabel`: the module with the new labels, with `toRelabel`.
* `SatakeTheory.LabelledOperator.colours`: the colours with one more for the new labels.
* `SatakeTheory.LabelledOperator.free`: these colours and a module without labels, on which the new
  colour acts by `act`.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- An operator of Hecke actions without scalar colours. -/
structure PlainOperator : Type w where
  /-- The colours of the factorisation operad. -/
  points : FactorisationOperad.{w}
  /-- The number of labels of the module. -/
  size : ℕ

namespace PlainOperator

/-- The operator of Hecke actions. -/
abbrev operator (X : PlainOperator.{w}) : HeckeActionOperad.{w} :=
  ⟨X.points, MarkedFin.of 0, X.size⟩

instance : Category.{0} PlainOperator.{w} where
  Hom X Y := X.operator ⟶ Y.operator
  id X := 𝟙 X.operator
  comp f g := HeckeActionOperad.Hom.comp f g
  id_comp f := HeckeActionOperad.Hom.id_comp f
  comp_id f := HeckeActionOperad.Hom.comp_id f
  assoc f g h := HeckeActionOperad.Hom.assoc f g h

/-- The operators without scalar colours among all. -/
def toHecke : PlainOperator.{w} ⥤ HeckeActionOperad.{w} where
  obj := operator
  map f := f

end PlainOperator

/-- An operator without scalar colours and a map from the labels of its module to a non-empty finite
set. -/
structure LabelledOperator : Type w where
  /-- The operator. -/
  operator : PlainOperator.{w}
  /-- One less than the number of new labels. -/
  card : ℕ
  /-- The map of labels. -/
  label : Fin operator.size → Fin (card + 1)

namespace LabelledOperator

/-- An operation with a surjection of the new labels. -/
@[ext]
structure Hom (X Y : LabelledOperator.{w}) where
  /-- The operation. -/
  operator : X.operator ⟶ Y.operator
  /-- The map of the new labels. -/
  label : Fin (X.card + 1) → Fin (Y.card + 1)
  /-- It is surjective. -/
  surjective : Function.Surjective label
  /-- It is compatible with the labels of the modules. -/
  comm : ∀ i, label (X.label i) = Y.label (HeckeActionOperad.Hom.label operator i)

instance : Category.{0} LabelledOperator.{w} where
  Hom := Hom
  id _ := ⟨𝟙 _, id, Function.surjective_id, fun _ => rfl⟩
  comp f g := ⟨f.operator ≫ g.operator, g.label ∘ f.label, g.surjective.comp f.surjective, fun i =>
    (congrArg g.label (f.comm i)).trans (g.comm _)⟩
  id_comp f := Hom.ext (Category.id_comp f.operator) rfl
  comp_id f := Hom.ext (Category.comp_id f.operator) rfl
  assoc f g h := Hom.ext (Category.assoc f.operator g.operator h.operator) rfl

/-- Forgetting the new labels. -/
@[simps]
def proj : LabelledOperator.{w} ⥤ PlainOperator.{w} where
  obj X := X.operator
  map f := Hom.operator f

variable {X Y Z : LabelledOperator.{w}}

/-- The operation, as one of Hecke actions. -/
abbrev operation (f : X ⟶ Y) :
    HeckeActionOperad.Hom X.operator.operator Y.operator.operator :=
  Hom.operator f

/-- An operation on the modules with the new labels. -/
def relabelMap (f : X ⟶ Y) :
    (⟨X.operator.points, MarkedFin.of 0, X.card + 1⟩ : HeckeActionOperad.{w}) ⟶
      ⟨Y.operator.points, MarkedFin.of 0, Y.card + 1⟩ where
  points := (operation f).points
  scalars := fun i => Fin.elim0 i
  act a := ((operation f).act a).map fun l i => Y.label (l i)
  index_of_act a ha := (operation f).index_of_act a (Option.isSome_map.symm.trans ha)
  cluster_of_act a ha := (operation f).cluster_of_act a (Option.isSome_map.symm.trans ha)
  label := Hom.label f
  before := (operation f).before
  acting_of_before a a' ha := ((operation f).acting_of_before a a' ha).imp
    (And.imp_left Option.isSome_map.trans) (And.imp_left Option.isSome_map.trans)
  before_irrefl := (operation f).before_irrefl
  before_trans := (operation f).before_trans
  before_total a a' ha ha' := (operation f).before_total a a'
    ⟨Option.isSome_map.symm.trans ha.1, ha.2⟩ ⟨Option.isSome_map.symm.trans ha'.1, ha'.2⟩

lemma compAct_relabelMap (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X.operator.points.index.card) :
    HeckeActionOperad.compAct (relabelMap f) (relabelMap g) a =
      (HeckeActionOperad.compAct (operation f) (operation g) a).map fun l i => Z.label (l i) := by
  rcases hb : (operation f).points.index a with _ | b
  · rw [HeckeActionOperad.compAct_of_none (relabelMap f) (relabelMap g) hb,
      HeckeActionOperad.compAct_of_none (operation f) (operation g) hb, Option.map_map]
    refine (Option.map_map _ _ _).trans (congrArg (fun k => Option.map k _) ?_)
    funext l i
    exact Hom.comm g (l i)
  · rw [HeckeActionOperad.compAct_of_index (relabelMap f) (relabelMap g) hb,
      HeckeActionOperad.compAct_of_index (operation f) (operation g) hb, Option.map_map]
    exact Option.map_map _ _ _

lemma before_relabelMap (f : X ⟶ Y) (g : Y ⟶ Z) (a a' : Fin X.operator.points.index.card) :
    HeckeActionOperad.compBefore (relabelMap f) (relabelMap g) a a' ↔
      HeckeActionOperad.compBefore (operation f) (operation g) a a' := by
  simp only [HeckeActionOperad.compBefore, HeckeActionOperad.IsActingHecke,
    compAct_relabelMap, Option.isSome_map]
  simp only [relabelMap, Option.isSome_map]

lemma relabelMap_id (X : LabelledOperator.{w}) : relabelMap (𝟙 X) = 𝟙 _ :=
  HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl
    fun _ _ => Iff.rfl

lemma relabelMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    relabelMap (f ≫ g) = relabelMap f ≫ relabelMap g :=
  HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i)
    (fun a => (compAct_relabelMap f g a).symm) rfl fun a a' => (before_relabelMap f g a a').symm

/-- The module with the new labels. -/
def relabel : LabelledOperator.{w} ⥤ PlainOperator.{w} where
  obj X := ⟨X.operator.points, X.card + 1⟩
  map f := relabelMap f
  map_id := relabelMap_id
  map_comp := relabelMap_comp

/-- The colours with one more for the new labels, with which what acts on the module is
convolved. -/
def colours : LabelledOperator.{w} ⥤ FactorisationOperad.{w} where
  obj X := withModule X.operator.points X.card
  map f := withModuleMap (relabelMap f) (Hom.surjective f)
  map_id X := by
    have h : ∀ (g : (⟨X.operator.points, MarkedFin.of 0, X.card + 1⟩ : HeckeActionOperad.{w}) ⟶ _)
        (hg : Function.Surjective (HeckeActionOperad.Hom.label g)), g = 𝟙 _ →
          withModuleMap g hg = 𝟙 _ := by
      rintro _ hg rfl
      exact withModuleMap_id hg
    exact h _ _ (relabelMap_id X)
  map_comp f g := by
    have h : ∀ k (hk : Function.Surjective (HeckeActionOperad.Hom.label k)),
        k = relabelMap f ≫ relabelMap g → withModuleMap k hk =
          withModuleMap (relabelMap f) (Hom.surjective f) ≫
            withModuleMap (relabelMap g) (Hom.surjective g) := by
      rintro _ hk rfl
      exact withModuleMap_comp _ _ _ _ hk
    exact h _ _ (relabelMap_comp f g)

section

variable {P Q : FactorisationOperad.{w}} {l m n : ℕ}

/-- What acts before a pullback of the module. -/
lemma compAct_pullback (f : (⟨P, MarkedFin.of 0, m⟩ : HeckeActionOperad.{w}) ⟶
    ⟨Q, MarkedFin.of 0, n⟩) (r : Fin n → Fin l) (a : Fin P.index.card) :
    HeckeActionOperad.compAct f (HeckeActionOperad.ofPoints (𝟙 Q) r) a =
      (f.act a).map fun k i => r (k i) := by
  rcases hb : f.points.index a with _ | b
  · exact HeckeActionOperad.compAct_of_none _ _ hb
  · rw [HeckeActionOperad.compAct_of_index _ _ hb,
      Option.not_isSome_iff_eq_none.1 (HeckeActionOperad.not_isSome_act f hb)]
    rfl

/-- What acts after a pullback of the module. -/
lemma compAct_ofPoints_id (r : Fin l → Fin m) (f : (⟨P, MarkedFin.of 0, m⟩ :
    HeckeActionOperad.{w}) ⟶ ⟨Q, MarkedFin.of 0, n⟩) (a : Fin P.index.card) :
    HeckeActionOperad.compAct (HeckeActionOperad.ofPoints (𝟙 P) r) f a = f.act a := by
  rw [HeckeActionOperad.compAct_of_index _ _ (b := a) rfl]
  rcases f.act a with _ | l <;> rfl

lemma compBefore_pullback (f : (⟨P, MarkedFin.of 0, m⟩ : HeckeActionOperad.{w}) ⟶
    ⟨Q, MarkedFin.of 0, n⟩) (r : Fin n → Fin l) (a a' : Fin P.index.card) :
    HeckeActionOperad.compBefore f (HeckeActionOperad.ofPoints (𝟙 Q) r) a a' ↔ f.before a a' := by
  have hs : ∀ {a}, HeckeActionOperad.IsActingHecke (HeckeActionOperad.compAct f
      (HeckeActionOperad.ofPoints (𝟙 Q) r)) a ↔ HeckeActionOperad.IsActingHecke f.act a := by
    intro a
    rw [HeckeActionOperad.IsActingHecke, compAct_pullback, Option.isSome_map]
    rfl
  constructor
  · rintro ⟨h, h', ⟨-, -, hlt⟩ | ⟨-, hn⟩ | ⟨b, -, hb, -⟩⟩
    · exact hlt
    · exact absurd (hs.1 h').1 hn
    · exact absurd (hs.1 h).1 (HeckeActionOperad.not_isSome_act f hb)
  · intro hlt
    obtain ⟨h, h'⟩ := f.acting_of_before a a' hlt
    exact ⟨hs.2 h, hs.2 h', Or.inl ⟨h.1, h'.1, hlt⟩⟩

lemma compBefore_ofPoints_id (r : Fin l → Fin m) (f : (⟨P, MarkedFin.of 0, m⟩ :
    HeckeActionOperad.{w}) ⟶ ⟨Q, MarkedFin.of 0, n⟩) (a a' : Fin P.index.card) :
    HeckeActionOperad.compBefore (HeckeActionOperad.ofPoints (𝟙 P) r) f a a' ↔ f.before a a' := by
  have hs : ∀ {a}, HeckeActionOperad.IsActingHecke (HeckeActionOperad.compAct
      (HeckeActionOperad.ofPoints (𝟙 P) r) f) a ↔ HeckeActionOperad.IsActingHecke f.act a := by
    intro a
    rw [HeckeActionOperad.IsActingHecke, compAct_ofPoints_id]
    rfl
  constructor
  · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', hb, hb', hlt | hlt⟩⟩
    · exact nomatch h
    · exact nomatch h
    · obtain rfl : a = b := Option.some_injective _ hb
      obtain rfl : a' = b' := Option.some_injective _ hb'
      exact hlt
    · exact hlt.2.elim fun _ h => False.elim h
  · intro hlt
    obtain ⟨h, h'⟩ := f.acting_of_before a a' hlt
    exact ⟨hs.2 h, hs.2 h', Or.inr (Or.inr ⟨a, a', rfl, rfl, Or.inl hlt⟩)⟩

end

/-- The module is pulled back along the map of labels. -/
def toRelabel : proj.{w} ⟶ relabel where
  app X := HeckeActionOperad.ofPoints (𝟙 X.operator.points) X.label
  naturality X Y f := HeckeActionOperad.Hom.ext_of
    ((Category.comp_id (operation f).points).trans (Category.id_comp _).symm)
    (funext fun i => Fin.elim0 i)
    (fun a => (compAct_pullback (operation f) Y.label a).trans
      (compAct_ofPoints_id X.label (relabelMap f) a).symm)
    (funext fun i => (Hom.comm f i).symm) fun a a' =>
      (compBefore_pullback (operation f) Y.label a a').trans
        (compBefore_ofPoints_id X.label (relabelMap f) a a').symm

/-- The colours with one more for the new labels and a module without labels. -/
def free : LabelledOperator.{w} ⥤ PlainOperator.{w} where
  obj X := ⟨colours.obj X, 0⟩
  map f := HeckeActionOperad.ofPoints (colours.map f) id
  map_id X := by
    rw [colours.map_id]
    exact HeckeActionOperad.Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl
      fun _ _ => Iff.rfl
  map_comp {X Y Z} f g := by
    have hact : ∀ a, HeckeActionOperad.compAct
        (HeckeActionOperad.ofPoints (colours.map f) (id : Fin 0 → Fin 0))
        (HeckeActionOperad.ofPoints (colours.map g) (id : Fin 0 → Fin 0)) a = none := by
      intro a
      rcases hb : FactorisationOperad.Hom.index (colours.map f) a with _ | b
      · exact HeckeActionOperad.compAct_of_none _ _ hb
      · exact HeckeActionOperad.compAct_of_index _ _ hb
    refine HeckeActionOperad.Hom.ext_of (colours.map_comp f g) (funext fun i => Fin.elim0 i)
      (fun a => (hact a).symm) rfl fun a a' => ⟨fun h => h.elim, fun h => ?_⟩
    have hs := h.1.1
    rw [hact a] at hs
    exact nomatch hs

/-- The colour with the new labels acts on the module without labels. -/
def act : free.{w} ⟶ relabel where
  app X := actFirst X.operator.points X.card
  naturality _ _ f := ofPoints_comp_actFirst (relabelMap f) (Hom.surjective f)

/-- The operator at the source of an operation, with the new labels of its target. -/
def restrict {R : PlainOperator.{w}} (X : LabelledOperator.{w}) (g : R ⟶ X.operator) :
    LabelledOperator.{w} :=
  ⟨R, X.card, fun i => X.label (HeckeActionOperad.Hom.label g i)⟩

/-- Its operation to the target, which keeps the new labels. -/
def restrictMap {R : PlainOperator.{w}} (X : LabelledOperator.{w}) (g : R ⟶ X.operator) :
    X.restrict g ⟶ X :=
  { operator := g
    label := fun i => i
    surjective := Function.surjective_id
    comm := fun _ => rfl : Hom (X.restrict g) X }

instance {R : PlainOperator.{w}} (X : LabelledOperator.{w}) (g : R ⟶ proj.obj X) :
    proj.{w}.IsStronglyCartesian g (X.restrictMap g) where
  toIsHomLift := inferInstanceAs (proj.IsHomLift (proj.map (X.restrictMap g)) (X.restrictMap g))
  universal_property' {a'} g' φ' _ := by
    have h : g' ≫ g = proj.map φ' := IsHomLift.eq_of_isHomLift proj (g' ≫ g) φ'
    have h' : ∀ i, HeckeActionOperad.Hom.label (Hom.operator φ') i =
        HeckeActionOperad.Hom.label g (HeckeActionOperad.Hom.label g' i) := fun i =>
      congrFun (congrArg HeckeActionOperad.Hom.label h.symm) i
    let ψ : Hom a' X := φ'
    let χ : Hom a' (X.restrict g) := ⟨g', ψ.label, ψ.surjective, fun i =>
      (ψ.comm i).trans (congrArg X.label (h' i))⟩
    refine ⟨χ, ⟨inferInstanceAs (proj.IsHomLift (proj.map (show a' ⟶ X.restrict g from χ)) _),
      Hom.ext h rfl⟩, ?_⟩
    rintro χ' ⟨hχ', hφ⟩
    have e : g' = proj.map χ' := @IsHomLift.eq_of_isHomLift _ _ _ _ proj a' (X.restrict g) g' χ' hχ'
    exact Hom.ext e.symm (congrArg Hom.label hφ :)

instance : proj.{w}.IsFibered :=
  .of_exists_isStronglyCartesian fun X _ g => ⟨X.restrict g, X.restrictMap g, inferInstance⟩

end LabelledOperator

end SatakeTheory

end
