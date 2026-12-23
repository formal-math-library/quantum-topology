import Canon.Lemmas.SatakeTheory.Existence.Joins.Words
import Canon.Lemmas.SatakeTheory.Existence.StepMaps
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sigma.Order
import Mathlib.Order.Hom.Set

/-!
# The labels of a tuple as steps

The labels of Hecke kind of a tuple of colours, as steps with one label each, join to the tuple.
When the labels are separate every map from steps to the tuple is a map to these steps followed by
the join, so the tuples of steps are coreflective among the tuples of separate labels.

## Main definitions and results

* `SatakeTheory.joinLabels X`: the labels of `X` join to `X`, those of one cluster in order.
* `SatakeTheory.existsUnique_comp_joinLabels`: maps from steps factor uniquely through it.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable (X : FactorisationOperad.{w}) {p : ℕ}

/-- The number of labels of Hecke kind. -/
def labelCount : ℕ :=
  Fintype.card (HeckeLabel X)

/-- The labels of Hecke kind are numbered in lexicographic order. -/
def labelOrder : Fin (labelCount X) ≃o Lex (HeckeLabel X) :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- The position of a label. -/
def labelPosition (c : Fin (labelCount X)) : Fin X.index.card :=
  (ofLex (labelOrder X c)).1.1

theorem isHecke_labelPosition (c : Fin (labelCount X)) :
    (X.colour (labelPosition X c)).isHecke = true :=
  (ofLex (labelOrder X c)).1.2

/-- A label at its position. -/
def labelAt (c : Fin (labelCount X)) : (X.colour (labelPosition X c)).Label :=
  (ofLex (labelOrder X c)).2

variable {X} in
/-- The number of a label. -/
def numberOf (b : Fin X.index.card) (hb : (X.colour b).isHecke = true) (j : (X.colour b).Label) :
    Fin (labelCount X) :=
  (labelOrder X).symm (toLex ⟨⟨b, hb⟩, j⟩)

/-- The positions of the labels. -/
def joinIndex : (steps.{w} (labelCount X)).index ⟶ X.index :=
  fun c => some (labelPosition X c)

/-- The labels at their positions. -/
def joinLabel (c : Fin (labelCount X)) (b : Fin X.index.card) (h : joinIndex X c = some b) :
    ((steps.{w} (labelCount X)).colour c).Label → (X.colour b).Label :=
  fun _ => Fin.cast (by rw [← Option.some_injective _ h]) (labelAt X c)

variable {X}

theorem labelPosition_numberOf {b : Fin X.index.card} (hb : (X.colour b).isHecke = true)
    (j : (X.colour b).Label) : labelPosition X (numberOf b hb j) = b := by
  rw [labelPosition, numberOf, OrderIso.apply_symm_apply]
  rfl

theorem joinLabel_numberOf {b : Fin X.index.card} (hb : (X.colour b).isHecke = true)
    (j : (X.colour b).Label) (h : joinIndex X (numberOf b hb j) = some b) (i : Fin 1) :
    joinLabel X (numberOf b hb j) b h i = j := by
  have key : ∀ (x : Lex (HeckeLabel X)) (hx : x = toLex ⟨⟨b, hb⟩, j⟩) (h' : (ofLex x).1.1 = b),
      Fin.cast (by rw [← h']) (ofLex x).2 = j := by
    rintro _ rfl _
    rfl
  exact key _ (OrderIso.apply_symm_apply _ _) (Option.some_injective _ h)

/-- A label is known from its position and its place there. -/
theorem eq_numberOf {c : Fin (labelCount X)} {b : Fin X.index.card} (h : joinIndex X c = some b)
    (i : Fin 1) : c = numberOf b (Option.some_injective _ h ▸ isHecke_labelPosition X c)
      (joinLabel X c b h i) := by
  obtain rfl := Option.some_injective _ h
  exact ((labelOrder X).symm_apply_apply c).symm

theorem meets_congr {Y Z : FactorisationOperad.{w}} {f : Y.index ⟶ Z.index}
    {l : ∀ a b, f a = some b → (Y.colour a).Label → (Z.colour b).Label}
    {b : Fin Z.index.card} {j j' : (Z.colour b).Label} (h : (Z.colour b).cluster j j')
    (a : Fin Y.index.card) : Meets f l b j a ↔ Meets f l b j' a :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun hi => (Z.colour b).cluster.trans hi h, fun hi =>
      (Z.colour b).cluster.trans hi ((Z.colour b).cluster.symm h)⟩

variable (X)

/-- **The labels of a tuple join to it**, those of one cluster in their order. -/
def joinLabels : steps.{w} (labelCount X) ⟶ X where
  index := joinIndex X
  label := joinLabel X
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false c b h hb := by
    obtain rfl := Option.some_injective _ h
    exact absurd ((isHecke_labelPosition X c).symm.trans hb) (by decide)
  exists_eq_label b hb j := ⟨numberOf b hb j, congrArg some (labelPosition_numberOf hb j),
    (0 : Fin 1), rfl, joinLabel_numberOf hb j _ _⟩
  before b j c c' := Meets (joinIndex X) (joinLabel X) b j c ∧
    Meets (joinIndex X) (joinLabel X) b j c' ∧ (c : Fin (labelCount X)) < c'
  before_congr b j j' h := by
    funext c c'
    rw [meets_congr h, meets_congr h]
  meets_of_before _ _ _ _ h := ⟨h.1, h.2.1⟩
  acyclic c h := by
    suffices ∀ x y : Fin (labelCount X), Relation.TransGen (fun c c' => ∃ b j,
        Meets (joinIndex X) (joinLabel X) b j c ∧ Meets (joinIndex X) (joinLabel X) b j c' ∧
          (c : Fin (labelCount X)) < c') x y → x < y from lt_irrefl _ (this c c h)
    intro x y h
    induction h with
    | single h => obtain ⟨_, _, -, -, h⟩ := h; exact h
    | tail _ h ih => obtain ⟨_, _, -, -, h⟩ := h; exact ih.trans h
  before_trans _ _ _ _ _ h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  before_total _ _ (c c' : Fin (labelCount X)) h h' hne :=
    (lt_or_gt_of_ne hne).imp (fun hlt => ⟨h, h', hlt⟩) fun hlt => ⟨h', h, hlt⟩

/-- All labels of a tuple are in different clusters. -/
def IsSeparate : Prop :=
  ∀ b, (X.colour b).cluster = ⊥

variable {X} (g : steps.{w} p ⟶ X)

/-- The label to which a step goes. -/
def stepTarget (a : Fin p) : Option (Fin (labelCount X)) :=
  if h : ∃ b, g.index a = some b then
    some (numberOf h.choose (g.hecke_of_meets h.choose_spec rfl)
      (g.label a _ h.choose_spec (0 : Fin 1)))
  else none

theorem stepTarget_of_eq {a : Fin p} {b : Fin X.index.card} (h : g.index a = some b) :
    stepTarget g a = some (numberOf b (g.hecke_of_meets h rfl) (g.label a b h (0 : Fin 1))) := by
  have h' : ∃ b, g.index a = some b := ⟨b, h⟩
  have key : ∀ b' (e : g.index a = some b'), numberOf b' (g.hecke_of_meets e rfl)
      (g.label a b' e (0 : Fin 1)) =
        numberOf b (g.hecke_of_meets h rfl) (g.label a b h (0 : Fin 1)) := by
    intro b' e
    obtain rfl := Option.some_injective _ (e.symm.trans h)
    rfl
  exact (dif_pos h').trans (congrArg some (key _ h'.choose_spec))

theorem stepTarget_eq_iff {a : Fin p} {b : Fin X.index.card} {hb : (X.colour b).isHecke = true}
    {j : (X.colour b).Label} : stepTarget g a = some (numberOf b hb j) ↔
      ∃ h : g.index a = some b, g.label a b h (0 : Fin 1) = j := by
  constructor
  · intro h
    by_cases h' : ∃ b', g.index a = some b'
    · obtain ⟨b', hb'⟩ := h'
      rw [stepTarget_of_eq g hb'] at h
      cases toLex.injective ((labelOrder X).symm.injective (Option.some_injective _ h))
      exact ⟨hb', rfl⟩
    · exact absurd ((dif_neg h').symm.trans h) (by simp)
  · rintro ⟨h, rfl⟩
    exact stepTarget_of_eq g h

theorem exists_eq_numberOf (c : Fin (labelCount X)) :
    ∃ (b : Fin X.index.card) (hb : (X.colour b).isHecke = true) (j : (X.colour b).Label),
      c = numberOf b hb j :=
  ⟨_, _, _, eq_numberOf (X := X) (c := c) rfl (0 : Fin 1)⟩

theorem meets_iff_stepTarget (hX : IsSeparate X) {a : Fin p} {b : Fin X.index.card}
    (hb : (X.colour b).isHecke = true) (j : (X.colour b).Label) :
    Meets g.index g.label b j a ↔ stepTarget g a = some (numberOf b hb j) := by
  have hj : ∀ {i}, (X.colour b).cluster i j ↔ i = j := fun {i} => by rw [hX b]; rfl
  rw [stepTarget_eq_iff]
  constructor
  · rintro ⟨-, h, i, hi⟩
    obtain rfl : (0 : Fin 1) = i := Subsingleton.elim _ _
    exact ⟨h, hj.1 hi⟩
  · rintro ⟨h, hi⟩
    exact ⟨rfl, h, (0 : Fin 1), hj.2 hi⟩

/-- The map to the labels of a map from steps to a tuple of separate labels. -/
def toLabels (hX : IsSeparate X) : steps.{w} p ⟶ steps (labelCount X) where
  index := stepTarget g
  label _ _ _ i := i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label c _ i := by
    obtain ⟨b, hb, j, rfl⟩ := exists_eq_numberOf c
    obtain ⟨a, h, i', -, rfl⟩ := g.exists_eq_label b hb j
    obtain rfl : (0 : Fin 1) = i' := Subsingleton.elim _ _
    exact ⟨a, stepTarget_of_eq g h, i, rfl, rfl⟩
  before c _ a a' := ∃ b hb j, c = numberOf b hb j ∧ g.before b j a a'
  before_congr _ _ _ _ := rfl
  meets_of_before c i a a' := by
    rintro ⟨b, hb, j, rfl, h⟩
    exact ⟨⟨rfl, (meets_iff_stepTarget g hX hb j).1 (g.meets_of_before b j a a' h).1, i, trivial⟩,
      rfl, (meets_iff_stepTarget g hX hb j).1 (g.meets_of_before b j a a' h).2, i, trivial⟩
  acyclic a h := g.acyclic a (h.lift id fun _ _ ⟨_, _, b, _, j, _, h⟩ => ⟨b, j, h⟩)
  before_trans c _ a a' a'' := by
    rintro ⟨b, hb, j, rfl, h⟩ ⟨b', hb', j', e, h'⟩
    cases toLex.injective ((labelOrder X).symm.injective e)
    exact ⟨b, hb, j, rfl, g.before_trans b j _ _ _ h h'⟩
  before_total c _ a a' := by
    rintro ⟨-, h, -⟩ ⟨-, h', -⟩ hne
    obtain ⟨b, hb, j, rfl⟩ := exists_eq_numberOf c
    exact (g.before_total b j a a' ((meets_iff_stepTarget g hX hb j).2 h)
      ((meets_iff_stepTarget g hX hb j).2 h') hne).imp (fun h => ⟨b, hb, j, rfl, h⟩)
        fun h => ⟨b, hb, j, rfl, h⟩

/-- A label meets itself alone. -/
theorem meets_joinLabels (hX : IsSeparate X) {c : Fin (labelCount X)} {b : Fin X.index.card}
    (hb : (X.colour b).isHecke = true) (j : (X.colour b).Label) :
    Meets (joinLabels X).index (joinLabels X).label b j c ↔ c = numberOf b hb j := by
  have hj : ∀ {i}, (X.colour b).cluster i j ↔ i = j := fun {i} => by rw [hX b]; rfl
  constructor
  · rintro ⟨-, h, i, hi⟩
    exact (eq_numberOf h i).trans (congrArg (numberOf b hb) (hj.1 hi))
  · rintro rfl
    exact ⟨rfl, congrArg some (labelPosition_numberOf hb j), (0 : Fin 1),
      hj.2 (joinLabel_numberOf hb j (congrArg some (labelPosition_numberOf hb j)) 0)⟩

/-- Steps that go to labels are ordered as there. -/
theorem before_comp_joinLabels (hX : IsSeparate X) {f : steps.{w} p ⟶ steps (labelCount X)}
    {b : Fin X.index.card} (hb : (X.colour b).isHecke = true) (j : (X.colour b).Label)
    {a a' : Fin p} : (f ≫ joinLabels X).before b j a a' ↔
      f.before (numberOf b hb j) (0 : Fin 1) a a' := by
  constructor
  · rintro ⟨-, -, ⟨c, hc, i, ha, ha', hi, h⟩ | ⟨c, c', ha, ha', h, h', hlt⟩⟩
    · obtain rfl : (0 : Fin 1) = i := Subsingleton.elim _ _
      rwa [← (meets_joinLabels hX hb j).1 ⟨rfl, hc, (0 : Fin 1), hi⟩]
    · rw [(meets_joinLabels hX hb j).1 h, (meets_joinLabels hX hb j).1 h'] at hlt
      exact (lt_irrefl _ hlt).elim
  · intro h
    obtain ⟨-, hc, i, hi⟩ := (meets_joinLabels hX hb j).2 rfl
    obtain rfl : (0 : Fin 1) = i := Subsingleton.elim _ _
    obtain ⟨ha, ha'⟩ := output_of_before h
    exact ⟨(meets_comp_iff _ _).2 ⟨rfl, _, ha, hc, (0 : Fin 1), hi⟩,
      (meets_comp_iff _ _).2 ⟨rfl, _, ha', hc, (0 : Fin 1), hi⟩, Or.inl ⟨_, hc, _, ha, ha', hi, h⟩⟩

theorem output_comp_joinLabels {f : steps.{w} p ⟶ steps (labelCount X)} {a : Fin p}
    {b : Fin X.index.card} (hb : (X.colour b).isHecke = true) (j : (X.colour b).Label) :
    output f a = some (numberOf b hb j) ↔ ∃ h : (f ≫ joinLabels X).index a = some b,
      (f ≫ joinLabels X).label a b h (0 : Fin 1) = j := by
  constructor
  · intro h
    have hc : (joinLabels X).index (numberOf b hb j) = some b :=
      congrArg some (labelPosition_numberOf hb j)
    exact ⟨comp_eq_some h hc, (compLabel_eq f (joinLabels X) h hc (0 : Fin 1)).trans
      (joinLabel_numberOf hb j hc 0)⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨c, ha, hc⟩ := exists_of_comp_eq_some h
    exact ha.trans (congrArg some ((eq_numberOf hc (0 : Fin 1)).trans
      (congrArg (numberOf b hb) (compLabel_eq f (joinLabels X) ha hc (0 : Fin 1)).symm)))

theorem toLabels_comp (hX : IsSeparate X) : toLabels g hX ≫ joinLabels X = g := by
  have hi : ∀ a b, (toLabels g hX ≫ joinLabels X).index a = some b ↔ g.index a = some b := by
    intro a b
    constructor
    · intro h
      obtain ⟨h', -⟩ := (stepTarget_eq_iff g).1 ((output_comp_joinLabels
        ((toLabels g hX ≫ joinLabels X).hecke_of_meets h rfl) _).2 ⟨h, rfl⟩)
      exact h'
    · intro h
      exact ((output_comp_joinLabels _ _).1 (stepTarget_of_eq g h)).choose
  refine Hom.ext_of (funext fun a => Option.ext (hi a)) (fun a b h h' i => ?_) fun b j a a' => ?_
  · obtain rfl : (0 : Fin 1) = i := Subsingleton.elim _ _
    exact ((output_comp_joinLabels _ _).1 (stepTarget_of_eq g h')).choose_spec
  · by_cases hb : (X.colour b).isHecke = true
    · rw [before_comp_joinLabels hX hb]
      constructor
      · rintro ⟨b', hb', j', e, h⟩
        cases toLex.injective ((labelOrder X).symm.injective e)
        exact h
      · exact fun h => ⟨b, hb, j, rfl, h⟩
    · exact iff_of_false
        (fun h => hb (Hom.hecke_of_meets _ (Hom.meets_of_before _ b j a a' h).1.2.choose rfl))
        fun h => hb (g.hecke_of_meets (g.meets_of_before b j a a' h).1.2.choose rfl)

/-- **Maps from steps to a tuple of separate labels** factor uniquely through its labels. -/
theorem existsUnique_comp_joinLabels (hX : IsSeparate X) :
    ∃! f : steps.{w} p ⟶ steps (labelCount X), f ≫ joinLabels X = g := by
  refine ⟨_, toLabels_comp g hX, ?_⟩
  rintro f rfl
  refine stepsHom_ext_of_imp (fun a => Option.ext fun c => ?_) fun a a' ⟨c, h⟩ => ?_
  · obtain ⟨b, hb, j, rfl⟩ := exists_eq_numberOf c
    exact (output_comp_joinLabels hb j).trans (stepTarget_eq_iff _).symm
  · obtain ⟨b, hb, j, rfl⟩ := exists_eq_numberOf c
    exact ⟨numberOf b hb j, b, hb, j, rfl, (before_comp_joinLabels hX hb j).2 h⟩

end SatakeTheory
