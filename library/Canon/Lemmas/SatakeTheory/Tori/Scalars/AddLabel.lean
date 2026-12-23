import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ScalarReading

/-!
# Operators among those with a further label of the module

An operator without scalar colours goes to the one with a further label of the module, at which
scalars would act: all other labels are kept.  Conversely the base colours that stand for scalars
may be forgotten.

## Main definitions

* `SatakeTheory.WithBase.add`, `SatakeTheory.WithBase.forget`: colours among those with further base
  colours, and these forgotten.
* `SatakeTheory.addLabel`: an operator in the one with a further label of the module.
* `SatakeTheory.addLabelReading`: the same, read at the labels that are kept.
* `SatakeTheory.forgetBase`: the base colours that stand for scalars are forgotten.
-/

universe w u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

namespace WithBase

variable {P Q : FactorisationOperad.{w}} {s t : ℕ}

/-- Some colours are kept, no two at one place, and the others are forgotten; base colours may be
new. -/
def partialMap (f : Fin P.index.card → Option (Fin Q.index.card))
    (hc : ∀ a b, f a = some b → P.colour a = Q.colour b)
    (hf : ∀ a a' b, f a = some b → f a' = some b → a = a')
    (hs : ∀ b, (Q.colour b).isHecke = true → ∃ a, f a = some b) : P ⟶ Q where
  index := f
  label a b h := castLabel (hc a b h)
  reflects a b h i i' := (cluster_castLabel (hc a b h) i i').1
  isHecke_eq_false a b h hk := (congrArg FactorisationColour.isHecke (hc a b h)).trans hk
  exists_eq_label b hk j :=
    have ⟨a, h⟩ := hs b hk
    ⟨a, h, castLabel (hc a b h).symm j,
      (congrArg FactorisationColour.isHecke (hc a b h)).trans hk, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b _ a a' ha ha' hne := absurd (hf a a' b ha.2.choose ha'.2.choose) hne

variable (P s)

/-- Colours among those with further base colours. -/
def add : P ⟶ withBase P s :=
  partialMap (fun a => some (Fin.castAdd s a))
    (fun a _ h => (colour_left a).symm.trans (congrArg _ (Option.some_injective _ h)))
    (fun _ _ _ h h' => Fin.castAdd_injective _ _ (Option.some_injective _ (h.trans h'.symm)))
    fun b hb => by
      induction b using Fin.addCases with
      | left a => exact ⟨a, rfl⟩
      | right i => exact nomatch (isHecke_right i).symm.trans hb

/-- The colours that are not further base colours. -/
def kept : Fin (P.index.card + s) → Option (Fin P.index.card) :=
  Fin.addCases some fun _ => none

variable {P s}

lemma kept_left (a : Fin P.index.card) : kept P s (Fin.castAdd s a) = some a :=
  Fin.addCases_left a

lemma kept_right (i : Fin s) : kept P s (Fin.natAdd _ i) = none :=
  Fin.addCases_right i

lemma kept_eq {a : Fin (P.index.card + s)} {b : Fin P.index.card} (h : kept P s a = some b) :
    Fin.castAdd s b = a := by
  induction a using Fin.addCases with
  | left a => rw [Option.some_injective _ ((kept_left a).symm.trans h)]
  | right i => exact nomatch (kept_right i).symm.trans h

variable (P s)

/-- Further base colours are forgotten. -/
def forget : withBase P s ⟶ P :=
  partialMap (kept P s) (fun _ b h => (congrArg _ (kept_eq h).symm).trans (colour_left b))
    (fun _ _ _ h h' => (kept_eq h).symm.trans (kept_eq h'))
    fun b _ => ⟨Fin.castAdd s b, kept_left b⟩

variable {P s} (F : P ⟶ Q) (σ : Fin s → Option (Fin t))

/-- Maps of colours among those with further base colours. -/
lemma comp_add : F ≫ add Q t = add P s ≫ withBaseMap F σ := by
  refine factorisation_hom_ext (funext fun a => ?_) (fun a b h h' i => ?_)
    fun b j a a' ha ha' hlt => ⟨ha, ha', Or.inr ⟨_, _, rfl, rfl, ?_⟩⟩
  · change (F.index a).bind _ = index F σ (Fin.castAdd s a)
    rw [index_left]
    rcases F.index a with _ | b <;> rfl
  · obtain ⟨c, hc, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h
    obtain rfl := Option.some_injective _ hb
    refine (FactorisationOperad.compLabel_eq F (add Q t) hc rfl i).trans ?_
    refine Eq.symm ((FactorisationOperad.compLabel_eq (add P s) (withBaseMap F σ) rfl
      (index_left_eq.2 hc) i).trans ?_)
    exact label_left (index_left_eq.2 hc) _
  · obtain ⟨-, -, ⟨c, hc, i, -, -, hi, h⟩ | ⟨_, _, _, _, h⟩⟩ := hlt
    · obtain rfl := Option.some_injective _ hc
      refine before_left.2 ⟨a, a', rfl, rfl, ?_⟩
      rwa [← F.before_congr c i _ ((cluster_castLabel (colour_left c) _ _).2 hi)]
    · exact h.elim

/-- Maps of colours where further base colours are forgotten. -/
lemma comp_forget : withBaseMap F σ ≫ forget Q t = forget P s ≫ F := by
  refine factorisation_hom_ext (funext fun a => ?_) (fun a b h h' i => ?_)
    fun b j a a' ha ha' hlt => ⟨ha, ha', ?_⟩
  · change (index F σ a).bind (kept Q t) = (kept P s a).bind F.index
    induction a using Fin.addCases with
    | left a =>
      rw [index_left, kept_left, Option.bind_some]
      rcases F.index a with _ | b
      · rfl
      · exact kept_left b
    | right i =>
      rw [index_right, kept_right]
      rcases σ i with _ | j
      · rfl
      · exact kept_right j
  · obtain ⟨c, hc, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h'
    obtain rfl := kept_eq hc
    refine (FactorisationOperad.compLabel_eq (withBaseMap F σ) (forget Q t) (index_left_eq.2 hb)
      (kept_left b) i).trans ?_
    refine Eq.trans ?_ (FactorisationOperad.compLabel_eq (forget P s) F hc hb i).symm
    exact congrArg (castLabel (colour_left b)) (label_left (index_left_eq.2 hb) i)
  · obtain ⟨-, -, ⟨c, hc, i, h, h', hi, hlt⟩ | ⟨_, _, _, _, hlt⟩⟩ := hlt
    · obtain rfl := kept_eq hc
      obtain ⟨a, a', rfl, rfl, hlt⟩ := before_left.1 hlt
      refine Or.inr ⟨a, a', kept_left a, kept_left a', ?_⟩
      rwa [← F.before_congr b _ j hi]
    · exact hlt.elim

end WithBase

section

variable {P Q : FactorisationOperad.{w}} {m n : ℕ}

/-- An operator among those with a further label of the module. -/
abbrev succLabel (P : FactorisationOperad.{w}) (m : ℕ) :
    (⟨P, MarkedFin.of 0, m⟩ : HeckeActionOperad.{w}) ⟶ ⟨withBase P 0, MarkedFin.of 0, m + 1⟩ :=
  ofPoints (WithBase.add P 0) Fin.succ

variable (f : (⟨P, MarkedFin.of 0, m⟩ : HeckeActionOperad.{w}) ⟶ ⟨Q, MarkedFin.of 0, n⟩)

lemma compAct_succLabel (a : Fin P.index.card) :
    compAct f (succLabel Q n) a = compAct (succLabel P m) (ScalarsAsColours.map f) a := by
  refine Eq.trans ?_ ((compAct_of_index (succLabel P m) (ScalarsAsColours.map f)
    (b := Fin.castAdd 0 a) rfl).trans ((congrArg _ (ScalarsAsColours.act_left f a)).trans
      (Option.map_map _ _ _))).symm
  rcases hb : (Hom.points f).index a with _ | b
  · exact compAct_of_none f _ hb
  · rw [compAct_of_index f _ hb, Option.not_isSome_iff_eq_none.1 (not_isSome_act f hb)]
    rfl

lemma comp_succLabel : f ≫ succLabel Q n = succLabel P m ≫ ScalarsAsColours.map f := by
  refine action_hom_ext (WithBase.comp_add (Hom.points f) (ScalarsAsColours.scalars f))
    (funext fun i => Fin.elim0 i) (compAct_succLabel f) rfl fun a a' ha ha' hlt =>
      ⟨ha, ha', Or.inr (Or.inr ⟨_, _, rfl, rfl, Or.inl ⟨a, a', rfl, rfl, ?_⟩⟩)⟩
  have hs : ∀ {a}, IsActingHecke (compAct f (succLabel Q n)) a → (f.act a).isSome := fun h =>
    ((isSome_compAct f _ _).1 h.1).resolve_right fun ⟨_, _, h⟩ => nomatch h
  obtain ⟨h, h', ⟨-, -, hlt⟩ | ⟨-, hn⟩ | ⟨b, -, hb, -⟩⟩ := hlt
  · exact hlt
  · exact absurd (hs h') hn
  · exact absurd (hs h) (not_isSome_act f hb)

end

/-- **An operator among those with a further label of the module**, at which nothing acts. -/
def addLabel : 𝟭 PlainOperator.{w} ⟶ PlainOperator.toHecke ⋙ scalarsAsColours where
  app X := succLabel X.points X.size
  naturality _ _ f := comp_succLabel f

lemma slotMap_addLabel (X : PlainOperator.{u + 1}) (s : Slot X.operator) :
    slotMap (addLabel.app X) s = some (ScalarReading.slot s) := by
  rcases s with a | i | _
  · rfl
  · exact Fin.elim0 i
  · rfl

/-- **The further label of the module is read at a rational point.** -/
def addLabelReading : PlainOperator.toHecke ⋙ RationalReading.self.{u} ⟶
    PlainOperator.toHecke ⋙ scalarReading where
  app X :=
    { whole := addLabel.app X
      part := 𝟙 X.operator
      slotMap_eq_some {r t} := by
        refine (Eq.congr_left (slotMap_addLabel X r)).trans ⟨fun h => ⟨r, rfl, ?_⟩, ?_⟩
        · exact (slotMap_id r).trans
            (congrArg some (ScalarReading.injective_slot (Option.some_injective _ h)))
        · rintro ⟨s, rfl, h⟩
          rw [← Option.some_injective _ ((slotMap_id s).symm.trans h)]
          rfl
      slotLabel_eq {s t} h h' i := by
        obtain rfl : s = t := Option.some_injective _ ((slotMap_id s).symm.trans h)
        rcases s with a | l | _
        · rfl
        · exact Fin.elim0 l
        · rfl }
  naturality X Y f := RationalReading.Hom.ext (addLabel.naturality f)
    ((Category.comp_id (X := X.operator) f).trans (Category.id_comp (X := X.operator) f).symm)

/-- **The base colours that stand for scalars are forgotten.** -/
def forgetBase : scalarsAsColours.{w} ⋙ PlainOperator.colours ⟶ algebraPart where
  app X := WithBase.forget X.points X.scalars.card
  naturality _ _ f := WithBase.comp_forget (Hom.points f) (ScalarsAsColours.scalars f)

end SatakeTheory
