import Canon.Lemmas.SatakeTheory.Tori.Localisation.LastColour
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourReading

/-!
# The colours read without the further one

The colours of an operator are read in those with a further one for the new labels of its module.
The further colour is forgotten.

## Main definitions

* `SatakeTheory.LabelledOperator.lastReading`: the colours, read in those with the further one.
* `SatakeTheory.LabelledOperator.forgetLast`: the further colour is forgotten.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.LabelledOperator

variable {X Y : LabelledOperator.{w}} (f : X ⟶ Y)

/-- The other colours go where they went. -/
lemma index_coloursLast_eq_some {r : Fin (X.operator.points.index.card + 1)}
    {b : Fin Y.operator.points.index.card} :
    FactorisationOperad.Hom.index (coloursLast.map f) r = some b.castSucc ↔
      ∃ a, Fin.castSucc a = r ∧ (relabelMap f).points.index a = some b :=
  (Eq.congr_left (index_coloursLast_eq f r)).trans
    (HeckeActionOperad.positionsMap_eq_castAdd (relabelMap f) r b)

/-- Their labels go where they went. -/
lemma label_coloursLast_castSucc {a : Fin X.operator.points.index.card}
    {b : Fin Y.operator.points.index.card} (h : (relabelMap f).points.index a = some b)
    (h' : FactorisationOperad.Hom.index (coloursLast.map f) a.castSucc = some b.castSucc)
    (i : ((withLast X.operator.points X.card).colour a.castSucc).Label) :
    WithBase.castLabel (withLast_castSucc b)
        (FactorisationOperad.Hom.label (coloursLast.map f) _ _ h' i) =
      (relabelMap f).points.label a b h (WithBase.castLabel (withLast_castSucc a) i) :=
  Fin.ext (label_coloursLast f (a := a.succ) (b := b.succ) (WithModule.index_of_index h) h'
    (WithBase.castLabel (withLast_castSucc a) i) i rfl)

/-- **The colours of an operator, read in those with a further one for its new labels.** -/
def lastReading : LabelledOperator.{w} ⥤ ColourReading.{w} where
  obj X :=
    { whole := LanglandsTheory.withModule.obj (coloursLast.obj X)
      part := X.operator.points
      colour := Fin.castSucc
      strictMono := Fin.strictMono_castSucc
      colour_eq := withLast_castSucc }
  map f :=
    { whole := LanglandsTheory.withModule.map (coloursLast.map f)
      part := (relabelMap f).points
      index_eq_some := index_coloursLast_eq_some f
      label_eq := label_coloursLast_castSucc f }
  map_id X := ColourReading.Hom.ext
    ((congrArg LanglandsTheory.withModule.map (coloursLast.map_id X)).trans
      (LanglandsTheory.withModule.map_id _))
    (congrArg HeckeActionOperad.Hom.points (relabelMap_id X))
  map_comp f g := ColourReading.Hom.ext
    ((congrArg LanglandsTheory.withModule.map (coloursLast.map_comp f g)).trans
      (LanglandsTheory.withModule.map_comp _ _))
    (congrArg HeckeActionOperad.Hom.points (relabelMap_comp f g))

/-- The further colour is forgotten. -/
def forgetLast (X : LabelledOperator.{w}) : coloursLast.obj X ⟶ X.operator.points :=
  coloursIso.inv.app X ≫ forgetFirst X.operator.points X.card

lemma index_forgetLast {a : Fin (X.operator.points.index.card + 1)}
    {b : Fin X.operator.points.index.card} :
    FactorisationOperad.Hom.index (forgetLast X) a = some b ↔ a = b.castSucc := by
  obtain ⟨a, rfl⟩ := (firstLast _).surjective a
  have h : FactorisationOperad.Hom.index (forgetLast X) (firstLast _ a) =
      FactorisationOperad.Hom.index (forgetFirst X.operator.points X.card) a :=
    congrArg (fun a => FactorisationOperad.Hom.index (forgetFirst X.operator.points X.card) a)
      ((firstLast _).symm_apply_apply a)
  rw [h]
  induction a using Fin.cases with
  | zero => exact ⟨fun h => (nomatch h), fun h => absurd h (Fin.castSucc_lt_last b).ne'⟩
  | succ a =>
    exact ⟨fun h => congrArg Fin.castSucc (Option.some_injective _ h),
      fun h => congrArg some (Fin.castSucc_injective _ h)⟩

lemma label_forgetLast (b : Fin X.operator.points.index.card)
    (h : FactorisationOperad.Hom.index (forgetLast X) b.castSucc = some b)
    (i : ((withLast X.operator.points X.card).colour b.castSucc).Label) :
    FactorisationOperad.Hom.label (forgetLast X) _ _ h i =
      WithBase.castLabel (withLast_castSucc b) i := by
  have e : FactorisationOperad.Hom.index (coloursIso.inv.app X) b.castSucc = some b.succ :=
    congrArg some ((firstLast _).symm_apply_apply b.succ)
  exact (FactorisationOperad.compLabel_eq (coloursIso.inv.app X)
    (forgetFirst X.operator.points X.card) e rfl i).trans (Fin.ext rfl)

/-- The further colour is forgotten naturally. -/
lemma map_comp_forgetLast :
    coloursLast.map f ≫ forgetLast Y = forgetLast X ≫ (relabelMap f).points :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ forgetFirst Y.operator.points Y.card)
    (coloursIso.inv.naturality f)).trans ((Category.assoc _ _ _).trans
      ((congrArg (coloursIso.inv.app X ≫ ·)
        (withModuleMap_forgetFirst (relabelMap f) f.surjective)).trans
          (Category.assoc _ _ _).symm)))

/-- **The further colour is forgotten**, as a map of readings. -/
def forgetLastReading :
    (lastReading.{w} ⋙ ColourReading.source) ⋙ ColourReading.self ⟶ lastReading where
  app X :=
    { whole := 𝟙 (LanglandsTheory.withModule.obj (coloursLast.obj X))
      part := forgetLast X
      index_eq_some {r b} := by
        constructor
        · intro h
          exact ⟨r, rfl, index_forgetLast.2 (Option.some_injective _ h)⟩
        · rintro ⟨a, rfl, h⟩
          exact congrArg some (index_forgetLast.1 h)
      label_eq {a b} h h' i := by
        obtain rfl := index_forgetLast.1 h
        exact (label_forgetLast b h i).symm }
  naturality X Y f := ColourReading.Hom.ext
    ((Category.comp_id (LanglandsTheory.withModule.map (coloursLast.map f))).trans
      (Category.id_comp (LanglandsTheory.withModule.map (coloursLast.map f))).symm)
    (map_comp_forgetLast f)

end SatakeTheory.LabelledOperator

end
