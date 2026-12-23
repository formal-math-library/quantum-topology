import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.BaseColours

/-!
# The new colour behind the others

The colours with one more for the new labels of the module, in the order in which the positions of
an operator are listed: the further colour comes last, as the module does.  Then the positions of
an operator are those of these colours.

## Main definitions

* `SatakeTheory.reorderIso`: a tuple of colours in another order.
* `SatakeTheory.LabelledOperator.coloursLast`: the colours with the further one last, with
  `SatakeTheory.LabelledOperator.coloursIso`.
* `SatakeTheory.LabelledOperator.lastPositions`: the module takes the position of the further colour.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement SatakeTheory.WithBase

noncomputable section

namespace SatakeTheory

section Reorder

variable {P Q R : FactorisationOperad.{w}}

/-- A bijection of positions that keeps the colours. -/
def reorderMap (e : Fin P.index.card ≃ Fin Q.index.card) (h : ∀ a, P.colour a = Q.colour (e a)) :
    P ⟶ Q where
  index := fun a => some (e a)
  label a b hb := castLabel ((h a).trans (congrArg Q.colour (Option.some_injective _ hb)))
  reflects a b hb i i' hi := (cluster_castLabel _ i i').1 hi
  isHecke_eq_false a b hb hk := (congrArg FactorisationColour.isHecke ((h a).trans
    (congrArg Q.colour (Option.some_injective _ hb)))).trans hk
  exists_eq_label b hk j := by
    have hb : P.colour (e.symm b) = Q.colour b := (h _).trans (congrArg _ (e.apply_symm_apply b))
    exact ⟨e.symm b, congrArg some (e.apply_symm_apply b), castLabel hb.symm j,
      (congrArg FactorisationColour.isHecke hb).trans hk, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic a h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b j a a' := by
    rintro ⟨-, h, -⟩ ⟨-, h', -⟩ hne
    exact absurd (e.injective (Option.some_injective _ (h.trans h'.symm))) hne

/-- The composite with the inverse bijection is the identity. -/
lemma reorderMap_comp_symm (e : Fin P.index.card ≃ Fin Q.index.card)
    (h : ∀ a, P.colour a = Q.colour (e a)) (h' : ∀ b, Q.colour b = P.colour (e.symm b)) :
    reorderMap e h ≫ reorderMap e.symm h' = 𝟙 P := by
  refine factorisation_hom_ext (funext fun a => congrArg some (e.symm_apply_apply a))
    (fun a b hab _ i => ?_) fun b j a a' _ _ hlt => ?_
  · exact FactorisationOperad.compLabel_eq (reorderMap e h) (reorderMap e.symm h') (b := e a) rfl
      hab i
  · obtain ⟨-, -, ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := hlt <;> exact h

/-- **A tuple of colours in another order.** -/
@[simps]
def reorderIso (e : Fin P.index.card ≃ Fin Q.index.card) (h : ∀ a, P.colour a = Q.colour (e a)) :
    P ≅ Q where
  hom := reorderMap e h
  inv := reorderMap e.symm fun b => ((h _).trans (congrArg _ (e.apply_symm_apply b))).symm
  hom_inv_id := reorderMap_comp_symm e h _
  inv_hom_id := reorderMap_comp_symm e.symm _ h

end Reorder

/-- The first position is put last. -/
@[simps]
def firstLast (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases (Fin.last n) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv := Fin.cases (by simp) (by simp)
  right_inv := Fin.lastCases (by simp) (by simp)

/-- A tuple of colours with a further last one, of Hecke kind with `m + 1` labels in one cluster. -/
def withLast (P : FactorisationOperad.{w}) (m : ℕ) : FactorisationOperad.{w} where
  index := FinPtd.of (P.index.card + 1)
  colour := Fin.lastCases (FactorisationColour.whole m true) P.colour

variable {P Q : FactorisationOperad.{w}} {m n : ℕ}

lemma withLast_castSucc (a : Fin P.index.card) : (withLast P m).colour a.castSucc = P.colour a :=
  Fin.lastCases_castSucc (motive := fun _ => FactorisationColour.{w}) a

lemma withLast_last :
    (withLast P m).colour (Fin.last P.index.card) = FactorisationColour.whole m true :=
  Fin.lastCases_last (motive := fun _ => FactorisationColour.{w})

/-- The further colour is the first one, and the others follow. -/
lemma withLast_firstLast (a : Fin (P.index.card + 1)) :
    (withLast P m).colour (firstLast _ a) = (withModule P m).colour a := by
  induction a using Fin.cases with
  | zero => exact withLast_last
  | succ a => exact withLast_castSucc a

variable (P m) in
/-- The further colour put first or last. -/
def withModuleIso : withModule P m ≅ withLast P m :=
  reorderIso (firstLast _) fun a => (withLast_firstLast a).symm

namespace LabelledOperator

/-- The colours with one more for the new labels, which comes last. -/
def coloursLast : LabelledOperator.{w} ⥤ FactorisationOperad.{w} :=
  colours.copyObj (fun X => withLast X.operator.points X.card) fun X =>
    withModuleIso X.operator.points X.card

/-- These are the colours with the further one first, in another order. -/
def coloursIso : colours.{w} ≅ coloursLast :=
  colours.isoCopyObj _ _

variable {X Y : LabelledOperator.{w}} (f : X ⟶ Y)

/-- The map of positions, in the first order. -/
lemma index_coloursLast (a : Fin (X.operator.points.index.card + 1)) :
    FactorisationOperad.Hom.index (coloursLast.map f) (firstLast _ a) =
      (WithModule.index (relabelMap f) a).map (firstLast _) := by
  change ((some ((firstLast _).symm (firstLast _ a))).bind
    fun c => (WithModule.index (relabelMap f) c).bind (some ∘ firstLast _)) = _
  rw [Equiv.symm_apply_apply, Option.bind_some, Option.map_eq_bind]

/-- The maps of labels, in the first order. -/
lemma label_coloursLast {a : Fin (X.operator.points.index.card + 1)}
    {b : Fin (Y.operator.points.index.card + 1)} (h : WithModule.index (relabelMap f) a = some b)
    (h' : FactorisationOperad.Hom.index (coloursLast.map f) (firstLast _ a) =
      some (firstLast _ b)) (i : ((withModule X.operator.points X.card).colour a).Label)
    (i' : ((withLast X.operator.points X.card).colour (firstLast _ a)).Label)
    (hi : i.val = i'.val) :
    (FactorisationOperad.Hom.label (coloursLast.map f) _ _ h' i').val =
      (WithModule.label (relabelMap f) a b h i).val := by
  let e := withModuleIso X.operator.points X.card
  let e' := withModuleIso Y.operator.points Y.card
  have ha : FactorisationOperad.Hom.index e.inv (firstLast _ a) = some a :=
    congrArg some ((firstLast _).symm_apply_apply a)
  have hb : FactorisationOperad.Hom.index e'.hom b = some (firstLast _ b) := rfl
  have h₁ := FactorisationOperad.compLabel_eq e.inv (colours.map f ≫ e'.hom) ha
    (FactorisationOperad.comp_eq_some h hb) i'
  have h₂ := FactorisationOperad.compLabel_eq (colours.map f) e'.hom h hb
    (FactorisationOperad.Hom.label e.inv _ _ ha i')
  refine (congrArg Fin.val (h₁.trans h₂)).trans ?_
  exact congrArg (fun j => (WithModule.label (relabelMap f) a b h j).val) (Fin.ext hi.symm)

/-- The map of positions is that of the operator, where the module takes the place of the further
colour. -/
lemma index_coloursLast_eq (p : Fin (X.operator.points.index.card + 1)) :
    FactorisationOperad.Hom.index (coloursLast.map f) p =
      HeckeActionOperad.positionsMap (relabelMap f) p := by
  obtain ⟨a, rfl⟩ := (firstLast _).surjective p
  rw [index_coloursLast]
  induction a using Fin.cases with
  | zero =>
    refine Eq.symm ((Fin.addCases_right (Fin.last 0)).trans ?_)
    rfl
  | succ a =>
    change _ = HeckeActionOperad.positionsMap (relabelMap f) (Fin.castAdd _ a)
    rw [HeckeActionOperad.positionsMap, Fin.addCases_left]
    by_cases h : ((relabelMap f).act a).isSome
    · rw [WithModule.index_of_act h, if_pos h]
      rfl
    · rw [if_neg h]
      refine (congrArg (Option.map _) (if_neg h)).trans ?_
      rw [Option.map_map]
      rfl

/-- The module takes the position of the further colour. -/
def lastPositions : PositionEmbedding (relabel.{w} ⋙ PlainOperator.toHecke)
    (coloursLast ⋙ FactorisationOperad.toFinPtd) HeckeActionOperad.toFinPtd where
  toFun _ a := a
  strictMono _ := strictMono_id
  map_eq_some f p b := by
    refine (Eq.congr_left (index_coloursLast_eq f p)).trans ⟨fun h => ⟨p, rfl, h⟩, ?_⟩
    rintro ⟨_, rfl, h⟩
    exact h

end LabelledOperator

end SatakeTheory

end
