import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledColour
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepOperations
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleColour

/-!
# Two colours with several labels that act in turn

Colours with a join act on the module, one after the other, at some of its labels.  This is the
action of the join.  For two colours the second one acts on what the first one leaves, and the first
one acts in one step when the second one is kept or forgotten.

## Main definitions and results

* `SatakeTheory.MainEquivalence.jointAction`: the colours of a join act in turn, with
  `SatakeTheory.MainEquivalence.toJoinAction`.
* `SatakeTheory.MainEquivalence.pairJoin`: the join of two colours.
* `SatakeTheory.MainEquivalence.actBeside`: the first one acts and the second one is kept, with
  `SatakeTheory.MainEquivalence.actBeside_comp`.
* `SatakeTheory.MainEquivalence.secondOfPair`, `SatakeTheory.MainEquivalence.keptOfPair`,
  `SatakeTheory.MainEquivalence.forgetKept`: the parts of their action.
-/

noncomputable section

universe u w

open CategoryTheory LanglandsStatement LanglandsTheory LanglandsStatement.HeckeActionOperad
  SatakeTheory.ModuleFibre SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

section Join

variable {Y : FactorisationOperad.{u + 1}} {t : ℕ} (f : Y ⟶ (heckeObject t).points)

/-- Colours with a join, beside a module. -/
abbrev joinBeside (s : ℕ) : ModuleFibre.withModule Y s ⟶ besideLabels.{u} t s := ofPoints f id

/-- The join as an operation with a colour as output. -/
abbrev joinColour (s : ℕ) : ColourOperation.{u + 1} :=
  ⟨ModuleFibre.withModule Y s, besideLabels.{u} t s, joinBeside f s, (0 : Fin 1)⟩

variable {s : ℕ} (e : Fin (t + 1) → Fin s)

/-- **The colours of a join act in turn.** -/
abbrev jointAction : ModuleOperation.{u + 1} :=
  mapOperation (joinBeside f s ≫ colourAction.{u + 1} t e)

/-- **Their action is that of the join.** -/
def toJoinAction : jointAction f e ⟶ mapOperation (colourAction.{u + 1} t e) :=
  partOfFac (joinBeside f s) (colourAction t e) (𝟙 _)
    (congrArg (joinBeside f s ≫ ·) (Category.comp_id _))

/-- The colours are joined and then act. -/
def actedJoin : ModuleOperation.toOperation.obj (jointAction f e) ⟶ (joinColour f s).whole :=
  ⟨𝟙 _, colourAction t e, Category.id_comp _, rfl⟩

end Join

/-- There is one map to no colours. -/
theorem hom_ext_modulePoints {P : FactorisationOperad.{w}} {t : ℕ}
    (f g : P ⟶ (moduleObject.{w} t).points) : f = g := by
  refine SatakeTheory.factorisation_hom_ext (funext fun a => ?_) (fun _ b => Fin.elim0 b)
    fun b => Fin.elim0 b
  generalize f.index a = o, g.index a = o'
  rcases o with _ | b
  · rcases o' with _ | b
    · rfl
    · exact Fin.elim0 b
  · exact Fin.elim0 b

section Pair

variable {n r s : ℕ}

/-- When the first of two colours acts and the second one does not, this is one step. -/
theorem isStep_of_act_pair {Z : HeckeActionOperad.{u + 1}}
    (f : ModuleFibre.withModule (pairObject n r).points s ⟶ Z) {l : Fin (n + 1) → Fin Z.size}
    (h₀ : f.act (0 : Fin 2) = some l) (h₁ : f.act (1 : Fin 2) = none) :
    IsStep (ρ := mapOperation f) fun i : ULift.{u} (Fin (n + 1)) => l i.down where
  exists_actingInputs := by
    refine ⟨(0 : Fin 2), Set.ext fun (a : Fin 2) => ⟨fun ha => ?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
    · match a with
      | 0 => rfl
      | 1 => exact nomatch h₁ ▸ ha.1
    · rintro rfl
      exact ⟨(congrArg Option.isSome h₀).trans rfl, rfl⟩
    · rintro ⟨l', hl', i, rfl⟩
      obtain rfl := Option.some_injective _ (h₀.symm.trans hl')
      exact ⟨ULift.up i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨l, h₀, i.down, rfl⟩

variable (r) (l : Fin (n + 1) → Fin s)

/-- **The first of two colours acts at some labels** and the second one is kept. -/
def actBeside :
    ModuleFibre.withModule (pairObject.{u + 1} n r).points s ⟶ besideLabels.{u} r s where
  points := (actFirstMap n r).points
  scalars i := Fin.elim0 i
  act (a : Fin 2) :=
    match a with
    | 0 => some l
    | 1 => none
  index_of_act (a : Fin 2) h := by
    match a with
    | 0 => rfl
    | 1 => exact nomatch (h : false = true)
  cluster_of_act (a : Fin 2) h _ _ := by
    match a with
    | 0 => trivial
    | 1 => exact nomatch (h : false = true)
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total (a : Fin 2) (a' : Fin 2) h h' hne := by
    match a, a' with
    | 0, 0 => exact absurd rfl hne
    | 1, _ => exact nomatch (h.1 : false = true)
    | 0, 1 => exact nomatch (h'.1 : false = true)

/-- The second colour may be forgotten before or after the first one has acted. -/
theorem actBeside_comp_forget : actBeside.{u} r l ≫ ofPoints (forgetColour r) id =
    joinBeside (keepFirst n r) s ≫ colourAction n l := by
  have h₀ : (actBeside.{u} r l ≫ ofPoints (forgetColour r) id).act (0 : Fin 2) = some l :=
    compAct_of_none (actBeside r l) (ofPoints (forgetColour r) id) (a := (0 : Fin 2)) rfl
  have h₁ : (actBeside.{u} r l ≫ ofPoints (forgetColour r) id).act (1 : Fin 2) = none :=
    (compAct_of_index (actBeside r l) (ofPoints (forgetColour r) id) (a := (1 : Fin 2))
      (b := (0 : Fin 1)) rfl).trans rfl
  refine hom_moduleObject_ext rfl (fun (a : Fin 2) => ?_) rfl
    fun (a : Fin 2) (a' : Fin 2) h h' => ?_
  · match a with
    | 0 => exact h₀.trans (compAct_of_index (joinBeside (keepFirst n r) s) (colourAction n l)
        (a := (0 : Fin 2)) (b := (0 : Fin 1)) rfl).symm
    | 1 => exact h₁.trans (compAct_of_none (joinBeside (keepFirst n r) s) (colourAction n l)
        (a := (1 : Fin 2)) rfl).symm
  · match a, a' with
    | 0, 0 => rfl
    | 1, _ => exact nomatch h₁ ▸ h
    | 0, 1 => exact nomatch h₁ ▸ h'

/-- The second colour may be forgotten after the first one has acted. -/
def forgetKept : jointAction (keepFirst.{u + 1} n r) l ⟶ mapOperation (actBeside r l) :=
  partOfFac (𝟙 _) (actBeside r l) (ofPoints (forgetColour r) id)
    ((Category.id_comp _).trans (actBeside_comp_forget r l))

/-- When the second colour is kept the first one acts in one step. -/
theorem isStep_actBeside :
    IsStep (ρ := mapOperation (actBeside.{u} r l)) fun i : ULift.{u} (Fin (n + 1)) => l i.down :=
  isStep_of_act_pair (actBeside r l) rfl rfl

/-- When the second colour is forgotten the first one acts in one step. -/
theorem isStep_keepFirst : IsStep (ρ := jointAction (keepFirst.{u + 1} n r) l)
    fun i : ULift.{u} (Fin (n + 1)) => l i.down :=
  isStep_of_act_pair (joinBeside (keepFirst n r) s ≫ colourAction n l) (l := l)
    ((compAct_of_index (joinBeside (keepFirst n r) s) (colourAction n l) (a := (0 : Fin 2))
      (b := (0 : Fin 1)) rfl).trans rfl)
    ((compAct_of_none (joinBeside (keepFirst n r) s) (colourAction n l) (a := (1 : Fin 2))
      rfl).trans rfl)

end Pair

section Turn

variable {n r t s : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q)
  (e : Fin (t + 1) → Fin s)

/-- The join of two colours along a map of their labels. -/
abbrev pairJoin : (pairObject.{u + 1} n r).points ⟶ (heckeObject t).points :=
  Hom.points (convolveMap n r) ≫ Hom.points (colourDiagonal q hq)

/-- In a join of two colours the first one comes first. -/
theorem lt_of_before_pairJoin {b : Fin 1} {j : Fin (t + 1)} {a a' : Fin 2}
    (h : (pairJoin.{u} q hq).before b j a a') : a < a' := by
  obtain ⟨-, -, ⟨_, _, _, -, -, -, h⟩ | ⟨b, b', -, -, h⟩⟩ := h
  · exact h.2.2
  · exact absurd h.2.2 (Subsingleton.elim (α := Fin 1) b b' ▸ lt_irrefl _)

/-- **Two colours act in turn.** -/
theorem actBeside_comp : actBeside.{u} r (e ∘ q ∘ leftLabel n r) ≫
    colourAction r (e ∘ q ∘ rightLabel n r) = joinBeside (pairJoin q hq) s ≫ colourAction t e := by
  have ha (a : Fin 2) : (joinBeside (pairJoin.{u} q hq) s ≫ colourAction t e).act a =
      some fun i => e ((pairJoin q hq).label a (0 : Fin 1) rfl i) :=
    (compAct_of_index (joinBeside (pairJoin q hq) s) (colourAction t e) (b := (0 : Fin 1))
      rfl).trans rfl
  refine Eq.symm ?_
  refine SatakeTheory.action_hom_ext (hom_ext_modulePoints _ _) (funext fun i => Fin.elim0 i)
    (fun (a : Fin 2) => ?_) rfl fun (a : Fin 2) (a' : Fin 2) h h' hb => ?_
  · refine (ha a).trans (Eq.symm ?_)
    match a with
    | 0 => exact compAct_of_none (actBeside r (e ∘ q ∘ leftLabel n r)) _ (a := (0 : Fin 2)) rfl
    | 1 =>
      exact (compAct_of_index (actBeside r (e ∘ q ∘ leftLabel n r))
        (colourAction r (e ∘ q ∘ rightLabel n r)) (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl).trans
          rfl
  · obtain ⟨-, -, ⟨-, -, hb⟩ | ⟨hb, -⟩ | ⟨b, b', -, -, hb | ⟨rfl, j, hb⟩⟩⟩ := hb
    · exact hb.elim
    · exact nomatch hb
    · exact hb.elim
    · have := lt_of_before_pairJoin q hq hb
      match a, a' with
      | 0, 0 => exact absurd this (lt_irrefl _)
      | 1, _ => exact absurd this (by omega)
      | 0, 1 => exact ⟨h, h', Or.inr (Or.inl ⟨rfl, nofun⟩)⟩

/-- **The second colour acts** after the first one. -/
def secondOfPair : jointAction (pairJoin.{u} q hq) e ⟶
    mapOperation (colourAction r (e ∘ q ∘ rightLabel n r)) :=
  partOfFac (actBeside r (e ∘ q ∘ leftLabel n r)) (colourAction r (e ∘ q ∘ rightLabel n r)) (𝟙 _)
    ((congrArg (actBeside r (e ∘ q ∘ leftLabel n r) ≫ ·) (Category.comp_id _)).trans
      (actBeside_comp q hq e))

/-- **The first colour acts**, beside the second one. -/
def keptOfPair : jointAction (pairJoin.{u} q hq) e ⟶
    mapOperation (actBeside r (e ∘ q ∘ leftLabel n r)) :=
  partOfFac (𝟙 _) (actBeside r (e ∘ q ∘ leftLabel n r)) (colourAction r (e ∘ q ∘ rightLabel n r))
    ((Category.id_comp _).trans (actBeside_comp q hq e))

end Turn

end SatakeTheory.MainEquivalence

end
