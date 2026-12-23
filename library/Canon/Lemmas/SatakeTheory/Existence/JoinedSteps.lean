import Canon.Lemmas.SatakeTheory.Existence.Joins.Positions
import Canon.Lemmas.SatakeTheory.Existence.MergeSteps
import Canon.Lemmas.SatakeTheory.Existence.SeparateTuples

/-!
# Joins of steps, followed by actions

A map that orders no steps, from a tuple whose steps have one label each to one colour with separate
labels, joins its steps first; what follows has one Hecke input, on which the base inputs act.

## Main results

* `SatakeTheory.exists_unary_comp_joinLabels`: maps that forget the base inputs.
* `SatakeTheory.exists_join_comp`: all such maps.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {U Z : FactorisationOperad.{w}} {q : ℕ}

/-- One step of a family of restrictions. -/
theorem IsUnaryMap.comp_stepAt {s : U ⟶ steps q} (hs : IsUnaryMap s) {a : Fin U.index.card}
    (ha : IsSingleStep U a) {b : Fin q} (h : s.index a = some b) :
    s ≫ stepAt (U := steps q) b ⟨rfl, rfl⟩ = stepAt a ha := by
  refine Hom.ext_of (funext fun x => Option.ext fun c => ?_)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun c j x y => iff_of_false
      ((hs.isOrderless.comp (isUnaryMap_stepsAt _ _).isOrderless) _ _ _ _) id
  refine Iff.trans ⟨fun hx => ?_, fun hx => ?_⟩ positionAt_eq_some_iff.symm
  · obtain ⟨d, hd, hc⟩ := exists_of_comp_eq_some hx
    obtain rfl : b = d := positionAt_eq_some_iff.1 hc
    exact (hs.existsUnique b).unique h hd
  · obtain rfl : a = x := hx
    exact comp_eq_some h (positionAt_eq_some_iff.2 rfl)

/-- A map that orders no steps and forgets the base inputs joins some of its steps. -/
theorem exists_unary_comp_joinLabels (hU : HasSingleSteps U) (hZ : IsSeparate Z) (f : U ⟶ Z)
    (hf : IsOrderless f) (hb : ∀ a b, f.index a = some b → (U.colour a).isHecke = true) :
    ∃ s : U ⟶ steps (labelCount Z), IsUnaryMap s ∧ s ≫ joinLabels Z = f := by
  classical
  let A : Finset (Fin U.index.card) := Finset.univ.filter fun a => f.index a ≠ none
  let g : Fin A.card ↪ Fin U.index.card := (A.orderEmbOfFin rfl).toEmbedding
  have hg' : ∀ i, f.index (g i) ≠ none := fun i =>
    (Finset.mem_filter.1 (A.orderEmbOfFin_mem rfl i)).2
  have hg : ∀ i, IsSingleStep U (g i) := fun i => by
    obtain ⟨b, h⟩ := Option.ne_none_iff_exists'.1 (hg' i)
    exact ⟨hb _ b h, hU _ (hb _ b h)⟩
  obtain ⟨t, ht, -, htb⟩ := exists_stepsAt_comp hg f fun a b h => by
    have : a ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [A.range_orderEmbOfFin rfl]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ a, by rw [h]; exact Option.some_ne_none b⟩
    exact this
  refine ⟨stepsAt g hg ≫ toLabels t hZ, (isUnaryMap_stepsAt g hg).comp
    ⟨fun (b : Fin (labelCount Z)) => ?_, fun _ _ _ _ => ⟨(0 : Fin 1),
      Subsingleton.elim (α := Fin 1) _ _⟩, fun _ _ _ => rfl⟩,
    by rw [Category.assoc, toLabels_comp, ht]⟩
  obtain ⟨i, hi⟩ := exists_output (toLabels t hZ) b
  refine ⟨i, hi, fun j hj => ?_⟩
  have key : ∀ {i j}, ¬ Precedes (toLabels t hZ) i j := fun {i j} ⟨_, b, _, l, _, h⟩ =>
    hf _ _ _ _ ((htb b l i j).1 h)
  by_contra hne
  exact (precedes_or hj hi hne).elim key key

/-- A tuple with its steps given up and a new colour in front. -/
abbrev withColour (U : FactorisationOperad.{w}) (c : FactorisationColour.{w}) :
    FactorisationOperad.{w} where
  index := FinPtd.of (U.index.card + 1)
  colour := (Fin.cons c fun a => if (U.colour a).isHecke = true then
    FactorisationColour.whole 0 false else U.colour a :
      Fin (U.index.card + 1) → FactorisationColour.{w})

/-- The base colours stay. -/
theorem withColour_succ {c : FactorisationColour.{w}} {a : Fin U.index.card}
    (ha : (U.colour a).isHecke = false) : (withColour U c).colour a.succ = U.colour a :=
  if_neg (by rw [ha]; decide)

/-- The only step is the new one. -/
theorem eq_zero_of_isHecke_withColour {c : FactorisationColour.{w}} {b : Fin (U.index.card + 1)}
    (hb : ((withColour U c).colour b).isHecke = true) : b = 0 := by
  induction b using Fin.cases with
  | zero => rfl
  | succ a =>
    by_cases ha : (U.colour a).isHecke = true
    · exact absurd (hb.symm.trans (congrArg FactorisationColour.isHecke (if_pos ha))) (by decide)
    · rw [withColour_succ (by simpa using ha)] at hb
      exact absurd hb ha

/-- A label of a colour, as one of itself. -/
theorem relabel_self {m : ℕ} (i : Fin (m + 1)) : (relabel i : Fin (m + 1)) = i :=
  Fin.ext (by simp [relabel])

section

variable (f : U ⟶ Z) {c : Fin Z.index.card} (hk : (Z.colour c).isHecke = true)
  (hZ : IsSeparateAt Z c) (hU : HasSingleSteps U) (hf : IsOrderless f)

/-- Positions go to the new one when they carry steps. -/
def joinedIndex (a : Fin U.index.card) : Option (Fin (U.index.card + 1)) :=
  if (U.colour a).isHecke = true then (f.index a).map fun _ => 0 else some a.succ

/-- A position that goes to one of the old ones carries a base colour. -/
theorem eq_of_joinedIndex_succ {a b : Fin U.index.card} (h : joinedIndex f a = some b.succ) :
    a = b ∧ (U.colour a).isHecke = false := by
  rw [joinedIndex] at h
  split_ifs at h with ha
  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h
    exact absurd h (Fin.succ_ne_zero b).symm
  · exact ⟨Fin.succ_injective _ (Option.some_injective _ h), by simpa using ha⟩

include hZ in
/-- A position that goes to the new one carries a step that is not forgotten. -/
theorem eq_of_joinedIndex_zero {a : Fin U.index.card} (h : joinedIndex f a = some 0) :
    (U.colour a).isHecke = true ∧ f.index a = some c := by
  rw [joinedIndex] at h
  split_ifs at h with ha
  · obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 h
    exact ⟨ha, hb.trans (congrArg some (hZ.1 b))⟩
  · exact absurd (Option.some_injective _ h) (Fin.succ_ne_zero a)

/-- Steps that are not forgotten go to the new position. -/
theorem joinedIndex_of_isHecke {a : Fin U.index.card} (ha : (U.colour a).isHecke = true)
    (h : f.index a = some c) : joinedIndex f a = some 0 := by
  rw [joinedIndex, if_pos ha, h]
  rfl

/-- Base positions stay. -/
theorem joinedIndex_of_not_isHecke {a : Fin U.index.card} (ha : (U.colour a).isHecke = false) :
    joinedIndex f a = some a.succ :=
  if_neg (by rw [ha]; decide)

/-- The labels at the new position are those of the target. -/
def joinedLabel (a : Fin U.index.card) (b : Fin (U.index.card + 1)) :
    joinedIndex f a = some b → (U.colour a).Label →
      ((withColour U (Z.colour c)).colour b).Label :=
  Fin.cases (motive := fun b => joinedIndex f a = some b → (U.colour a).Label →
      ((withColour U (Z.colour c)).colour b).Label)
    (fun h i => f.label a c (eq_of_joinedIndex_zero f hZ h).2 i) (fun _ _ i => relabel i) b

/-- The steps are joined at the new position. -/
def joinInto : U ⟶ withColour U (Z.colour c) :=
  rankedMap (joinedIndex f) (joinedLabel f hZ)
    (fun a b h i i' hi => by
      induction b using Fin.cases with
      | zero =>
        have := (show IsSingleStep U a from ⟨(eq_of_joinedIndex_zero f hZ h).1,
          hU a (eq_of_joinedIndex_zero f hZ h).1⟩).subsingleton
        rw [Subsingleton.elim i i']
      | succ b =>
        obtain ⟨rfl, ha⟩ := eq_of_joinedIndex_succ f h
        exact (cluster_relabel (withColour_succ ha).symm).1 hi)
    (fun a b h hb => by
      induction b using Fin.cases with
      | zero => exact absurd (hk.symm.trans hb) (by decide)
      | succ b => exact (eq_of_joinedIndex_succ f h).2)
    (fun b hb => by
      obtain rfl := eq_zero_of_isHecke_withColour hb
      intro j
      obtain ⟨a, h, i, ha, hi⟩ := f.exists_eq_label c hk j
      exact ⟨a, joinedIndex_of_isHecke f ha h, i, ha, hi⟩)
    (fun a => a.1) fun _ _ _ _ _ _ _ h => Fin.ext h

variable (c) in
/-- The new position and the base positions go where they went. -/
def actIndex (b : Fin (U.index.card + 1)) : Option (Fin Z.index.card) :=
  Fin.cases (some c) (fun a => if (U.colour a).isHecke = true then none else f.index a) b

/-- An old position that is not forgotten carries a base colour. -/
theorem eq_of_actIndex_succ {a : Fin U.index.card} {d : Fin Z.index.card}
    (h : actIndex f c a.succ = some d) : (U.colour a).isHecke = false ∧ f.index a = some d := by
  change (if (U.colour a).isHecke = true then none else f.index a) = some d at h
  split_ifs at h with ha
  exact ⟨by simpa using ha, h⟩

/-- The labels go where they went. -/
def actLabel (b : Fin (U.index.card + 1)) (d : Fin Z.index.card) :
    actIndex f c b = some d → ((withColour U (Z.colour c)).colour b).Label → (Z.colour d).Label :=
  Fin.cases (motive := fun b => actIndex f c b = some d →
      ((withColour U (Z.colour c)).colour b).Label → (Z.colour d).Label)
    (fun _ i => relabel i) (fun a h i => f.label a d (eq_of_actIndex_succ f h).2 (relabel i)) b

/-- The base inputs act on the joined steps. -/
def actOn : withColour U (Z.colour c) ⟶ Z :=
  rankedMap (actIndex f c) (actLabel f)
    (fun b d h i i' hi => by
      induction b using Fin.cases with
      | zero => exact (cluster_relabel (congrArg Z.colour (Option.some_injective _ h))).1 hi
      | succ a =>
        obtain ⟨ha, h'⟩ := eq_of_actIndex_succ f h
        exact (cluster_relabel (withColour_succ ha)).1 (f.reflects a d h' _ _ hi))
    (fun b d h hd => by
      induction b using Fin.cases with
      | zero => exact absurd (hk.symm.trans (hZ.1 d ▸ hd)) (by decide)
      | succ a =>
        obtain ⟨ha, h'⟩ := eq_of_actIndex_succ f h
        exact (congrArg FactorisationColour.isHecke (withColour_succ ha)).trans ha)
    (fun d hd j => by
      obtain rfl := hZ.1 d
      exact ⟨(0 : Fin (U.index.card + 1)), rfl, j, hk, relabel_self j⟩)
    (fun b => b.1) fun _ _ _ _ _ _ _ h => Fin.ext h

/-- The steps are joined in no order. -/
theorem isOrderless_joinInto (hf : IsOrderless f) : IsOrderless (joinInto f hk hZ hU) := by
  rintro b i a a' ⟨ha, ha', hlt⟩
  obtain rfl : b = 0 := by
    obtain ⟨h, -⟩ := ha.2
    induction b using Fin.cases with
    | zero => rfl
    | succ b => exact absurd (ha.1.symm.trans (eq_of_joinedIndex_succ f h).2) (by decide)
  have key : ∀ {x}, Meets (Y := withColour U (Z.colour c)) (joinedIndex f) (joinedLabel f hZ)
      (0 : Fin (U.index.card + 1)) i x → Meets f.index f.label c i x := fun ⟨hx, h, l, hl⟩ =>
    ⟨hx, (eq_of_joinedIndex_zero f hZ h).2, l, hl⟩
  exact ((f.before_total c i a a' (key ha) (key ha') fun e => lt_irrefl _ (e ▸ hlt)).elim
    (hf _ _ _ _) (hf _ _ _ _)).elim

/-- A map that orders no steps joins them first. -/
theorem joinInto_actOn (hf : IsOrderless f) : joinInto f hk hZ hU ≫ actOn f hk hZ = f := by
  refine hom_ext_of_before (funext fun a => ?_) (fun a d h h' i => ?_) fun d j a a' h => ?_
  · change (joinedIndex f a).bind (actIndex f c) = f.index a
    by_cases ha : (U.colour a).isHecke = true
    · rcases h : f.index a with _ | d
      · rw [joinedIndex, if_pos ha, h]
        rfl
      · obtain rfl := hZ.1 d
        rw [joinedIndex_of_isHecke f ha h]
        rfl
    · rw [joinedIndex_of_not_isHecke f (by simpa using ha)]
      exact if_neg ha
  · obtain ⟨b, hb, hd⟩ := exists_of_comp_eq_some h
    refine (Hom.comp_label (joinInto f hk hZ hU) (actOn f hk hZ) hb hd i).trans ?_
    induction b using Fin.cases with
    | zero =>
      obtain rfl := hZ.1 d
      exact relabel_self _
    | succ b =>
      obtain ⟨rfl, ha⟩ := eq_of_joinedIndex_succ f hb
      exact congrArg (f.label a d h') (relabel_relabel
        (congrArg FactorisationColour.size (withColour_succ ha)).symm i)
  · obtain ⟨-, -, ⟨_, -, _, -, -, -, h⟩ | ⟨b, b', -, -, hb, hb', hlt⟩⟩ := h
    · exact (isOrderless_joinInto f hk hZ hU hf _ _ _ _ h).elim
    · rw [eq_zero_of_isHecke_withColour hb.1, eq_zero_of_isHecke_withColour hb'.1] at hlt
      exact (lt_irrefl _ hlt).elim

end

/-- A map has at most one Hecke input. -/
def HasOneStep (f : U ⟶ Z) : Prop :=
  ∀ a a' b b', (U.colour a).isHecke = true → (U.colour a').isHecke = true → f.index a = some b →
    f.index a' = some b' → a = a'

/-- Restrictions to strata have one input. -/
theorem IsStratumMap.hasOneStep {f : U ⟶ Z} (hf : IsStratumMap f) : HasOneStep f := by
  intro a a' b b' _ _ h h'
  obtain ⟨c, hc⟩ := hf.isSeparateAt
  exact (hf.existsUnique c).unique (hc.1 b ▸ h) (hc.1 b' ▸ h')

/-- Maps to a base colour have no Hecke inputs. -/
theorem hasOneStep_of_not_isHecke (f : U ⟶ Z) (h : ∀ b, (Z.colour b).isHecke = false) :
    HasOneStep f := fun a _ b _ ha _ hb _ =>
  absurd (ha.symm.trans (f.isHecke_eq_false a b hb (h b))) (by decide)

/-- **A map that orders no steps** joins them first, at one position of a tuple whose other
positions carry base colours; what follows has one Hecke input. -/
theorem exists_join_comp (hU : HasSingleSteps U) (f : U ⟶ Z) (hf : IsOrderless f)
    {c : Fin Z.index.card} (hZ : IsSeparateAt Z c) (hk : (Z.colour c).isHecke = true) :
    ∃ (V : FactorisationOperad.{w}) (u : U ⟶ V) (v : V ⟶ Z), u ≫ v = f ∧ HasOneStep v ∧
      ∀ {W : FactorisationOperad.{w}} (g : V ⟶ W), IsStratumMap g → HasOneStep (u ≫ g) ∨
        ∃ (d : FactorisationColour.{w}) (s : U ⟶ steps (labelCount (single d))) (t : single d ⟶ W),
          d.isHecke = true ∧ d.cluster = ⊥ ∧ IsUnaryMap s ∧ IsStratumMap t ∧
            s ≫ joinLabels (single d) ≫ t = u ≫ g := by
  refine ⟨_, joinInto f hk hZ hU, actOn f hk hZ, joinInto_actOn f hk hZ hU hf,
    fun a a' _ _ ha ha' _ _ => (eq_zero_of_isHecke_withColour ha).trans
      (eq_zero_of_isHecke_withColour ha').symm, fun {W} g hg => ?_⟩
  obtain ⟨e, he⟩ := hg.isSeparateAt
  obtain ⟨b, hb, hbu⟩ := hg.existsUnique e
  by_cases hkb : ((withColour U (Z.colour c)).colour b).isHecke = true
  · obtain rfl := eq_zero_of_isHecke_withColour hkb
    let V := withColour U (Z.colour c)
    let z : Fin V.index.card := (0 : Fin (U.index.card + 1))
    have hz : (V.colour z).cluster = ⊥ := hZ.2
    obtain ⟨s, hs, hsp⟩ := exists_unary_comp_joinLabels hU
      (fun _ => hz : IsSeparate (single (V.colour z))) (joinInto f hk hZ hU ≫ positionMap V z)
      ((isOrderless_joinInto f hk hZ hU hf).comp fun _ _ _ _ h => h) fun a d h => by
        obtain ⟨x, hx, hd⟩ := exists_of_comp_eq_some h
        obtain rfl := eq_of_positionIndex hd
        exact (eq_of_joinedIndex_zero f hZ hx).1
    have h0 : ∀ a d, g.index a = some d → a = z := fun a d h =>
      hbu a (h.trans (congrArg some (he.1 d)))
    refine Or.inr ⟨V.colour z, s, ofPosition g h0, hk, hz, hs, ?_, ?_⟩
    · refine ⟨⟨fun d => ⟨(0 : Fin 1), ?_, fun _ _ => Subsingleton.elim (α := Fin 1) _ _⟩,
        fun _ d h => hg.surjective z d h, fun _ d h => hg.isHecke_eq z d h⟩, e, he⟩
      exact hb.trans (congrArg some (he.1 d).symm)
    · rw [← Category.assoc, hsp, Category.assoc, positionMap_comp_ofPosition]
  · refine Or.inl (hasOneStep_of_not_isHecke _ fun d => ?_)
    rw [he.1 d, hg.isHecke_eq b e hb]
    simpa using hkb

end SatakeTheory
