import Canon.Lemmas.SatakeTheory.Existence.OneLabelFunctor
import Canon.Lemmas.SatakeTheory.Existence.StratumMaps

/-!
# Merging two steps with one label

A map from a tuple whose steps have one label each, to one colour with separate labels, orders the
steps over each label.  If it orders any at all, it merges two neighbours first, by convolution, and
what follows has one step less.

## Main definitions and results

* `SatakeTheory.IsOrderless`: maps that order no steps.
* `SatakeTheory.IsSingleStep`, `SatakeTheory.HasSingleSteps`: steps with one label.
* `SatakeTheory.stepsAt`, `SatakeTheory.exists_stepsAt_comp`: the steps at some positions alone, and
  maps that see only these.
* `SatakeTheory.mergeStep`: two steps are merged, the second position is given up.
* `SatakeTheory.mergeStep_stepAt`: the merged step is a convolution.
* `SatakeTheory.exists_mergeStep_comp`: a map that orders two neighbours merges them first.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {U V Z : FactorisationOperad.{w}} {q : ℕ}

/-- A map orders no steps: at most one meets each cluster of the target. -/
def IsOrderless (f : U ⟶ Z) : Prop :=
  ∀ b j a a', ¬ f.before b j a a'

/-- Maps that order no steps compose. -/
theorem IsOrderless.comp {f : U ⟶ V} {g : V ⟶ Z} (hf : IsOrderless f) (hg : IsOrderless g) :
    IsOrderless (f ≫ g) := by
  rintro b j a a' ⟨-, -, ⟨_, _, _, -, -, -, h⟩ | ⟨_, _, -, -, h⟩⟩
  exacts [hf _ _ _ _ h, hg _ _ _ _ h]

/-- A family of restrictions orders no steps. -/
theorem IsUnaryMap.isOrderless {f : U ⟶ Z} (hf : IsUnaryMap f) : IsOrderless f := by
  intro b j a a' h
  obtain ⟨ha, ha'⟩ := f.meets_of_before b j a a' h
  exact f.before_irrefl b j a ((hf.existsUnique b).unique ha'.2.choose ha.2.choose ▸ h)

/-! ### Steps with one label -/

/-- A position carries a step with one label. -/
def IsSingleStep (U : FactorisationOperad.{w}) (a : Fin U.index.card) : Prop :=
  (U.colour a).isHecke = true ∧ (U.colour a).size = 0

/-- The steps of a tuple have one label each. -/
def HasSingleSteps (U : FactorisationOperad.{w}) : Prop :=
  ∀ a, (U.colour a).isHecke = true → (U.colour a).size = 0

/-- A step with one label has one label. -/
theorem IsSingleStep.subsingleton {a : Fin U.index.card} (ha : IsSingleStep U a) :
    Subsingleton (U.colour a).Label :=
  Fin.subsingleton_iff_le_one.2 (by rw [ha.2])

/-- The number of a position among some positions. -/
def positionAt {n : ℕ} (g : Fin q ↪ Fin n) (a : Fin n) : Option (Fin q) :=
  open Classical in if h : ∃ b, g b = a then some h.choose else none

/-- The number of a position is that of the place where it stands. -/
theorem positionAt_eq_some_iff {n : ℕ} {g : Fin q ↪ Fin n} {a : Fin n} {b : Fin q} :
    positionAt g a = some b ↔ g b = a := by
  unfold positionAt
  split_ifs with h
  · exact ⟨fun hb => Option.some_injective _ hb ▸ h.choose_spec,
      fun hb => congrArg some (g.injective (h.choose_spec.trans hb.symm))⟩
  · exact iff_of_false id fun hb => h ⟨b, hb⟩

/-- The steps at some positions alone. -/
def stepsAt (g : Fin q ↪ Fin U.index.card) (hg : ∀ b, IsSingleStep U (g b)) : U ⟶ steps q where
  index := positionAt g
  label _ _ _ _ := 0
  reflects a b h i i' _ := by
    obtain rfl := positionAt_eq_some_iff.1 h
    have := (hg b).subsingleton
    rw [Subsingleton.elim i i']
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨g b, positionAt_eq_some_iff.2 rfl, 0, (hg b).1,
    Subsingleton.elim (α := Fin 1) _ _⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b _ a a' h h' hne := absurd ((positionAt_eq_some_iff.1 h.2.choose).symm.trans
    (positionAt_eq_some_iff.1 h'.2.choose)) hne

/-- Restriction to some steps is a family of restrictions. -/
theorem isUnaryMap_stepsAt (g : Fin q ↪ Fin U.index.card) (hg : ∀ b, IsSingleStep U (g b)) :
    IsUnaryMap (stepsAt g hg) where
  existsUnique b :=
    ⟨g b, positionAt_eq_some_iff.2 rfl, fun _ h => (positionAt_eq_some_iff.1 h).symm⟩
  surjective _ _ _ _ := ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  isHecke_eq a b h := by
    obtain rfl := positionAt_eq_some_iff.1 h
    exact (hg b).1.symm

/-- The step at one position alone. -/
abbrev stepAt (a : Fin U.index.card) (ha : IsSingleStep U a) : U ⟶ steps 1 :=
  stepsAt ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩ fun _ => ha

/-- A map that forgets all other positions factors through the steps at some positions. -/
theorem exists_stepsAt_comp {g : Fin q ↪ Fin U.index.card} (hg : ∀ b, IsSingleStep U (g b))
    (f : U ⟶ Z) (hf : ∀ a c, f.index a = some c → ∃ b, g b = a) :
    ∃ t : steps.{w} q ⟶ Z, stepsAt g hg ≫ t = f ∧ (∀ b, t.index b = f.index (g b)) ∧
      ∀ c j b b', t.before c j b b' ↔ f.before c j (g b) (g b') := by
  have := fun b => (hg b).subsingleton
  have hm : ∀ {c j b}, Meets (X := steps q) (fun b => f.index (g b))
      (fun b c h _ => f.label (g b) c h 0) c j b ↔ Meets f.index f.label c j (g b) :=
    fun {c j b} => ⟨fun ⟨_, h, _, hi⟩ => ⟨(hg b).1, h, 0, hi⟩, fun ⟨_, h, i, hi⟩ =>
      ⟨rfl, h, 0, by obtain rfl := Subsingleton.elim i 0; exact hi⟩⟩
  let t : steps.{w} q ⟶ Z :=
    { index := fun b => f.index (g b)
      label := fun b c h _ => f.label (g b) c h 0
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun b c h hk =>
        absurd ((hg b).1.symm.trans (f.isHecke_eq_false (g b) c h hk)) (by decide)
      exists_eq_label := fun c hk j => by
        obtain ⟨a, h, i, hka, rfl⟩ := f.exists_eq_label c hk j
        obtain ⟨b, rfl⟩ := hf a c h
        exact ⟨b, h, 0, rfl, congrArg _ (Subsingleton.elim _ _)⟩
      before := fun c j b b' => f.before c j (g b) (g b')
      before_congr := fun c j j' h => by rw [f.before_congr c j j' h]
      meets_of_before := fun c j b b' h =>
        ⟨hm.2 (f.meets_of_before c j _ _ h).1, hm.2 (f.meets_of_before c j _ _ h).2⟩
      acyclic := fun b h => f.acyclic (g b) (h.lift g fun _ _ h => h)
      before_trans := fun c j _ _ _ => f.before_trans c j _ _ _
      before_total := fun c j b b' h h' hne =>
        f.before_total c j _ _ (hm.1 h) (hm.1 h') fun h => hne (g.injective h) }
  refine ⟨t, Hom.ext_of (funext fun a => ?_) (fun a c h h' i => ?_) fun c j a a' => ?_,
    fun _ => rfl, fun _ _ _ _ => Iff.rfl⟩
  · refine Option.ext fun c => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some h
      exact positionAt_eq_some_iff.1 hb ▸ hc
    · obtain ⟨b, rfl⟩ := hf a c h
      exact comp_eq_some (positionAt_eq_some_iff.2 rfl) h
  · obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some h
    refine (Hom.comp_label (stepsAt g hg) t hb hc i).trans ?_
    obtain rfl := positionAt_eq_some_iff.1 hb
    exact congrArg (f.label (g b) c h') (Subsingleton.elim _ _)
  · constructor
    · rintro ⟨-, -, ⟨_, _, _, _, _, _, h⟩ | ⟨b, b', hb, hb', h⟩⟩
      · exact h.elim
      · rwa [← positionAt_eq_some_iff.1 hb, ← positionAt_eq_some_iff.1 hb']
    · intro h
      have ha := f.meets_of_before c j a a' h
      obtain ⟨b, rfl⟩ := hf a c ha.1.2.choose
      obtain ⟨b', rfl⟩ := hf a' c ha.2.2.choose
      have key : ∀ b, Meets f.index f.label c j (g b) →
          Meets ((stepsAt g hg).index ≫ t.index) (compLabel (stepsAt g hg) t) c j (g b) :=
        fun b ⟨hk, hb, i, hi⟩ => (meets_comp_iff (stepsAt g hg) t).2
          ⟨hk, b, positionAt_eq_some_iff.2 rfl, hb, i, Subsingleton.elim i 0 ▸ hi⟩
      exact ⟨key b ha.1, key b' ha.2, Or.inr ⟨b, b', positionAt_eq_some_iff.2 rfl,
        positionAt_eq_some_iff.2 rfl, h⟩⟩

/-- What follows one step in a restriction to a stratum is one. -/
theorem IsStratumMap.of_stepsAt_comp {g : Fin 1 ↪ Fin U.index.card}
    {hg : ∀ b, IsSingleStep U (g b)} {t : steps.{w} 1 ⟶ Z} (h : IsStratumMap (stepsAt g hg ≫ t)) :
    IsStratumMap t where
  isSeparateAt := h.isSeparateAt
  existsUnique c := by
    obtain ⟨a, ha, -⟩ := h.existsUnique c
    obtain ⟨b, -, hb⟩ := exists_of_comp_eq_some ha
    exact ⟨b, hb, fun _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
  surjective b c hb j := by
    have hgb : (stepsAt g hg).index (g b) = some b := positionAt_eq_some_iff.2 rfl
    obtain ⟨i, rfl⟩ := h.surjective (g b) c (comp_eq_some hgb hb) j
    exact ⟨_, (Hom.comp_label (stepsAt g hg) t hgb hb i).symm⟩
  isHecke_eq b c hb := by
    have hgb : (stepsAt g hg).index (g b) = some b := positionAt_eq_some_iff.2 rfl
    exact (h.isHecke_eq (g b) c (comp_eq_some hgb hb)).trans (hg b).1

/-! ### Merging two steps -/

/-- A label of one colour as one of another. -/
def relabel {m n : ℕ} (i : Fin (m + 1)) : Fin (n + 1) := Fin.ofNat (n + 1) i.1

/-- Going to a colour with as many labels and back changes nothing. -/
theorem relabel_relabel {m n : ℕ} (h : m = n) (i : Fin (m + 1)) :
    relabel (relabel i : Fin (n + 1)) = i := by
  subst h
  exact Fin.ext (by simp [relabel])

/-- Equal colours have the same clusters. -/
theorem cluster_relabel {c d : FactorisationColour.{w}} (h : c = d) {i i' : c.Label} :
    d.cluster (relabel i) (relabel i') ↔ c.cluster i i' := by
  subst h
  have : ∀ i : c.Label, (relabel i : c.Label) = i := fun i => Fin.ext (by simp [relabel])
  rw [this, this]

/-- A tuple with the step at one position given up: the position carries a base colour. -/
abbrev dropStep (U : FactorisationOperad.{w}) (a : Fin U.index.card) : FactorisationOperad.{w} where
  index := U.index
  colour b := if b = a then FactorisationColour.whole 0 false else U.colour b

/-- The other positions keep their colours. -/
theorem dropStep_colour {a b : Fin U.index.card} (h : b ≠ a) :
    (dropStep U a).colour b = U.colour b :=
  if_neg h

/-- The steps that remain are at other positions. -/
theorem ne_of_isHecke_dropStep {a b : Fin U.index.card}
    (h : ((dropStep U a).colour b).isHecke = true) : b ≠ a := fun e =>
  absurd (h.symm.trans (congrArg FactorisationColour.isHecke (if_pos e))) (by decide)

/-- The other steps remain. -/
theorem IsSingleStep.drop {a b : Fin U.index.card} (hb : IsSingleStep U b) (h : b ≠ a) :
    IsSingleStep (dropStep U a) b := by
  rwa [IsSingleStep, dropStep_colour h]

/-- The position of the merged step is that of the first. -/
theorem eq_or_of_ite {a' a x b : Fin q} (h : some (if x = a then a' else x) = some b) :
    x = b ∧ x ≠ a ∨ x = a ∧ b = a' := by
  split_ifs at h with hx
  · exact Or.inr ⟨hx, (Option.some_injective _ h).symm⟩
  · exact Or.inl ⟨Option.some_injective _ h, hx⟩

/-- Two steps with one label are merged into the first. -/
def mergeStep {a' a : Fin U.index.card} (ha' : IsSingleStep U a') (ha : IsSingleStep U a)
    (hne : a' ≠ a) : U ⟶ dropStep U a where
  index := fun x => some (if x = a then a' else x)
  label _ _ _ i := relabel i
  reflects x b hb i i' hi := by
    obtain ⟨rfl, hx⟩ | ⟨rfl, -⟩ := eq_or_of_ite hb
    · exact (cluster_relabel (dropStep_colour hx).symm).1 hi
    · have := ha.subsingleton
      rw [Subsingleton.elim i i']
  isHecke_eq_false x b hb hk := by
    obtain ⟨rfl, hx⟩ | ⟨rfl, rfl⟩ := eq_or_of_ite hb
    · rwa [dropStep_colour hx] at hk
    · rw [dropStep_colour (U := U) hne, ha'.1] at hk
      cases hk
  exists_eq_label b hk l := by
    have hb := ne_of_isHecke_dropStep hk
    exact ⟨b, congrArg some (if_neg hb), relabel l, by rwa [dropStep_colour (U := U) hb] at hk,
      relabel_relabel (by rw [dropStep_colour (U := U) hb]) l⟩
  before b _ x y := b = a' ∧ x = a' ∧ y = a
  before_congr _ _ _ _ := rfl
  meets_of_before := by
    rintro b l x y ⟨rfl, rfl, rfl⟩
    have := (ha'.drop hne).subsingleton
    have key : ∀ l', ((dropStep U y).colour x).cluster l' l := fun l' => by
      rw [Subsingleton.elim l' l]
    exact ⟨⟨ha'.1, congrArg some (if_neg hne), 0, key _⟩, ha.1, congrArg some (if_pos rfl), 0,
      key _⟩
  acyclic x hx := by
    obtain ⟨y, ⟨_, _, _, rfl, _⟩, h⟩ := Relation.TransGen.head'_iff.1 hx
    obtain ⟨z, _, ⟨_, _, _, _, h⟩⟩ := Relation.TransGen.tail'_iff.1 hx
    exact hne h
  before_trans := by
    rintro b l x y z ⟨rfl, rfl, h₁⟩ ⟨-, h₂, -⟩
    exact absurd (h₂.symm.trans h₁) hne
  before_total := by
    rintro b l x y ⟨-, hx, -⟩ ⟨-, hy, -⟩ hxy
    obtain ⟨rfl, hx⟩ | ⟨rfl, rfl⟩ := eq_or_of_ite hx <;>
      obtain ⟨rfl, hy⟩ | ⟨rfl, h⟩ := eq_or_of_ite hy
    · exact absurd rfl hxy
    · exact Or.inl ⟨h, h, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hxy

section

variable {a' a : Fin U.index.card} (ha' : IsSingleStep U a') (ha : IsSingleStep U a) (hne : a' ≠ a)

/-- The other positions stay. -/
theorem mergeStep_index_of_ne {x : Fin U.index.card} (hx : x ≠ a) :
    (mergeStep ha' ha hne).index x = some x :=
  congrArg some (if_neg hx)

/-- The second of the two steps goes to the first. -/
theorem mergeStep_index_self : (mergeStep ha' ha hne).index a = some a' :=
  congrArg some (if_pos rfl)

variable {ha' ha hne} in
/-- The merged step forgotten, no steps are ordered. -/
theorem IsOrderless.mergeStep_comp {s : dropStep U a ⟶ Z} (hs : IsOrderless s)
    (h : s.index a' = none) : IsOrderless (mergeStep ha' ha hne ≫ s) := by
  rintro b j x y ⟨-, -, ⟨_, hd, _, -, -, -, rfl, -⟩ | ⟨_, _, -, -, h⟩⟩
  exacts [Option.some_ne_none _ (hd.symm.trans h), hs _ _ _ _ h]

variable {ha' ha} in
/-- Two positions in this order. -/
def pairAt (hne : a' ≠ a) : Fin 2 ↪ Fin U.index.card :=
  ⟨![a', a], fun b b' hb => by
    fin_cases b <;> fin_cases b' <;>
      first | rfl | exact absurd hb hne | exact absurd hb.symm hne⟩

variable {hne} in
include ha' ha in
/-- Both positions carry a step with one label. -/
theorem isSingleStep_pairAt (b : Fin 2) : IsSingleStep U (pairAt hne b) := by
  fin_cases b
  exacts [ha', ha]

/-- **The merged step is the convolution of the two.** -/
theorem mergeStep_stepAt :
    mergeStep ha' ha hne ≫ stepAt (U := dropStep U a) a' (ha'.drop hne) =
      stepsAt (pairAt hne) (isSingleStep_pairAt ha' ha) ≫ convolveSteps 1 := by
  let s : U ⟶ steps 1 := mergeStep ha' ha hne ≫ stepAt (U := dropStep U a) a' (ha'.drop hne)
  have h₀ := mergeStep_index_of_ne ha' ha hne hne
  have h₁ := mergeStep_index_self ha' ha hne
  have hs : (stepAt (U := dropStep U a) a' (ha'.drop hne)).index a' = some 0 :=
    positionAt_eq_some_iff.2 rfl
  have hb : ∀ b, (mergeStep ha' ha hne).index (pairAt hne b) = some a' := fun b => by
    fin_cases b
    exacts [h₀, h₁]
  have hm : ∀ b c j, Meets s.index s.label c j (pairAt hne b) := fun b c j =>
    (meets_comp_iff _ _).2 ⟨(isSingleStep_pairAt ha' ha b).1, a', hb b,
      hs.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), 0, trivial⟩
  obtain ⟨t, ht, hti, htb⟩ := exists_stepsAt_comp (isSingleStep_pairAt ha' ha (hne := hne)) s
    fun x c hx => by
      obtain ⟨y, hy, hc⟩ := exists_of_comp_eq_some hx
      obtain rfl : a' = y := positionAt_eq_some_iff.1 hc
      obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := eq_or_of_ite hy
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  refine ht.symm.trans (congrArg _ (Hom.ext_of (funext fun b => (hti b).trans
    (comp_eq_some (hb b) hs)) (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
      fun c j b b' => (htb c j b b').trans ?_))
  change Fin 2 at b b'
  constructor
  · rintro ⟨-, -, ⟨_, _, _, -, -, -, rfl, h, h'⟩ | ⟨_, _, -, -, h⟩⟩
    · obtain rfl : b = 0 := (pairAt hne).injective h
      obtain rfl : b' = 1 := (pairAt hne).injective h'
      exact ⟨Subsingleton.elim (α := Fin 1) _ _, Subsingleton.elim (α := Fin 1) _ _, by decide⟩
    · exact h.elim
  · rintro ⟨-, -, h⟩
    obtain rfl : b = 0 := by omega
    obtain rfl : b' = 1 := by omega
    exact ⟨hm 0 _ _, hm 1 _ _, Or.inl ⟨a', hs.trans (congrArg some
      (Subsingleton.elim (α := Fin 1) _ _)), 0, h₀, h₁, trivial, rfl, rfl, rfl⟩⟩

/-- A position that is not forgotten. -/
theorem eq_of_ite_none {x : Fin q} {a : Fin q} {n : ℕ} {o : Option (Fin n)} {b : Fin n}
    (h : (if x = a then none else o) = some b) : x ≠ a ∧ o = some b := by
  split_ifs at h with hx
  exact ⟨hx, h⟩

/-- **A map that orders two neighbours merges them first.** -/
theorem exists_mergeStep_comp (h : U ⟶ Z) {c : Fin Z.index.card} (hc : IsSeparateAt Z c)
    {j : (Z.colour c).Label} (hlt : h.before c j a' a)
    (hadj : ∀ x, h.before c j a' x → ¬ h.before c j x a) :
    ∃ g : dropStep U a ⟶ Z, mergeStep ha' ha hne ≫ g = h := by
  have hcl : ∀ {i j}, (Z.colour c).cluster i j ↔ i = j := fun {i j} => by rw [hc.2]; rfl
  obtain ⟨hma', hma⟩ := h.meets_of_before c j a' a hlt
  have hj : ∀ {x l}, Subsingleton (U.colour x).Label → Meets h.index h.label c j x →
      Meets h.index h.label c l x → l = j := by
    rintro x l hx ⟨-, hb, i, hi⟩ ⟨-, hb', i', hi'⟩
    rw [← hcl.1 hi, ← hcl.1 hi', Subsingleton.elim i i']
  have hj' : ∀ {l}, Meets h.index h.label c l a' → l = j := hj ha'.subsingleton hma'
  have hj : ∀ {l}, Meets h.index h.label c l a → l = j := hj ha.subsingleton hma
  have hcol : ∀ {x}, x ≠ a → (dropStep U a).colour x = U.colour x := dropStep_colour
  let gi : (dropStep U a).index ⟶ Z.index := fun x => if x = a then none else h.index x
  let gl : ∀ x b, gi x = some b → ((dropStep U a).colour x).Label → (Z.colour b).Label :=
    fun x b hx i => h.label x b (eq_of_ite_none hx).2 (relabel i)
  have hm : ∀ {b l x}, x ≠ a → (Meets gi gl b l x ↔ Meets h.index h.label b l x) := by
    intro b l x hx
    refine and_congr (by rw [hcol hx]) ⟨fun ⟨hb, i, hi⟩ => ⟨(eq_of_ite_none hb).2, _, hi⟩,
      fun ⟨hb, i, hi⟩ => ⟨(if_neg hx).trans hb, relabel i, ?_⟩⟩
    change (Z.colour b).cluster (h.label x b hb (relabel (relabel i))) l
    rwa [relabel_relabel (by rw [hcol hx])]
  have hma₀ : ∀ {b l x}, Meets gi gl b l x → x ≠ a := fun h => (eq_of_ite_none h.2.choose).1
  let g : dropStep U a ⟶ Z :=
    { index := gi
      label := gl
      reflects := fun x b hb i i' hi =>
        (cluster_relabel (hcol (eq_of_ite_none hb).1)).1 (h.reflects x b _ _ _ hi)
      isHecke_eq_false := fun x b hb hk => by
        rw [hcol (eq_of_ite_none hb).1]
        exact h.isHecke_eq_false x b (eq_of_ite_none hb).2 hk
      exists_eq_label := fun b hk l => by
        have key : ∀ x (hx : x ≠ a) (hb : h.index x = some b) i, (U.colour x).isHecke = true →
            h.label x b hb i = l → ∃ (x : Fin U.index.card) (hx : gi x = some b) (i : _),
              ((dropStep U a).colour x).isHecke = true ∧ gl x b hx i = l := by
          rintro x hx hb i hkx rfl
          exact ⟨x, (if_neg hx).trans hb, relabel i, by rwa [hcol hx],
            congrArg (h.label x b hb) (relabel_relabel (by rw [hcol hx]) i)⟩
        obtain ⟨x, hb, i, hkx, hi⟩ := h.exists_eq_label b hk l
        by_cases hx : x = a
        · subst hx
          obtain rfl := hc.1 b
          obtain ⟨hk', hb', i', hi'⟩ := hma'
          exact key a' hne hb' i' hk' ((hcl.1 hi').trans (hj ⟨hkx, hb, i, hcl.2 hi⟩).symm)
        · exact key x hx hb i hkx hi
      before := fun b l x y => x ≠ a ∧ y ≠ a ∧ h.before b l x y
      before_congr := fun b l l' hl => by rw [h.before_congr b l l' hl]
      meets_of_before := fun b l x y ⟨hx, hy, hxy⟩ =>
        ⟨(hm hx).2 (h.meets_of_before b l x y hxy).1, (hm hy).2 (h.meets_of_before b l x y hxy).2⟩
      acyclic := fun x hx => h.acyclic x (hx.lift id fun _ _ ⟨b, l, h⟩ => ⟨b, l, h.2.2⟩)
      before_trans := fun b l x y z h₁ h₂ => ⟨h₁.1, h₂.2.1, h.before_trans b l x y z h₁.2.2 h₂.2.2⟩
      before_total := fun b l x y hx hy hne => by
        have hx' := hma₀ hx
        have hy' := hma₀ hy
        exact (h.before_total b l x y ((hm hx').1 hx) ((hm hy').1 hy) hne).imp
          (fun h => ⟨hx', hy', h⟩) fun h => ⟨hy', hx', h⟩ }
  have hi₀ : ∀ {x}, x ≠ a → (mergeStep ha' ha hne).index x = some x :=
    mergeStep_index_of_ne ha' ha hne
  have hi₁ := mergeStep_index_self ha' ha hne
  have hi : (mergeStep ha' ha hne ≫ g).index = h.index := funext fun x => by
    change (if (if x = a then a' else x) = a then none else h.index (if x = a then a' else x)) = _
    by_cases hx : x = a
    · rw [if_pos hx, if_neg hne, hx]
      exact hma'.2.choose.trans hma.2.choose.symm
    · rw [if_neg hx, if_neg hx]
  have hl : ∀ x b hx hx' i, (mergeStep ha' ha hne ≫ g).label x b hx i = h.label x b hx' i := by
    intro x b hx hx' i
    obtain ⟨y, hy, hb⟩ := exists_of_comp_eq_some hx
    refine (Hom.comp_label (mergeStep ha' ha hne) g hy hb i).trans ?_
    obtain rfl := hc.1 b
    obtain ⟨rfl, hxa⟩ | ⟨rfl, rfl⟩ := eq_or_of_ite hy
    · exact congrArg (h.label x b hx') (relabel_relabel (by rw [hcol hxa]) i)
    · exact (hj' ⟨ha'.1, _, _, hcl.2 rfl⟩).trans (hj ⟨ha.1, hx', i, hcl.2 rfl⟩).symm
  refine ⟨g, Hom.ext_of hi hl fun b l x y => ?_⟩
  obtain rfl := hc.1 b
  constructor
  · rintro ⟨-, -, ⟨d, hd, i, -, -, hl, rfl, rfl, rfl⟩ | ⟨d, d', hx, hy, hda, hda', hdd⟩⟩
    · obtain rfl := hcl.1 hl
      rwa [hj' ⟨ha'.1, _, _, hcl.2 rfl⟩]
    · have hdm := h.meets_of_before b l d d' hdd
      obtain ⟨rfl, -⟩ | ⟨rfl, rfl⟩ := eq_or_of_ite hx <;>
        obtain ⟨rfl, -⟩ | ⟨rfl, rfl⟩ := eq_or_of_ite hy
      · exact hdd
      · obtain rfl := hj' hdm.2
        exact h.before_trans _ _ _ _ _ hdd hlt
      · obtain rfl := hj' hdm.1
        exact (h.before_total b l x y hma hdm.2 (Ne.symm hda')).resolve_right (hadj y hdd)
      · exact (h.before_irrefl _ _ _ hdd).elim
  · intro hxy
    have hxym := h.meets_of_before b l x y hxy
    have hm' : ∀ {x}, Meets h.index h.label b l x →
        Meets (mergeStep ha' ha hne ≫ g).index (mergeStep ha' ha hne ≫ g).label b l x :=
      fun {x} ⟨hk, hb, i, h⟩ => ⟨hk, (congrFun hi x).trans hb, i, (hl x b _ hb i).symm ▸ h⟩
    refine ⟨hm' hxym.1, hm' hxym.2, ?_⟩
    by_cases hx : x = a
    · subst hx
      obtain rfl := hj hxym.1
      have hy : y ≠ x := fun e => h.before_irrefl _ _ _ (e ▸ hxy)
      exact Or.inr ⟨a', y, hi₁, hi₀ hy, hne, hy, h.before_trans _ _ _ _ _ hlt hxy⟩
    by_cases hy : y = a
    · subst hy
      obtain rfl := hj hxym.2
      by_cases hx' : x = a'
      · subst hx'
        obtain ⟨hk, hb, i, hi⟩ := (hm hne).2 hma'
        exact Or.inl ⟨x, hb, i, hi₀ hne, hi₁, hi, rfl, rfl, rfl⟩
      · exact Or.inr ⟨x, a', hi₀ hx, hi₁, hx, hne,
          (h.before_total b l x a' hxym.1 hma' hx').resolve_right fun h => hadj x h hxy⟩
    · exact Or.inr ⟨x, y, hi₀ hx, hi₀ hy, hx, hy, hxy⟩

end

end SatakeTheory
