import Canon.Lemmas.SatakeTheory.Existence.Duals.OperationParts
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Operations

/-!
# Tuples with one more step

A step with one label is added to a tuple of colours.  Two added steps may be convolved, and a step
added to a colour of Hecke kind may be joined to it at one of its labels, after or before it.

## Main definitions and results

* `SatakeTheory.addStep X`: the tuple `X` with one more step.
* `SatakeTheory.attachStep hc j o`: the added step joined at the label `j`.
* `SatakeTheory.convolveAdded X`: the convolution of two added steps.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable (X : FactorisationOperad.{w}) {Y Z : FactorisationOperad.{w}}

/-- The tuple `X` with one more step, at the position `0`. -/
abbrev addStep : FactorisationOperad.{w} where
  index := FinPtd.of (X.index.card + 1)
  colour := Fin.cons oneLabel X.colour

/-- The position of the added step. -/
abbrev newStep : Fin (addStep X).index.card := (0 : Fin (X.index.card + 1))

/-- A position of `X` in the tuple with one more step. -/
abbrev keptStep (b : Fin X.index.card) : Fin (addStep X).index.card :=
  (Fin.succ b : Fin (X.index.card + 1))

/-- The added step alone. -/
abbrev addedStep : addStep X ⟶ steps 1 := positionMap (addStep X) (newStep X)

theorem exists_forgetStep : ∃ f : addStep X ⟶ X,
    ∀ b, f ≫ positionMap X b = positionMap (addStep X) (keptStep X b) :=
  exists_ofParts (fun b => positionMap (addStep X) (keptStep X b)) fun _ _ _ h h' =>
    Fin.succ_injective _ ((eq_of_positionIndex h).symm.trans (eq_of_positionIndex h'))

/-- The tuple without the added step. -/
def forgetStep : addStep X ⟶ X := (exists_forgetStep X).choose

theorem forgetStep_positionMap (b : Fin X.index.card) :
    forgetStep X ≫ positionMap X b = positionMap (addStep X) (keptStep X b) :=
  (exists_forgetStep X).choose_spec b

variable {X}

theorem isHecke_addStep (h : ∀ b, (X.colour b).isHecke = true) :
    ∀ b, ((addStep X).colour b).isHecke = true :=
  Fin.cases rfl h

theorem eq_keptStep {a : Fin (addStep X).index.card} {b : Fin X.index.card}
    (h : (forgetStep X).index a = some b) : a = keptStep X b := by
  have h' : (forgetStep X ≫ positionMap X b).index a = some (0 : Fin 1) :=
    comp_eq_some h (index_positionMap.2 rfl)
  rw [forgetStep_positionMap] at h'
  exact index_positionMap.1 h'

theorem sends_forgetStep (b : Fin X.index.card) (i : (X.colour b).Label) :
    Sends (forgetStep X) (keptStep X b) i b i :=
  .of_comp_positionMap (c := 0) (forgetStep_positionMap X b ▸ sends_positionMap (keptStep X b) i 0)

theorem followsRank_forgetStep (o : Fin (addStep X).index.card → ℕ) :
    FollowsRank (forgetStep X) o :=
  followsRank_of_injective (fun _ _ _ h h' => (eq_keptStep h).trans (eq_keptStep h').symm) o

theorem FollowsRank.forgetStep_comp {g : X ⟶ Y} (h : FollowsRank g fun _ => 0)
    (o : Fin (addStep X).index.card → ℕ) : FollowsRank (forgetStep X ≫ g) o :=
  (followsRank_forgetStep o).comp h fun _ _ _ _ _ _ h => absurd h (lt_irrefl _)

theorem followsRank_addedStep (o : Fin (addStep X).index.card → ℕ) :
    FollowsRank (addedStep X) o :=
  followsRank_of_injective
    (fun _ _ _ h h' => (index_positionMap.1 h).trans (index_positionMap.1 h').symm) o

/-- Operations to a tuple with an added step are equal when their parts are. -/
theorem addStep_ext {f g : Y ⟶ addStep X} (h : f ≫ forgetStep X = g ≫ forgetStep X)
    (h' : f ≫ addedStep X = g ≫ addedStep X) : f = g :=
  hom_ext_positionMap (Fin.cases h' fun b => by
    have := congrArg (· ≫ positionMap X b) h
    simp only [Category.assoc, forgetStep_positionMap] at this
    exact this)

/-- The operation to a tuple with an added step with given parts. -/
theorem exists_toAddStep (f : Y ⟶ X) (g : Y ⟶ steps 1)
    (h : ∀ a b, f.index a = some b → g.index a ≠ some (0 : Fin 1)) :
    ∃ k : Y ⟶ addStep X, k ≫ forgetStep X = f ∧ k ≫ addedStep X = g := by
  obtain ⟨k, hk⟩ := exists_ofParts (Y := addStep X) (Fin.cons g fun b => f ≫ positionMap X b)
    fun a => Fin.cases (Fin.cases (fun _ _ => rfl) fun b h₁ h₂ => by
        obtain ⟨_, h₂, -⟩ := exists_of_comp_eq_some h₂
        exact absurd h₁ (h a _ h₂)) fun b => Fin.cases (fun h₁ h₂ => by
          obtain ⟨_, h₁, -⟩ := exists_of_comp_eq_some h₁
          exact absurd h₂ (h a _ h₁)) fun b' h₁ h₂ => by
            obtain ⟨c, h₁, hc⟩ := exists_of_comp_eq_some h₁
            obtain ⟨c', h₂, hc'⟩ := exists_of_comp_eq_some h₂
            obtain rfl := eq_of_positionIndex hc
            obtain rfl := eq_of_positionIndex hc'
            exact congrArg Fin.succ (Option.some_injective _ (h₁.symm.trans h₂))
  refine ⟨k, hom_ext_positionMap fun b => ?_, hk (newStep X)⟩
  rw [Category.assoc, forgetStep_positionMap]
  exact hk (keptStep X b)

section Parts

variable {f : Y ⟶ addStep X}

theorem Sends.of_comp_forgetStep {a : Fin Y.index.card} {i : (Y.colour a).Label}
    {b : Fin X.index.card} {j : (X.colour b).Label} (h : Sends (f ≫ forgetStep X) a i b j) :
    Sends f a i (keptStep X b) j :=
  .of_comp_positionMap (c := 0) (forgetStep_positionMap X b ▸
    Category.assoc f (forgetStep X) (positionMap X b) ▸ h.comp (sends_positionMap b j 0))

/-- An input of an operation to a tuple with an added step is one of its parts. -/
theorem index_or {a : Fin Y.index.card} {b : Fin (addStep X).index.card} (h : f.index a = some b) :
    (f ≫ addedStep X).index a = some (0 : Fin 1) ∧ b = newStep X ∨
      ∃ b', (f ≫ forgetStep X).index a = some b' ∧ b = keptStep X b' := by
  obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ (n := X.index.card) b
  · exact Or.inl ⟨comp_eq_some h (index_positionMap.2 rfl), rfl⟩
  · exact Or.inr ⟨b, comp_eq_some h (sends_forgetStep b 0).choose, rfl⟩

theorem followsRank_of_parts {o : Fin Y.index.card → ℕ} (h : FollowsRank (f ≫ forgetStep X) o)
    (h' : FollowsRank (f ≫ addedStep X) o) : FollowsRank f o :=
  followsRank_of_positionMap (Fin.cases h' fun b => forgetStep_positionMap X b ▸
    Category.assoc f (forgetStep X) (positionMap X b) ▸ h.comp (p := fun _ => 0)
      (fun _ _ _ _ h => h.elim) fun _ _ _ _ _ _ h => absurd h (lt_irrefl _))

end Parts

/-- An operation with one more step, which is kept. -/
theorem exists_mapStep (f : X ⟶ Y) : ∃ k : addStep X ⟶ addStep Y,
    k ≫ forgetStep Y = forgetStep X ≫ f ∧ k ≫ addedStep Y = addedStep X :=
  exists_toAddStep _ _ fun a b h h' => by
    obtain ⟨c, hc, -⟩ := exists_of_comp_eq_some h
    obtain rfl := index_positionMap.1 h'
    exact Fin.succ_ne_zero c (eq_keptStep hc).symm

/-- An operation with one more step, which is kept. -/
def mapStep (f : X ⟶ Y) : addStep X ⟶ addStep Y := (exists_mapStep f).choose

@[reassoc (attr := simp)]
theorem mapStep_forgetStep (f : X ⟶ Y) : mapStep f ≫ forgetStep Y = forgetStep X ≫ f :=
  (exists_mapStep f).choose_spec.1

@[reassoc (attr := simp)]
theorem mapStep_addedStep (f : X ⟶ Y) : mapStep f ≫ addedStep Y = addedStep X :=
  (exists_mapStep f).choose_spec.2

theorem mapStep_id (X : FactorisationOperad.{w}) : mapStep (𝟙 X) = 𝟙 (addStep X) :=
  addStep_ext (by simp) (by simp)

theorem sends_mapStep_newStep (f : X ⟶ Y) (i : Fin 1) :
    Sends (mapStep f) (newStep X) i (newStep Y) i :=
  .of_comp_positionMap (c := 0) (mapStep_addedStep f ▸ sends_positionMap (newStep X) i 0)

theorem Sends.mapStep {f : X ⟶ Y} {a : Fin X.index.card} {i : (X.colour a).Label}
    {b : Fin Y.index.card} {j : (Y.colour b).Label} (h : Sends f a i b j) :
    Sends (mapStep f) (keptStep X a) i (keptStep Y b) j :=
  .of_comp_forgetStep (mapStep_forgetStep f ▸ (sends_forgetStep a i).comp h)

theorem FollowsRank.mapStep {f : X ⟶ Y} {o : Fin X.index.card → ℕ} (h : FollowsRank f o) (n : ℕ) :
    FollowsRank (mapStep f) (Fin.cons n o) :=
  followsRank_of_parts (mapStep_forgetStep f ▸ (followsRank_forgetStep _).comp h
      fun a a' b b' h h' hlt => by rwa [eq_keptStep h, eq_keptStep h'])
    (mapStep_addedStep f ▸ followsRank_addedStep _)

section Attach

variable {c d : FactorisationColour.{w}} (hc : c.isHecke = true) (j : c.Label)
  (o : Equiv.Perm (Fin 2))

/-- A step joined to a colour of Hecke kind at the label `j`, in the order `o` of the step and the
colour. -/
def attachStep : addStep (single c) ⟶ single c :=
  rankedMap (fun _ => some (0 : Fin 1) : Fin 2 → Option (Fin 1))
    (Fin.cases (fun _ _ _ => j) fun _ _ _ i => i)
    (Fin.cases (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ h => h)
    (fun _ _ _ h => nomatch hc.symm.trans h)
    (fun _ _ i => ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _), i, hc, rfl⟩)
    (fun a : Fin 2 => o a) fun _ _ _ _ _ _ _ h => o.injective (Fin.ext h)

/-- The labels of the step. -/
theorem Sends.attachStep {f : Y ⟶ addStep (single c)} {a : Fin Y.index.card}
    {i : (Y.colour a).Label} (h : (f ≫ addedStep (single c)).index a = some (0 : Fin 1)) :
    Sends (f ≫ attachStep hc j o) a i (0 : Fin 1) j :=
  Sends.comp (b := newStep (single c)) (j := (0 : Fin 1))
    (.of_comp_positionMap (c := 0) ⟨h, Subsingleton.elim (α := Fin 1) _ _⟩) ⟨rfl, rfl⟩

/-- The labels of the colour. -/
theorem Sends.attachStep_of_forgetStep {f : Y ⟶ addStep (single c)} {a : Fin Y.index.card}
    {i : (Y.colour a).Label} {l : c.Label}
    (h : Sends (f ≫ forgetStep (single c)) a i (0 : Fin 1) l) :
    Sends (f ≫ SatakeTheory.attachStep hc j o) a i (0 : Fin 1) l :=
  h.of_comp_forgetStep.comp ⟨rfl, rfl⟩

/-- The rank of the inputs when a step is attached. -/
theorem FollowsRank.attachStep {f : Y ⟶ addStep (single c)} {q : Fin Y.index.card → ℕ}
    (h : FollowsRank (f ≫ forgetStep (single c)) q) (h' : FollowsRank (f ≫ addedStep (single c)) q)
    (hq : ∀ a a', (f ≫ forgetStep (single c)).index a = some (0 : Fin 1) →
      (f ≫ addedStep (single c)).index a' = some (0 : Fin 1) →
        (o 1 < o 0 → q a < q a') ∧ (o 0 < o 1 → q a' < q a)) :
    FollowsRank (f ≫ SatakeTheory.attachStep hc j o) q := by
  refine (followsRank_of_parts h h').comp (p := fun a : Fin 2 => o a) (fun _ _ _ _ h => h.2.2) ?_
  intro a a' b b' hb hb' hlt
  obtain ⟨h, rfl⟩ | ⟨x, h, rfl⟩ := index_or hb <;>
    obtain ⟨h', rfl⟩ | ⟨x', h', rfl⟩ := index_or hb'
  · exact absurd hlt (lt_irrefl _)
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 x'
    exact (hq a' a h' h).2 hlt
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 x
    exact (hq a a' h h').1 hlt
  · obtain rfl := Subsingleton.elim (α := Fin 1) x x'
    exact absurd hlt (lt_irrefl _)

variable {hc j o}

/-- **Attaching a step commutes with operations on the colour.** -/
theorem attachStep_comp {hd : d.isHecke = true} {r : single c ⟶ single d} {l : d.Label}
    (h : Sends r (0 : Fin 1) j (0 : Fin 1) l) :
    attachStep hc j o ≫ r = mapStep r ≫ attachStep hd l o := by
  have hr : ∀ p, FollowsRank r p :=
    followsRank_of_injective fun a a' _ _ _ => Subsingleton.elim (α := Fin 1) a a'
  refine hom_ext_of_sends (Fin.cases (fun i => ⟨(0 : Fin 1), l, ?_, ?_⟩) fun a i =>
    ⟨(0 : Fin 1), r.label (0 : Fin 1) (0 : Fin 1) h.choose i, ?_, ?_⟩) (fun a : Fin 2 => o a) ?_ ?_
  · exact Sends.comp (f := attachStep hc j o) ⟨rfl, rfl⟩ h
  · exact .attachStep hd l o (by rw [mapStep_addedStep]; exact index_positionMap.2 rfl)
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
    exact Sends.comp (f := attachStep hc j o) ⟨rfl, rfl⟩ ⟨h.choose, rfl⟩
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
    refine .attachStep_of_forgetStep hd l o (mapStep_forgetStep r ▸ ?_)
    exact (sends_forgetStep (X := single c) (0 : Fin 1) i).comp ⟨h.choose, rfl⟩
  · exact FollowsRank.comp (p := fun _ => 0) (fun _ _ _ _ h => h.2.2) (hr _)
      fun _ _ _ _ _ _ h => absurd h (lt_irrefl _)
  · refine .attachStep hd l o (mapStep_forgetStep r ▸ (hr _).forgetStep_comp _)
      (mapStep_addedStep r ▸ followsRank_addedStep _) fun a a' h h' => ?_
    rw [mapStep_addedStep] at h'
    rw [mapStep_forgetStep] at h
    obtain ⟨b, hb, -⟩ := exists_of_comp_eq_some h
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 b
    obtain rfl := eq_keptStep hb
    obtain rfl := index_positionMap.1 h'
    exact ⟨id, id⟩

/-- The convolution of two steps, the added one last. -/
def joinAdded : addStep (steps.{w} 1) ⟶ steps 1 :=
  attachStep (c := oneLabel) rfl (0 : Fin 1) (Equiv.swap 0 1)

theorem exists_convolveAdded (X : FactorisationOperad.{w}) :
    ∃ k : addStep (addStep X) ⟶ addStep X, k ≫ forgetStep X = forgetStep _ ≫ forgetStep X ∧
      k ≫ addedStep X = mapStep (addedStep X) ≫ joinAdded :=
  exists_toAddStep _ _ fun a b h h' => by
    obtain ⟨x, hx, hb⟩ := exists_of_comp_eq_some h
    obtain rfl := eq_keptStep hb
    obtain rfl := eq_keptStep hx
    obtain ⟨y, hy, -⟩ := exists_of_comp_eq_some h'
    obtain ⟨hy, -⟩ | ⟨y, hy, -⟩ := index_or hy
    · rw [mapStep_addedStep] at hy
      exact Fin.succ_ne_zero _ (index_positionMap.1 hy)
    · rw [mapStep_forgetStep] at hy
      obtain ⟨z, hz, hz'⟩ := exists_of_comp_eq_some hy
      obtain rfl := index_positionMap.1 hz'
      exact Fin.succ_ne_zero b (Fin.succ_injective _ (eq_keptStep hz))

/-- The convolution of two added steps. -/
def convolveAdded (X : FactorisationOperad.{w}) : addStep (addStep X) ⟶ addStep X :=
  (exists_convolveAdded X).choose

@[reassoc (attr := simp)]
theorem convolveAdded_forgetStep (X : FactorisationOperad.{w}) :
    convolveAdded X ≫ forgetStep X = forgetStep _ ≫ forgetStep X :=
  (exists_convolveAdded X).choose_spec.1

@[reassoc (attr := simp)]
theorem convolveAdded_addedStep (X : FactorisationOperad.{w}) :
    convolveAdded X ≫ addedStep X = mapStep (addedStep X) ≫ joinAdded :=
  (exists_convolveAdded X).choose_spec.2

/-- **Attaching two steps one after the other is attaching their convolution.** -/
theorem mapStep_attachStep : mapStep (attachStep hc j (Equiv.swap 0 1)) ≫
    attachStep hc j (Equiv.swap 0 1) =
      convolveAdded (single c) ≫ attachStep hc j (Equiv.swap 0 1) := by
  set κ : addStep (single c) ⟶ single c := attachStep hc j (Equiv.swap 0 1)
  have hf := convolveAdded_forgetStep (single c)
  have ha := convolveAdded_addedStep (single c)
  refine hom_ext_of_sends (Fin.cases (fun i => ⟨(0 : Fin 1), j, ?_, ?_⟩) (Fin.cases
    (fun i => ⟨(0 : Fin 1), j, ?_, ?_⟩) fun a i => ⟨(0 : Fin 1), i, ?_, ?_⟩))
    (fun a : Fin 3 => 2 - a) ?_ ?_
  · exact (sends_mapStep_newStep κ i).comp ⟨rfl, rfl⟩
  · refine .attachStep hc j _ (ha ▸ ?_)
    exact ((sends_mapStep_newStep (addedStep (single c)) i).comp (g := joinAdded)
      (c := (0 : Fin 1)) (l := (0 : Fin 1)) ⟨rfl, rfl⟩).choose
  · exact (Sends.mapStep (f := κ) (a := newStep _) (i := i) ⟨rfl, rfl⟩).comp ⟨rfl, rfl⟩
  · refine .attachStep hc j _ (ha ▸ ?_)
    exact ((Sends.mapStep (sends_positionMap (newStep (single c)) i (0 : Fin 1))).comp
      (g := joinAdded) (c := (0 : Fin 1)) ⟨rfl, rfl⟩).choose
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
    exact (Sends.mapStep (f := κ) (a := keptStep _ (0 : Fin 1)) (i := i) ⟨rfl, rfl⟩).comp ⟨rfl, rfl⟩
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
    refine .attachStep_of_forgetStep hc j _ (hf ▸ ?_)
    exact (sends_forgetStep (keptStep (single c) (0 : Fin 1)) i).comp
      (sends_forgetStep (X := single c) (0 : Fin 1) i)
  · refine .attachStep hc j _ (mapStep_forgetStep κ ▸ (followsRank_forgetStep _).comp
      (p := fun a : Fin 2 => (Equiv.swap (0 : Fin 2) 1 a).val) (fun _ _ _ _ h => h.2.2)
        fun a a' b b' h h' => ?_) (mapStep_addedStep κ ▸ followsRank_addedStep _)
          fun a a' h h' => ?_
    · rw [eq_keptStep h, eq_keptStep h']
      exact (show ∀ b b' : Fin 2, (Equiv.swap (0 : Fin 2) 1 b).val <
        (Equiv.swap (0 : Fin 2) 1 b').val → 2 - (b.val + 1) < 2 - (b'.val + 1) by decide) b b'
    · rw [mapStep_forgetStep] at h
      rw [mapStep_addedStep] at h'
      obtain ⟨b, hb, -⟩ := exists_of_comp_eq_some h
      rw [eq_keptStep hb, index_positionMap.1 h']
      exact ⟨fun _ => (show ∀ b : Fin 2, 2 - (b.val + 1) < 2 by decide) b, fun h => by simp at h⟩
  · refine .attachStep hc j _ (hf ▸ (followsRank_forgetStep _).forgetStep_comp _) (ha ▸ ?_)
      fun a a' h h' => ?_
    · refine .attachStep rfl _ _ (mapStep_forgetStep (addedStep (single c)) ▸
        (followsRank_addedStep _).forgetStep_comp _)
          (mapStep_addedStep (addedStep (single c)) ▸ followsRank_addedStep _) fun a a' h h' => ?_
      erw [mapStep_forgetStep] at h
      erw [mapStep_addedStep] at h'
      obtain ⟨b, hb, hb'⟩ := exists_of_comp_eq_some h
      rw [eq_keptStep hb, index_positionMap.1 hb', index_positionMap.1 h']
      exact ⟨fun _ => Nat.lt_add_one 1, fun h => by simp at h⟩
    · rw [hf] at h
      rw [ha] at h'
      obtain ⟨b, hb, hb'⟩ := exists_of_comp_eq_some h
      obtain ⟨x, hx, -⟩ := exists_of_comp_eq_some h'
      rw [eq_keptStep hb, eq_keptStep hb']
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      obtain ⟨hx, -⟩ | ⟨y, hx, -⟩ := index_or hx
      · rw [mapStep_addedStep] at hx
        rw [index_positionMap.1 hx]
        exact Nat.zero_lt_two
      · rw [mapStep_forgetStep] at hx
        obtain ⟨z, hz, hz'⟩ := exists_of_comp_eq_some hx
        rw [eq_keptStep hz, index_positionMap.1 hz']
        exact Nat.zero_lt_one

end Attach

end SatakeTheory
