import Canon.Lemmas.MainEquivalence.Hecke.MarkedLabels

/-!
# Cutting an operation of Hecke actions

Let some of the colours act as in an operation.  When they come first, the operation is the
composite of this map with the action of the others.  The colours that act up to a given one are
such a set, and the given one is the last of them.

## Main definitions

* `SatakeTheory.MainEquivalence.actingOn`: some of the colours act.
* `SatakeTheory.MainEquivalence.laterHom`: the action of the others.
* `SatakeTheory.MainEquivalence.IsUpTo`: the colours that act up to a given one.

## Main results

* `SatakeTheory.MainEquivalence.actingOn_laterHom`: the operation is cut.
* `SatakeTheory.MainEquivalence.IsUpTo.exists_comp_colourAction`: the given colour acts last.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
  SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A map to one colour that keeps the colour at `i` and forgets the others. -/
structure KeepsLetter {C : FactorisationOperad.{w}} {n : ℕ} (s : C ⟶ (heckeObject n).points)
    (i : Fin C.index.card) : Prop where
  index_eq_some (j : Fin C.index.card) : s.index j = some (0 : Fin 1) ↔ j = i
  bijective (h : s.index i = some (0 : Fin 1)) : Function.Bijective (s.label i (0 : Fin 1) h)

section Composites

variable {X Y Z : HeckeActionOperad.{w}} (f : X ⟶ Y) {g : Y ⟶ Z} (hg : ∀ b, g.act b = none)

include hg

/-- The colours that act when nothing acts afterwards. -/
theorem compAct_of_act_eq_none (x : Fin X.points.index.card) :
    compAct f g x = (f.act x).map fun l i => g.label (l i) := by
  rcases h : f.points.index x with _ | b
  · exact compAct_of_none f g h
  · rw [compAct_of_index f g h, hg, Option.not_isSome_iff_eq_none.1 (not_isSome_act f h)]
    rfl

/-- Their order. -/
theorem compBefore_of_act_eq_none (x y : Fin X.points.index.card) :
    HeckeActionOperad.compBefore f g x y ↔ f.before x y := by
  have hs (x) (h : IsActingHecke (compAct f g) x) : IsActingHecke f.act x :=
    ⟨by simpa [compAct_of_act_eq_none f hg] using h.1, h.2⟩
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨hx, hy, ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨b, -, hb, -⟩⟩
    · exact h
    · exact absurd (hs y hy).1 h
    · exact absurd (hs x hx).1 (not_isSome_act f hb)
  · obtain ⟨hx, hy⟩ := f.acting_of_before x y h
    exact ⟨⟨(isSome_compAct f g x).2 (Or.inl hx.1), hx.2⟩,
      ⟨(isSome_compAct f g y).2 (Or.inl hy.1), hy.2⟩, Or.inl ⟨hx.1, hy.1, h⟩⟩

end Composites

variable {X : PlainOperator.{w}} {Z Z' : HeckeActionOperad.{w}} (p : X.operator ⟶ Z)
  (S : Set (Fin X.points.index.card)) {D D' : FactorisationOperad.{w}} (t : X.points ⟶ D)

open scoped Classical in
/-- **Some of the colours act** as in an operation, and the others go along a map of colours. -/
def actingOn (ht : ∀ x ∈ S, t.index x = none) : X ⟶ (⟨D, Z.size⟩ : PlainOperator.{w}) :=
  show X.operator ⟶ _ from
  { points := t
    scalars := fun i => Fin.elim0 i
    act x := if x ∈ S then p.act x else none
    index_of_act x hx := ht x (by_contra fun h => by simp [h] at hx)
    cluster_of_act x hx := p.cluster_of_act x (by split_ifs at hx; exacts [hx, nomatch hx])
    label := p.label
    before x y := p.before x y ∧ x ∈ S ∧ y ∈ S
    acting_of_before x y h := by
      obtain ⟨hx, hy⟩ := p.acting_of_before x y h.1
      exact ⟨⟨by simpa [h.2.1] using hx.1, hx.2⟩, by simpa [h.2.2] using hy.1, hy.2⟩
    before_irrefl x h := p.before_irrefl x h.1
    before_trans x y z h h' := ⟨p.before_trans x y z h.1 h'.1, h.2.1, h'.2.2⟩
    before_total x y hx hy hne := by
      have key {z} (hz : (if z ∈ S then p.act z else none).isSome) : z ∈ S ∧ (p.act z).isSome := by
        split_ifs at hz with h
        exacts [⟨h, hz⟩, nomatch hz]
      have hx' := key hx.1
      have hy' := key hy.1
      exact (p.before_total x y ⟨hx'.2, hx.2⟩ ⟨hy'.2, hy.2⟩ hne).imp (⟨·, hx'.1, hy'.1⟩)
        (⟨·, hy'.1, hx'.1⟩) }

variable {S} in
theorem act_actingOn_of_mem (ht : ∀ x ∈ S, t.index x = none) {x} (hx : x ∈ S) :
    HeckeActionOperad.Hom.act (actingOn p S t ht) x = p.act x :=
  if_pos hx

variable {S} in
theorem act_actingOn_of_notMem (ht : ∀ x ∈ S, t.index x = none) {x} (hx : x ∉ S) :
    HeckeActionOperad.Hom.act (actingOn p S t ht) x = none :=
  if_neg hx

/-- Further maps of colours. -/
theorem actingOn_comp (ht : ∀ x ∈ S, t.index x = none) (t' : D ⟶ D') :
    actingOn p S t ht ≫ (PlainOperator.besideLabels Z.size).map t' =
      actingOn p S (t ≫ t') fun x hx => congrArg (Option.bind · _) (ht x hx) := by
  have hg (b) : (ofPoints t' (id : Fin Z.size → Fin Z.size)).act b = none := rfl
  refine Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun x => ?_) rfl fun x y => ?_
  · exact (compAct_of_act_eq_none (actingOn p S t ht) hg x).trans Option.map_id'
  · exact compBefore_of_act_eq_none (actingOn p S t ht) hg x y

/-- Further operations. -/
theorem actingOn_hom (ht : ∀ x ∈ S, t.index x = none) (hS : ∀ x ∈ S, (p.act x).isSome)
    (v : Z ⟶ Z') : actingOn (p ≫ v) S t ht = actingOn p S t ht ≫ relabelModule D v.label := by
  classical
  have hg (b) : (relabelModule D v.label).act b = none := rfl
  refine Hom.ext_of (Category.comp_id t).symm (funext fun i => Fin.elim0 i) (fun x => ?_) rfl
    fun x y => ?_
  · refine Eq.trans ?_ (compAct_of_act_eq_none (actingOn p S t ht) hg x).symm
    change (if x ∈ S then compAct p v x else none) = (if x ∈ S then p.act x else none).map _
    split_ifs with h
    · exact compAct_of_none p v (p.index_of_act x (hS x h))
    · rfl
  · refine Iff.trans ?_ (compBefore_of_act_eq_none (actingOn p S t ht) hg x y).symm
    refine ⟨?_, fun h => ⟨?_, h.2⟩⟩
    · rintro ⟨⟨-, -, ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨b, -, hb, -⟩⟩, hx, hy⟩
      · exact ⟨h, hx, hy⟩
      · exact absurd (hS y hy) h
      · exact absurd (hS x hx) (not_isSome_act p hb)
    · obtain ⟨hx, hy⟩ := p.acting_of_before x y h.1
      exact ⟨⟨(isSome_compAct p v x).2 (Or.inl hx.1), hx.2⟩,
        ⟨(isSome_compAct p v y).2 (Or.inl hy.1), hy.2⟩, Or.inl ⟨hx.1, hy.1, h.1⟩⟩

open scoped Classical in
/-- The colours of `S` are made of base kind. -/
abbrev laterColours : FactorisationOperad.{w} where
  index := X.points.index
  colour x := ⟨(X.points.colour x).size, (X.points.colour x).cluster,
    (X.points.colour x).isHecke && decide (x ∉ S)⟩

theorem isHecke_laterColours {x : Fin X.points.index.card} :
    ((laterColours S).colour x).isHecke = true ↔ (X.points.colour x).isHecke = true ∧ x ∉ S := by
  simp

open scoped Classical in
/-- The map of positions that forgets the colours of `S`. -/
abbrev eraseIndex : X.points.index ⟶ (laterColours S).index :=
  fun x => if x ∈ S then none else some x

/-- It keeps the other positions. -/
theorem eraseIndex_eq_some {x y : Fin X.points.index.card} :
    eraseIndex S x = some y ↔ x ∉ S ∧ x = y := by
  unfold eraseIndex
  split_ifs with h <;> simp [h]

/-- The colours of `S` are forgotten. -/
def eraseColours : X.points ⟶ laterColours S where
  index := eraseIndex S
  label x y h i := Fin.cast (by obtain ⟨-, rfl⟩ := (eraseIndex_eq_some S).1 h; rfl) i
  reflects x y h i i' hi := by
    obtain ⟨-, rfl⟩ := (eraseIndex_eq_some S).1 h
    exact hi
  isHecke_eq_false x y h hk := by
    obtain ⟨hne, rfl⟩ := (eraseIndex_eq_some S).1 h
    simpa [hne] using hk
  exists_eq_label y hk j :=
    ⟨y, (eraseIndex_eq_some S).2 ⟨((isHecke_laterColours S).1 hk).2, rfl⟩, j,
      ((isHecke_laterColours S).1 hk).1, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic x h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total y j x x' := by
    rintro ⟨-, h, -⟩ ⟨-, h', -⟩ hne
    exact absurd (((eraseIndex_eq_some S).1 h).2.trans ((eraseIndex_eq_some S).1 h').2.symm) hne

theorem index_eraseColours {x} (hx : x ∈ S) : (eraseColours S).index x = none :=
  if_pos hx

variable {S} in
/-- Colours that act go to no colour. -/
theorem notMem_of_index_eq_some (hS : ∀ x ∈ S, (p.act x).isSome) {x : Fin X.points.index.card}
    {y : Fin Z.points.index.card} (h : p.points.index x = some y) : x ∉ S :=
  fun hx => not_isSome_act p h (hS x hx)

/-- The maps of the other colours. -/
def laterPoints (hS : ∀ x ∈ S, (p.act x).isSome) : laterColours S ⟶ Z.points where
  index := p.points.index
  label x y h i := p.points.label x y h i
  reflects x y h i i' hi := p.points.reflects x y h i i' hi
  isHecke_eq_false x y h hk := Bool.eq_false_iff.2 fun h' =>
    Bool.eq_false_iff.1 (p.points.isHecke_eq_false x y h hk) ((isHecke_laterColours S).1 h').1
  exists_eq_label y hk j := by
    obtain ⟨x, hx, i, hxk, e⟩ := p.points.exists_eq_label y hk j
    exact ⟨x, hx, i, (isHecke_laterColours S).2 ⟨hxk, notMem_of_index_eq_some p hS hx⟩, e⟩
  before y j := p.points.before y j
  before_congr y j j' h := p.points.before_congr y j j' h
  meets_of_before y j x x' h := by
    obtain ⟨⟨hk, hx, i, hi⟩, hk', hx', i', hi'⟩ := p.points.meets_of_before y j x x' h
    exact ⟨⟨(isHecke_laterColours S).2 ⟨hk, notMem_of_index_eq_some p hS hx⟩, hx, i, hi⟩,
      (isHecke_laterColours S).2 ⟨hk', notMem_of_index_eq_some p hS hx'⟩, hx', i', hi'⟩
  acyclic x := p.points.acyclic x
  before_trans y j := p.points.before_trans y j
  before_total y j x x' h h' := p.points.before_total y j x x'
    ⟨((isHecke_laterColours S).1 h.1).1, h.2⟩ ⟨((isHecke_laterColours S).1 h'.1).1, h'.2⟩

open scoped Classical in
/-- **The other colours act**, as in the operation. -/
def laterHom (hS : ∀ x ∈ S, (p.act x).isSome) :
    (⟨laterColours S, Z.size⟩ : PlainOperator.{w}).operator ⟶ Z where
  points := laterPoints p S hS
  scalars := p.scalars
  act x := if x ∈ S then none else p.act x
  index_of_act x hx := p.index_of_act x (by split_ifs at hx; exacts [(nomatch hx), hx])
  cluster_of_act x hx := p.cluster_of_act x (by split_ifs at hx; exacts [(nomatch hx), hx])
  label := id
  before x y := p.before x y ∧ x ∉ S ∧ y ∉ S
  acting_of_before x y h := by
    obtain ⟨hx, hy⟩ := p.acting_of_before x y h.1
    exact ⟨⟨by simpa [h.2.1] using hx.1, (isHecke_laterColours S).2 ⟨hx.2, h.2.1⟩⟩,
      by simpa [h.2.2] using hy.1, (isHecke_laterColours S).2 ⟨hy.2, h.2.2⟩⟩
  before_irrefl x h := p.before_irrefl x h.1
  before_trans x y z h h' := ⟨p.before_trans x y z h.1 h'.1, h.2.1, h'.2.2⟩
  before_total x y hx hy hne := by
    obtain ⟨hk, h₁⟩ := (isHecke_laterColours S).1 hx.2
    obtain ⟨hk', h₂⟩ := (isHecke_laterColours S).1 hy.2
    refine (p.before_total x y ⟨?_, hk⟩ ⟨?_, hk'⟩ hne).imp (⟨·, h₁, h₂⟩) (⟨·, h₂, h₁⟩)
    · simpa [h₁] using hx.1
    · simpa [h₂] using hy.1

/-- **The operation is cut** after the colours of `S`. -/
theorem actingOn_laterHom (hS : ∀ x ∈ S, (p.act x).isSome)
    (h : ∀ x ∈ S, ∀ y ∉ S, IsActingHecke p.act y → p.before x y) :
    PlainOperator.toHecke.map (actingOn p S (eraseColours S) fun _ => index_eraseColours S) ≫
      laterHom p S hS = p := by
  classical
  set f : X.operator ⟶ (⟨laterColours S, Z.size⟩ : PlainOperator.{w}).operator :=
    actingOn p S (eraseColours S) fun _ => index_eraseColours S
  have hidx : ∀ x, (eraseIndex S x).bind p.points.index = p.points.index x := fun x => by
    by_cases h : x ∈ S
    · exact (congrArg (Option.bind · _) (if_pos h)).trans (p.index_of_act x (hS x h)).symm
    · exact congrArg (Option.bind · _) (if_neg h)
  have hact : ∀ x, compAct f (laterHom p S hS) x = p.act x := fun x => by
    by_cases h : x ∈ S
    · rw [compAct_of_none _ _ (show f.points.index x = none from if_pos h)]
      change ((if x ∈ S then p.act x else none).map _) = _
      rw [if_pos h]
      exact Option.map_id'
    · rw [compAct_of_index _ _ (show f.points.index x = some x from if_neg h)]
      change ((if x ∈ S then none else p.act x).map _) = _
      rw [if_neg h]
      exact Option.map_id'
  have hacting : ∀ x, IsActingHecke (compAct f (laterHom p S hS)) x ↔ IsActingHecke p.act x :=
    fun x => by rw [IsActingHecke, hact x, IsActingHecke]
  have hfx {x} : (f.act x).isSome ↔ x ∈ S := by
    change (if x ∈ S then p.act x else none).isSome ↔ _
    split_ifs with h
    exacts [iff_of_true (hS x h) h, iff_of_false (by simp) h]
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext hidx) (fun x y e e' i => ?_)
    fun y j x x' => ⟨?_, fun h => ?_⟩) (funext fun i => Fin.elim0 i) hact rfl
      fun x x' => ⟨?_, fun h' => ?_⟩
  · exact FactorisationOperad.compLabel_eq (eraseColours S) (laterPoints p S hS)
      ((eraseIndex_eq_some S).2 ⟨notMem_of_index_eq_some p hS e', rfl⟩) e' i
  · rintro ⟨-, -, ⟨d, -, i, -, -, -, h⟩ | ⟨d, d', hd, hd', h⟩⟩
    · exact h.elim
    · obtain ⟨-, rfl⟩ := (eraseIndex_eq_some S).1 hd
      obtain ⟨-, rfl⟩ := (eraseIndex_eq_some S).1 hd'
      exact h
  · obtain ⟨⟨hk, hx, i, hi⟩, hk', hx', i', hi'⟩ := p.points.meets_of_before y j x x' h
    have e : ∀ {z}, p.points.index z = some y → (eraseColours S).index z = some z := fun hz =>
      (eraseIndex_eq_some S).2 ⟨notMem_of_index_eq_some p hS hz, rfl⟩
    exact ⟨(FactorisationOperad.meets_comp_iff (eraseColours S) (laterPoints p S hS)).2
        ⟨hk, x, e hx, hx, i, hi⟩,
      (FactorisationOperad.meets_comp_iff (eraseColours S) (laterPoints p S hS)).2
        ⟨hk', x', e hx', hx', i', hi'⟩, Or.inr ⟨x, x', e hx, e hx', h⟩⟩
  · rintro ⟨-, hx', ⟨-, -, h⟩ | ⟨hs, hn⟩ | ⟨d, d', hd, hd', h⟩⟩
    · exact h.1
    · exact h x (hfx.1 hs) x' (fun h => hn (hfx.2 h)) ((hacting x').1 hx')
    · obtain ⟨-, rfl⟩ := (eraseIndex_eq_some S).1 hd
      obtain ⟨-, rfl⟩ := (eraseIndex_eq_some S).1 hd'
      rcases h with h | ⟨-, j, h⟩
      · exact h.1
      · exact h.elim
  · obtain ⟨hx, hx'⟩ := p.acting_of_before x x' h'
    refine ⟨(hacting x).2 hx, (hacting x').2 hx', ?_⟩
    by_cases h₁ : x ∈ S <;> by_cases h₂ : x' ∈ S
    · exact Or.inl ⟨hfx.2 h₁, hfx.2 h₂, h', h₁, h₂⟩
    · exact Or.inr (Or.inl ⟨hfx.2 h₁, fun h => h₂ (hfx.1 h)⟩)
    · exact absurd (p.before_trans _ _ _ h' (h x' h₂ x h₁ hx)) (p.before_irrefl x)
    · exact Or.inr (Or.inr ⟨x, x', (eraseIndex_eq_some S).2 ⟨h₁, rfl⟩,
        (eraseIndex_eq_some S).2 ⟨h₂, rfl⟩, Or.inl ⟨h', h₁, h₂⟩⟩)

/-- The other colours in a longer operation. -/
theorem laterPoints_comp (hS : ∀ x ∈ S, (p.act x).isSome) (v : Z ⟶ Z')
    (hS' : ∀ x ∈ S, ((p ≫ v).act x).isSome) :
    laterPoints p S hS ≫ v.points = laterPoints (p ≫ v) S hS' := by
  refine FactorisationOperad.Hom.ext_of rfl (fun x y e e' i => rfl) fun y j x x' => ?_
  have key (z) : FactorisationOperad.Meets ((laterPoints p S hS).index ≫ v.points.index)
      (FactorisationOperad.compLabel (laterPoints p S hS) v.points) y j z ↔
        FactorisationOperad.Meets (p.points.index ≫ v.points.index)
          (FactorisationOperad.compLabel p.points v.points) y j z := by
    refine ⟨fun h => ⟨((isHecke_laterColours S).1 h.1).1, h.2⟩,
      fun h => ⟨(isHecke_laterColours S).2 ⟨h.1, ?_⟩, h.2⟩⟩
    exact notMem_of_index_eq_some (p ≫ v) hS' h.2.1
  exact and_congr (key x) (and_congr (key x') Iff.rfl)

/-- The cut of a longer operation. -/
theorem laterHom_comp (hS : ∀ x ∈ S, (p.act x).isSome) (v : Z ⟶ Z')
    (hS' : ∀ x ∈ S, ((p ≫ v).act x).isSome) : laterHom p S hS ≫ v =
      relabelModule (laterColours S) v.label ≫ laterHom (p ≫ v) S hS' := by
  classical
  have hact (x) : compAct (laterHom p S hS) v x = if x ∈ S then none else compAct p v x := by
    rcases h : p.points.index x with _ | b
    · rw [compAct_of_none p v h]
      refine (compAct_of_none (laterHom p S hS) v h).trans ?_
      change ((if x ∈ S then none else p.act x).map _) = _
      split_ifs <;> rfl
    · rw [compAct_of_index p v h, if_neg (notMem_of_index_eq_some p hS h)]
      exact compAct_of_index (laterHom p S hS) v h
  have hact' (x) : compAct (relabelModule (laterColours S) v.label) (laterHom (p ≫ v) S hS') x =
      if x ∈ S then none else compAct p v x :=
    (compAct_of_index (relabelModule (laterColours S) v.label) (laterHom (p ≫ v) S hS') (a := x)
      (b := x) rfl).trans Option.map_id'
  refine Hom.ext_of ((laterPoints_comp p S hS v hS').trans (Category.id_comp _).symm)
    (funext fun i => Fin.elim0 i) (fun x => (hact x).trans (hact' x).symm) rfl fun x y => ?_
  have hI {z} (hz : z ∉ S) : IsActingHecke (compAct (laterHom p S hS) v) z ↔
      IsActingHecke (compAct p v) z := by
    rw [IsActingHecke, hact, if_neg hz]
    exact and_congr_right fun _ => (isHecke_laterColours S).trans (and_iff_left hz)
  have hI' {z} (hz : z ∉ S) : IsActingHecke (compAct (relabelModule (laterColours S) v.label)
      (laterHom (p ≫ v) S hS')) z ↔ IsActingHecke (compAct p v) z := by
    rw [IsActingHecke, hact', if_neg hz]
    exact and_congr_right fun _ => (isHecke_laterColours S).trans (and_iff_left hz)
  have hn {z} (hz : z ∈ S) : ¬ IsActingHecke (compAct (laterHom p S hS) v) z := fun h => by
    have h := h.1
    rw [hact, if_pos hz] at h
    exact nomatch h
  have hn' {z} (hz : z ∈ S) : ¬ IsActingHecke (compAct (relabelModule (laterColours S) v.label)
      (laterHom (p ≫ v) S hS')) z := fun h => by
    have h := h.1
    rw [hact', if_pos hz] at h
    exact nomatch h
  by_cases hx : x ∈ S
  · exact iff_of_false (fun h => hn hx h.1) fun h => hn' hx h.1
  by_cases hy : y ∈ S
  · exact iff_of_false (fun h => hn hy h.2.1) fun h => hn' hy h.2.1
  have h₁ {z} (hz : z ∉ S) : (laterHom p S hS).act z = p.act z := if_neg hz
  refine Iff.trans (b := HeckeActionOperad.compBefore p v x y) ?_ ⟨fun h => ?_, ?_⟩
  · refine and_congr (hI hx) (and_congr (hI hy) (or_congr ?_ (or_congr ?_ Iff.rfl)))
    · rw [h₁ hx, h₁ hy]
      exact and_congr_right fun _ => and_congr_right fun _ => and_iff_left ⟨hx, hy⟩
    · rw [h₁ hx, h₁ hy]
  · exact ⟨(hI' hx).2 h.1, (hI' hy).2 h.2.1, Or.inr (Or.inr ⟨x, y, rfl, rfl, Or.inl ⟨h, hx, hy⟩⟩)⟩
  · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', hb, hb', h | ⟨-, _, h⟩⟩⟩
    · exact nomatch h
    · exact nomatch h
    · obtain rfl : x = b := Option.some_injective _ hb
      obtain rfl : y = b' := Option.some_injective _ hb'
      exact h.1
    · exact h.elim

/-- The colours of `S` are those that act up to `i`. -/
def IsUpTo (i : Fin X.points.index.card) : Prop :=
  ∀ x, x ∈ S ↔ IsActingHecke p.act x ∧ (x = i ∨ p.before x i)

variable {p S} {i : Fin X.points.index.card} {n : ℕ} {s : X.points ⟶ (heckeObject n).points}

/-- They are the same in a longer operation. -/
theorem IsUpTo.comp (h : IsUpTo p S i) (hi : (p.act i).isSome) (v : Z ⟶ Z') :
    IsUpTo (p ≫ v) S i := by
  refine fun x => (h x).trans ⟨fun ⟨hx, h⟩ => ?_, ?_⟩
  · refine ⟨⟨(isSome_compAct p v x).2 (Or.inl hx.1), hx.2⟩, h.imp id fun h => ?_⟩
    have hi' := (p.acting_of_before x i h).2
    exact ⟨⟨(isSome_compAct p v x).2 (Or.inl hx.1), hx.2⟩,
      ⟨(isSome_compAct p v i).2 (Or.inl hi), hi'.2⟩, Or.inl ⟨hx.1, hi, h⟩⟩
  · rintro ⟨hx, rfl | ⟨-, -, ⟨hx', -, h⟩ | ⟨-, h⟩ | ⟨b, b', -, hb', -⟩⟩⟩
    · exact ⟨⟨hi, hx.2⟩, Or.inl rfl⟩
    · exact ⟨⟨hx', hx.2⟩, Or.inr h⟩
    · exact absurd hi h
    · exact absurd hi (not_isSome_act p hb')

/-- The other colours act later. -/
theorem IsUpTo.before (h : IsUpTo p S i) {x y} (hx : x ∈ S) (hy : y ∉ S)
    (hy' : IsActingHecke p.act y) : p.before x y := by
  obtain ⟨hx', hxi⟩ := (h x).1 hx
  have hi' : IsActingHecke p.act i :=
    hxi.elim (fun e => e ▸ hx') fun h => (p.acting_of_before _ _ h).2
  have hne : i ≠ y := fun e => hy ((h y).2 ⟨hy', Or.inl e.symm⟩)
  have hiy : p.before i y := (p.before_total i y hi' hy' hne).resolve_right fun h' =>
    hy ((h y).2 ⟨hy', Or.inr h'⟩)
  exact hxi.elim (fun e => e ▸ hiy) fun h => p.before_trans _ _ _ h hiy

/-- The colour that is kept is of Hecke kind. -/
theorem KeepsLetter.isHecke {C : FactorisationOperad.{w}} {s : C ⟶ (heckeObject n).points}
    {i : Fin C.index.card} (hs : KeepsLetter s i) : (C.colour i).isHecke = true := by
  obtain ⟨j, hj, -, h, -⟩ := s.exists_eq_label (0 : Fin 1) rfl (0 : Fin (n + 1))
  exact (hs.index_eq_some j).1 hj ▸ h

/-- **The colour `i` acts last** of them. -/
theorem IsUpTo.exists_comp_colourAction (h : IsUpTo p S i) (hi : (p.act i).isSome)
    (hs : KeepsLetter s i) (ht : ∀ x ∈ S \ {i}, s.index x = none) :
    ∃ e : Fin (n + 1) → Fin Z.size,
      actingOn p S (eraseColours S) (fun _ => index_eraseColours S) ≫
        (⟨laterColours S, Z.size⟩ : PlainOperator.{w}).toModule =
      actingOn p (S \ {i}) s ht ≫ (colourAction n e : (⟨(heckeObject n).points, Z.size⟩ :
        PlainOperator.{w}) ⟶ PlainOperator.moduleObject Z.size) := by
  classical
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hi
  have hi₀ : s.index i = some (0 : Fin 1) := (hs.index_eq_some i).2 rfl
  have hiS : i ∈ S := (h i).2 ⟨⟨hi, hs.isHecke⟩, Or.inl rfl⟩
  let E := Equiv.ofBijective _ (hs.bijective hi₀)
  let f : X.operator ⟶ (⟨laterColours S, Z.size⟩ : PlainOperator.{w}).operator :=
    actingOn p S (eraseColours S) fun _ => index_eraseColours S
  let f' : X.operator ⟶ (⟨(heckeObject n).points, Z.size⟩ : PlainOperator.{w}).operator :=
    actingOn p (S \ {i}) s ht
  have hg (b) : (forgetColours (laterColours S) Z.size).act b = none := rfl
  have hf (x) : (f'.act x).isSome ↔ (x ∈ S ∧ x ≠ i) ∧ (p.act x).isSome := by
    by_cases h : x ∈ S \ {i}
    · rw [show f'.act x = p.act x from act_actingOn_of_mem p s ht h]
      exact (and_iff_right h).symm
    · rw [show f'.act x = none from act_actingOn_of_notMem p s ht h]
      exact iff_of_false (by simp) fun h' => h h'.1
  refine ⟨fun j => l (E.symm j), ?_⟩
  have hact (x) : compAct f' (colourAction n fun j => l (E.symm j)) x =
      if x ∈ S then p.act x else none := by
    by_cases hx : x = i
    · subst hx
      rw [if_pos hiS, hl]
      refine (compAct_of_index f' _ hi₀).trans (congrArg some (funext fun j => congrArg l ?_))
      exact E.symm_apply_apply j
    · have h₀ : s.index x = none := by
        rcases h : s.index x with _ | b
        · rfl
        · exact absurd ((hs.index_eq_some x).1 (h.trans (congrArg some
            (Subsingleton.elim (α := Fin 1) b _)))) hx
      refine (compAct_of_none f' _ h₀).trans ?_
      by_cases h : x ∈ S
      · rw [show f'.act x = p.act x from act_actingOn_of_mem p s ht ⟨h, hx⟩, if_pos h]
        exact Option.map_id'
      · rw [show f'.act x = none from act_actingOn_of_notMem p s ht fun h' => h h'.1, if_neg h]
        rfl
  have hI {x} : IsActingHecke (compAct f' (colourAction n fun j => l (E.symm j))) x ↔
      x ∈ S ∧ IsActingHecke p.act x := by
    rw [IsActingHecke, hact, IsActingHecke]
    by_cases h : x ∈ S
    · rw [if_pos h]
      exact (and_iff_right h).symm
    · rw [if_neg h]
      exact iff_of_false (fun h' => nomatch h'.1) fun h' => h h'.1
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun x =>
    (show ∀ o o' : Option (Fin 0), o = o' from Subsingleton.elim) _ _) (fun _ b => Fin.elim0 b)
      fun b => Fin.elim0 b) (funext fun i => Fin.elim0 i)
    (fun x => ((compAct_of_act_eq_none f hg x).trans Option.map_id').trans (hact x).symm) rfl
    fun x y => (compBefore_of_act_eq_none f hg x y).trans ⟨fun ⟨hxy, hx, hy⟩ => ?_, ?_⟩
  · obtain ⟨hx', hy'⟩ := p.acting_of_before x y hxy
    have hne : x ≠ i := by
      rintro rfl
      obtain e | h' := ((h y).1 hy).2
      · exact p.before_irrefl x (e ▸ hxy)
      · exact p.before_irrefl x (p.before_trans _ _ _ hxy h')
    refine ⟨hI.2 ⟨hx, hx'⟩, hI.2 ⟨hy, hy'⟩, ?_⟩
    by_cases hyi : y = i
    · exact Or.inr (Or.inl ⟨(hf x).2 ⟨⟨hx, hne⟩, hx'.1⟩, fun h => ((hf y).1 h).1.2 hyi⟩)
    · exact Or.inl ⟨(hf x).2 ⟨⟨hx, hne⟩, hx'.1⟩, (hf y).2 ⟨⟨hy, hyi⟩, hy'.1⟩, hxy, ⟨hx, hne⟩,
        hy, hyi⟩
  · rintro ⟨hx, hy, ⟨-, -, h'⟩ | ⟨h₁, h₂⟩ | ⟨b, b', hb, hb', h' | ⟨-, j, h'⟩⟩⟩
    · exact ⟨h'.1, h'.2.1.1, h'.2.2.1⟩
    · obtain ⟨hyS, hy'⟩ := hI.1 hy
      obtain ⟨⟨hxS, hne⟩, -⟩ := (hf x).1 h₁
      obtain rfl : y = i := by_contra fun h => h₂ ((hf y).2 ⟨⟨hyS, h⟩, hy'.1⟩)
      exact ⟨((h x).1 hxS).2.resolve_left hne, hxS, hyS⟩
    · exact h'.elim
    · have e {z c} (h : f'.points.index z = some c) : z = i := (hs.index_eq_some z).1
        (h.trans (congrArg some (Subsingleton.elim (α := Fin 1) c _)))
      obtain rfl := (e hb).trans (e hb').symm
      exact (s.acyclic x (.single ⟨b, j, h'⟩)).elim

/-- **The colours before `i`** when nothing acts after it. -/
theorem IsUpTo.actingOn_eq (hX : ∀ x, (X.points.colour x).isHecke = true) {m : ℕ}
    {g : X ⟶ (⟨(heckeObject n).points, m⟩ : PlainOperator.{w})}
    {v : (⟨(heckeObject n).points, m⟩ : PlainOperator.{w}).operator ⟶ Z}
    (h : IsUpTo (PlainOperator.toHecke.map g ≫ v) S i) (hg : PlainOperator.colours.map g = s)
    (hs : KeepsLetter s i) (hi : (v.act (0 : Fin 1)).isSome)
    (ht : ∀ x ∈ S \ {i}, s.index x = none) :
    actingOn (PlainOperator.toHecke.map g ≫ v) (S \ {i}) s ht =
      g ≫ (relabelModule _ v.label : (⟨(heckeObject n).points, m⟩ : PlainOperator.{w}) ⟶
        (⟨(heckeObject n).points, Z.size⟩ : PlainOperator.{w})) := by
  subst hg
  let g' : X.operator ⟶ (⟨(heckeObject n).points, m⟩ : PlainOperator.{w}).operator := g
  have hg (b) : (relabelModule (heckeObject n).points v.label).act b = none := rfl
  have hi₀ : g'.points.index i = some (0 : Fin 1) := (hs.index_eq_some i).2 rfl
  have hp : ((PlainOperator.toHecke.map g ≫ v).act i).isSome :=
    (isSome_compAct g' v i).2 (Or.inr ⟨_, hi₀, hi⟩)
  -- the colours before `i` are those that act in `g`
  have key (x) : x ∈ S \ {i} ↔ (g'.act x).isSome := by
    refine ⟨fun ⟨hx, hne⟩ => ?_, fun hx => ⟨(h x).2 ⟨⟨(isSome_compAct g' v x).2 (Or.inl hx), hX x⟩,
      Or.inr ⟨⟨(isSome_compAct g' v x).2 (Or.inl hx), hX x⟩, ⟨hp, hX i⟩,
        Or.inr (Or.inl ⟨hx, not_isSome_act g' hi₀⟩)⟩⟩, ?_⟩⟩
    · obtain h | ⟨b, hb, -⟩ := (isSome_compAct g' v x).1 ((h x).1 hx).1.1
      · exact h
      · exact absurd ((hs.index_eq_some x).1 (hb.trans (congrArg some
          (Subsingleton.elim (α := Fin 1) b _)))) hne
    · rintro rfl
      exact not_isSome_act g' hi₀ hx
  refine Hom.ext_of (Category.comp_id _).symm (funext fun i => Fin.elim0 i) (fun x => ?_) rfl
    fun x y => ?_
  · refine Eq.trans ?_ (compAct_of_act_eq_none g' hg x).symm
    by_cases hx : x ∈ S \ {i}
    · exact (act_actingOn_of_mem _ _ ht hx).trans
        (compAct_of_none g' v (g'.index_of_act x ((key x).1 hx)))
    · refine (act_actingOn_of_notMem _ _ ht hx).trans ?_
      rw [Option.not_isSome_iff_eq_none.1 fun h => hx ((key x).2 h)]
      rfl
  · refine Iff.trans ⟨?_, fun h => ?_⟩ (compBefore_of_act_eq_none g' hg x y).symm
    · rintro ⟨⟨-, -, ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨b, -, hb, -⟩⟩, hx, hy⟩
      · exact h
      · exact absurd ((key y).1 hy) h
      · exact absurd ((key x).1 hx) (not_isSome_act g' hb)
    · obtain ⟨hx, hy⟩ := g'.acting_of_before x y h
      exact ⟨⟨⟨(isSome_compAct g' v x).2 (Or.inl hx.1), hx.2⟩,
        ⟨(isSome_compAct g' v y).2 (Or.inl hy.1), hy.2⟩, Or.inl ⟨hx.1, hy.1, h⟩⟩,
          (key x).2 hx.1, (key y).2 hy.1⟩

end SatakeTheory.MainEquivalence

end
