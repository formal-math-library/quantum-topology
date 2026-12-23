import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MarkNames
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap
import Mathlib.Data.PEquiv

/-!
# A replacement from named marks

Two link diagrams with named marks, a partial bijection of the names and one of the crossings that
keeps the names at the slots give a local replacement: outside are all the arcs that join names
which correspond to names next to each other in the other diagram. Whether the replacement is
prescribed by a step can then be read from the names.

## Main definitions

* `NamedReplacement`: the data, with `NamedReplacement.toLocal` the replacement;
* `NamedReplacement.IsInnerArc`: names next to each other whose arc lies inside.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

/-- The partial bijection of a relation in which each side has at most one partner. -/
def pequivOfRelation {α β : Type*} (R : α → β → Prop)
    (hright : ∀ {a b b'}, R a b → R a b' → b = b') (hleft : ∀ {a a' b}, R a b → R a' b → a = a') :
    α ≃. β where
  toFun a := by
    classical
    exact if h : ∃ b, R a b then some h.choose else none
  invFun b := by
    classical
    exact if h : ∃ a, R a b then some h.choose else none
  inv a b := by
    classical
    show (if h : ∃ a, R a b then some h.choose else none) = some a ↔
      (if h : ∃ b, R a b then some h.choose else none) = some b
    constructor <;> intro h <;> split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      rename_i he <;> subst h
    · exact (dif_pos ⟨b, he.choose_spec⟩).trans (congrArg some
        (hright (Exists.choose_spec (⟨b, he.choose_spec⟩ : ∃ b', R he.choose b')) he.choose_spec))
    · exact (dif_pos ⟨a, he.choose_spec⟩).trans (congrArg some
        (hleft (Exists.choose_spec (⟨a, he.choose_spec⟩ : ∃ a', R a' he.choose)) he.choose_spec))

lemma mem_pequivOfRelation {α β : Type*} {R : α → β → Prop}
    (hright : ∀ {a b b'}, R a b → R a b' → b = b') (hleft : ∀ {a a' b}, R a b → R a' b → a = a')
    {a : α} {b : β} : b ∈ pequivOfRelation R hright hleft a ↔ R a b := by
  classical
  show (if h : ∃ b, R a b then some h.choose else none) = some b ↔ _
  constructor
  · intro h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i he
    exact h ▸ he.choose_spec
  · intro h
    rw [dif_pos ⟨b, h⟩, Option.some.injEq]
    exact hright (Exists.choose_spec (⟨b, h⟩ : ∃ b, R a b)) h

/-- Named marks on two link diagrams and what is common to their outsides. -/
structure NamedReplacement (D D' : LinkDiagram) (K K' : Type*) where
  /-- The names on the first diagram. -/
  names : MarkNames D K
  /-- The names on the second diagram. -/
  names' : MarkNames D' K'
  /-- The names outside or on the boundary. -/
  common : K ≃. K'
  /-- The crossings outside. -/
  crossings : Fin D.numCrossings ≃. Fin D'.numCrossings
  isPositive_eq : ∀ c c', c' ∈ crossings c → D'.isPositive c' = D.isPositive c
  slot_eq : ∀ c c', c' ∈ crossings c → ∀ k,
    names'.slotName (c', k) ∈ common (names.slotName (c, k))

namespace NamedReplacement

variable {D D' : LinkDiagram} {K K' : Type*} (R : NamedReplacement D D' K K')

/-- The same data, read from the second diagram to the first. -/
def symm : NamedReplacement D' D K' K where
  names := R.names'
  names' := R.names
  common := R.common.symm
  crossings := R.crossings.symm
  isPositive_eq c c' h := (R.isPositive_eq c' c ((PEquiv.mem_iff_mem _).1 h)).symm
  slot_eq c c' h k := (PEquiv.mem_iff_mem _).2 (R.slot_eq c' c ((PEquiv.mem_iff_mem _).1 h) k)

/-- The partial bijection of the marks. -/
def markMap : R.names.marking.InternalMark ≃. R.names'.marking.InternalMark :=
  (R.names.markEquiv.symm.toPEquiv.trans R.common).trans R.names'.markEquiv.toPEquiv

lemma mem_markMap (m : R.names.marking.InternalMark) (m' : R.names'.marking.InternalMark) :
    m' ∈ R.markMap m ↔ R.names'.markEquiv.symm m' ∈ R.common (R.names.markEquiv.symm m) := by
  show m' ∈ (R.names.markEquiv.symm.toPEquiv.trans R.common).trans R.names'.markEquiv.toPEquiv m ↔ _
  rw [PEquiv.mem_trans]
  constructor
  · rintro ⟨a', ha', he⟩
    obtain ⟨a, hea, ha⟩ := (PEquiv.mem_trans _ _ _ _).1 ha'
    obtain rfl : R.names.markEquiv.symm m = a := Option.some.inj hea
    obtain rfl : R.names'.markEquiv a' = m' := Option.some.inj he
    rwa [Equiv.symm_apply_apply]
  · intro h
    exact ⟨_, (PEquiv.mem_trans _ _ _ _).2 ⟨_, rfl, h⟩,
      congrArg some (R.names'.markEquiv.apply_symm_apply m')⟩

lemma markMap_markEquiv {a : K} {a' : K'} :
    R.names'.markEquiv a' ∈ R.markMap (R.names.markEquiv a) ↔ a' ∈ R.common a := by
  rw [mem_markMap, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma markMap_eq_none (m : R.names.marking.InternalMark) :
    R.markMap m = none ↔ R.common (R.names.markEquiv.symm m) = none := by
  constructor
  · intro h
    rw [Option.eq_none_iff_forall_not_mem]
    intro a' ha
    have h' := (R.mem_markMap m (R.names'.markEquiv a')).2 (by rwa [Equiv.symm_apply_apply])
    rw [h] at h'
    cases h'
  · intro h
    rw [Option.eq_none_iff_forall_not_mem]
    intro m' hm
    have h' := (R.mem_markMap m m').1 hm
    rw [h] at h'
    cases h'

lemma markMap_symm : R.markMap.symm = R.symm.markMap :=
  PEquiv.ext fun m' => Option.ext fun m => by
    rw [← Option.mem_def, ← Option.mem_def, PEquiv.mem_iff_mem, mem_markMap]
    exact (PEquiv.mem_iff_mem _).symm.trans (R.symm.mem_markMap m' m).symm

/-- The arcs that join corresponding pairs of names. -/
def ArcsMatch (j : Fin R.names.marking.arcs.length) (j' : Fin R.names'.marking.arcs.length) :
    Prop :=
  ∃ a b a' b', a' ∈ R.common a ∧ b' ∈ R.common b ∧
    R.names.marking.arcs.get j = (R.names.variableOf a, R.names.variableOf b) ∧
    R.names'.marking.arcs.get j' = (R.names'.variableOf a', R.names'.variableOf b')

lemma ArcsMatch.flip {j : Fin R.names.marking.arcs.length}
    {j' : Fin R.names'.marking.arcs.length} (h : R.ArcsMatch j j') : R.symm.ArcsMatch j' j :=
  have ⟨a, b, a', b', ha, hb, hj, hj'⟩ := h
  ⟨a', b', a, b, (PEquiv.mem_iff_mem _).2 ha, (PEquiv.mem_iff_mem _).2 hb, hj', hj⟩

lemma ArcsMatch.unique {j : Fin R.names.marking.arcs.length}
    {j' j'' : Fin R.names'.marking.arcs.length} (h : R.ArcsMatch j j') (h' : R.ArcsMatch j j'') :
    j' = j'' := by
  obtain ⟨a, b, a', b', ha, hb, hj, hj'⟩ := h
  obtain ⟨c, d, c', d', hc, hd, hk, hk'⟩ := h'
  obtain ⟨hac, hbd⟩ := Prod.ext_iff.1 (hj.symm.trans hk)
  obtain rfl := R.names.variableOf_injective hac
  obtain rfl := R.names.variableOf_injective hbd
  obtain rfl := Option.mem_unique ha hc
  obtain rfl := Option.mem_unique hb hd
  exact R.names'.arc_index_unique (hj'.trans hk'.symm)

/-- The local replacement given by named marks. -/
def toLocal : DiagramMatching D D' where
  marking := R.names.marking
  marking' := R.names'.marking
  circleMarks_pos := R.names.circleMarks_pos
  circleMarks_pos' := R.names'.circleMarks_pos
  crossings := R.crossings
  marks := R.markMap
  arcs := pequivOfRelation R.ArcsMatch (fun h h' => ArcsMatch.unique R h h')
    fun h h' => ArcsMatch.unique R.symm (ArcsMatch.flip R h) (ArcsMatch.flip R h')
  isPositive_eq := R.isPositive_eq
  slot_eq c c' h k := ⟨_, _, R.markMap_markEquiv.2 (R.slot_eq c c' h k),
    R.names.slotVariable_eq _, R.names'.slotVariable_eq _⟩
  arc_eq j j' h := by
    obtain ⟨a, b, a', b', ha, hb, hj, hj'⟩ : R.ArcsMatch j j' := (mem_pequivOfRelation _ _).1 h
    exact ⟨_, _, _, _, R.markMap_markEquiv.2 ha, R.markMap_markEquiv.2 hb, hj, hj'⟩

lemma mem_arcs {j : Fin R.names.marking.arcs.length} {j' : Fin R.names'.marking.arcs.length} :
    j' ∈ R.toLocal.arcs j ↔ R.ArcsMatch j j' :=
  mem_pequivOfRelation (R := R.ArcsMatch) (fun h h' => ArcsMatch.unique R h h')
    fun h h' => ArcsMatch.unique R.symm (ArcsMatch.flip R h) (ArcsMatch.flip R h')

lemma toLocal_symm : R.toLocal.symm = R.symm.toLocal := by
  have harcs : R.toLocal.arcs.symm = R.symm.toLocal.arcs :=
    PEquiv.ext fun j' => Option.ext fun j => by
      exact ((PEquiv.mem_iff_mem _).trans R.mem_arcs).trans
        (Iff.trans ⟨fun h => ArcsMatch.flip R h, fun h => ArcsMatch.flip R.symm h⟩
          R.symm.mem_arcs.symm)
  have hmarks : R.toLocal.marks.symm = R.symm.toLocal.marks := R.markMap_symm
  simp only [DiagramMatching.symm, toLocal] at harcs hmarks ⊢
  congr 1

/-- Two names of the first diagram next to each other whose arc lies inside. -/
def IsInnerArc (a b : K) : Prop :=
  R.names.IsArc a b ∧ ∀ a' b', a' ∈ R.common a → b' ∈ R.common b → ¬ R.names'.IsArc a' b'

lemma arcs_eq_none {j : Fin R.names.marking.arcs.length} {a b : K}
    (hj : R.names.marking.arcs.get j = (R.names.variableOf a, R.names.variableOf b)) :
    R.toLocal.arcs j = none ↔
      ∀ a' b', a' ∈ R.common a → b' ∈ R.common b → ¬ R.names'.IsArc a' b' := by
  constructor
  · intro h a' b' ha hb harc
    obtain ⟨j', hj'⟩ := List.mem_iff_get.1 ((R.names'.arcs_iff _).2 ⟨a', b', harc, rfl⟩)
    have := R.mem_arcs.2 ⟨a, b, a', b', ha, hb, hj, hj'⟩
    rw [h] at this
    cases this
  · intro h
    rw [Option.eq_none_iff_forall_not_mem]
    intro j' hj'
    obtain ⟨c, d, c', d', hc, hd, hk, hk'⟩ := R.mem_arcs.1 hj'
    obtain ⟨hac, hbd⟩ := Prod.ext_iff.1 (hj.symm.trans hk)
    obtain rfl := R.names.variableOf_injective hac
    obtain rfl := R.names.variableOf_injective hbd
    obtain ⟨e, g, heg, hget⟩ := R.names'.exists_arc j'
    obtain ⟨he, hg⟩ := Prod.ext_iff.1 (hget.symm.trans hk')
    obtain rfl := R.names'.variableOf_injective he
    obtain rfl := R.names'.variableOf_injective hg
    exact h _ _ hc hd heg

lemma exists_innerArc {j : Fin R.names.marking.arcs.length} (h : R.toLocal.arcs j = none) :
    ∃ a b, R.IsInnerArc a b ∧
      R.names.marking.arcs.get j = (R.names.variableOf a, R.names.variableOf b) := by
  obtain ⟨a, b, hab, hj⟩ := R.names.exists_arc j
  exact ⟨a, b, ⟨hab, (R.arcs_eq_none hj).1 h⟩, hj⟩

lemma exists_index {a b : K} (h : R.IsInnerArc a b) :
    ∃ j, R.toLocal.arcs j = none ∧
      R.names.marking.arcs.get j = (R.names.variableOf a, R.names.variableOf b) := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 ((R.names.arcs_iff _).2 ⟨a, b, h.1, rfl⟩)
  exact ⟨j, (R.arcs_eq_none hj).2 h.2, hj⟩

/-- The inner arcs are as many as the inner pairs of names. -/
lemma card_innerArcs (s : Finset (K × K)) (hs : ∀ a b, (a, b) ∈ s ↔ R.IsInnerArc a b) :
    Nat.card {j // R.toLocal.arcs j = none} = s.card := by
  rw [← Nat.card_eq_finsetCard]
  have h := fun j : {j // R.toLocal.arcs j = none} => R.exists_innerArc j.2
  choose a b hab hj using h
  refine Nat.card_eq_of_bijective
    (fun j => (⟨(a j, b j), (hs _ _).2 (hab j)⟩ : {p // p ∈ s}))
    ⟨fun j j' he => ?_, fun ⟨⟨x, y⟩, hp⟩ => ?_⟩
  · obtain ⟨ha, hb⟩ := Prod.ext_iff.1 (congrArg Subtype.val he)
    refine Subtype.ext (R.names.arc_index_unique ((hj j).trans ?_))
    rw [show a j = a j' from ha, show b j = b j' from hb]
    exact (hj j').symm
  · obtain ⟨j, hjn, hjxy⟩ := R.exists_index ((hs x y).1 hp)
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 ((hj ⟨j, hjn⟩).symm.trans hjxy)
    exact ⟨⟨j, hjn⟩, Subtype.ext (Prod.ext (R.names.variableOf_injective ha)
      (R.names.variableOf_injective hb))⟩

/-- The name of an end of what is inside. -/
lemma exists_innerEnd_name (e : {y : Fin D.numCrossings × Fin 4 // R.toLocal.crossings y.1 = none} ⊕
      {j : Fin R.toLocal.marking.arcs.length // R.toLocal.arcs j = none} × Bool) :
    ∃ k, R.toLocal.innerEnd e = R.names.variableOf k ∧
      match e with
      | .inl y => k = R.names.slotName y.1
      | .inr p => ∃ a b, R.IsInnerArc a b ∧
          R.names.marking.arcs.get p.1.1 = (R.names.variableOf a, R.names.variableOf b) ∧
          k = if p.2 then a else b := by
  rcases e with y | ⟨j, q⟩
  · exact ⟨_, R.names.slotVariable_eq _, rfl⟩
  · obtain ⟨a, b, hab, hj⟩ := R.exists_innerArc j.2
    refine ⟨if q then a else b, ?_, a, b, hab, hj, rfl⟩
    show (if q then (R.names.marking.arcs.get j.1).1 else (R.names.marking.arcs.get j.1).2) = _
    rw [hj]
    cases q <;> rfl

/-- A name outside is at most one end of what is inside, if that holds for the slots of crossings
inside and the ends of inner arcs. -/
lemma hasDistinctBoundary
    (hslot : ∀ y y', R.crossings y.1 = none → R.crossings y'.1 = none →
      R.common (R.names.slotName y) ≠ none → R.names.slotName y = R.names.slotName y' → y = y')
    (hmixed : ∀ y a b, R.crossings y.1 = none → R.IsInnerArc a b →
      R.common (R.names.slotName y) ≠ none → R.names.slotName y ≠ a ∧ R.names.slotName y ≠ b)
    (harcs : ∀ a b c, R.IsInnerArc a b → R.IsInnerArc c a → R.common a = none) :
    R.toLocal.HasDistinctBoundary := by
  intro e e' m m' hm he he'
  obtain ⟨k, hk, hspec⟩ := R.exists_innerEnd_name e
  obtain ⟨k', hk', hspec'⟩ := R.exists_innerEnd_name e'
  have hkm : R.names.markEquiv k = m := X_injective (hk.symm.trans he)
  obtain rfl : k = k' := R.names.markEquiv.injective
    (hkm.trans (X_injective (hk'.symm.trans he')).symm)
  have hout : R.common k ≠ none := fun h => by
    have h' : R.markMap m = none := (R.markMap_eq_none m).2 (by rwa [← hkm, Equiv.symm_apply_apply])
    have h'' : m' ∈ R.markMap m := hm
    rw [h'] at h''
    cases h''
  rcases e with y | ⟨j, q⟩ <;> rcases e' with y' | ⟨j', q'⟩
  · subst hspec
    exact congrArg Sum.inl (Subtype.ext (hslot _ _ y.2 y'.2 hout hspec'))
  · subst hspec
    obtain ⟨a, b, hab, -, h⟩ := hspec'
    have := hmixed _ a b y.2 hab hout
    cases q'
    exacts [absurd h this.2, absurd h this.1]
  · subst hspec'
    obtain ⟨a, b, hab, -, h⟩ := hspec
    have := hmixed _ a b y'.2 hab hout
    cases q
    exacts [absurd h this.2, absurd h this.1]
  · obtain ⟨a, b, hab, hj, h⟩ := hspec
    obtain ⟨a', b', hab', hj', h'⟩ := hspec'
    cases q <;> cases q' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h h' <;> subst h
    · subst h'
      obtain rfl := R.names.isArc_left_unique hab.1 hab'.1
      obtain rfl : j = j' := Subtype.ext (R.names.arc_index_unique (hj.trans hj'.symm))
      rfl
    · subst h'
      exact absurd (harcs _ _ _ hab' hab) hout
    · subst h'
      exact absurd (harcs _ _ _ hab hab') hout
    · subst h'
      obtain rfl := R.names.isArc_right_unique hab.1 hab'.1
      obtain rfl : j = j' := Subtype.ext (R.names.arc_index_unique (hj.trans hj'.symm))
      rfl

/-- A replacement of named marks is prescribed as its names say. -/
theorem isPrescribed {S : Finset (Fin D.numCrossings)}
    {old : Fin D.numCrossings → Fin D'.numCrossings}
    {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    {sides : List ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)}
    {sides' : List ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles)} {k k' : ℕ}
    (hcrossings : ∀ c c', c' ∈ R.crossings c ↔ c ∉ S ∧ old c = c')
    (hpoint : ∀ i a a', R.names.owner a = .inr i → a' ∈ R.common a →
      ∃ z, point i z ∧ R.names'.owner a' = pointMark D' z)
    (hbound : R.toLocal.HasDistinctBoundary) (hbound' : R.symm.toLocal.HasDistinctBoundary)
    (hsides : ∀ a, R.common a = none ↔ ∃ z ∈ sides, R.names.owner a = pointMark D z)
    (hsides' : ∀ a, R.common.symm a = none ↔ ∃ z ∈ sides', R.names'.owner a = pointMark D' z)
    (hone : ∀ z ∈ sides, ∀ a b, R.names.owner a = pointMark D z →
      R.names.owner b = pointMark D z → a = b)
    (hone' : ∀ z ∈ sides', ∀ a b, R.names'.owner a = pointMark D' z →
      R.names'.owner b = pointMark D' z → a = b)
    (hk : ∃ s : Finset (K × K), s.card = k ∧ ∀ a b, (a, b) ∈ s ↔ R.IsInnerArc a b)
    (hk' : ∃ s : Finset (K' × K'), s.card = k' ∧ ∀ a b, (a, b) ∈ s ↔ R.symm.IsInnerArc a b) :
    R.toLocal.IsPrescribed S old point sides sides' k k' := by
  refine ⟨hcrossings, fun i m m' hm hm' => ?_, hbound, R.toLocal_symm ▸ hbound', fun m => ?_,
    fun m => ?_, fun z hz m l hm hl => ?_, fun z hz m l hm hl => ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := R.names.markEquiv.surjective m
    obtain ⟨a', rfl⟩ := R.names'.markEquiv.surjective m'
    obtain ⟨z, hz, hz'⟩ := hpoint i a a' ((R.names.markLiesOn_iff _ _).1 hm)
      (R.markMap_markEquiv.1 hm')
    exact ⟨z, hz, (R.names'.markLiesOn_iff _ _).2 hz'⟩
  · obtain ⟨a, rfl⟩ := R.names.markEquiv.surjective m
    refine (R.markMap_eq_none _).trans ?_
    rw [Equiv.symm_apply_apply, hsides]
    exact exists_congr fun z => and_congr_right fun _ => (R.names.markLiesOn_iff a z).symm
  · obtain ⟨a, rfl⟩ := R.names'.markEquiv.surjective m
    show R.markMap.symm _ = none ↔ _
    rw [R.markMap_symm]
    refine (R.symm.markMap_eq_none _).trans ?_
    show R.common.symm (R.names'.markEquiv.symm (R.names'.markEquiv a)) = none ↔ _
    rw [Equiv.symm_apply_apply, hsides']
    exact exists_congr fun z => and_congr_right fun _ => (R.names'.markLiesOn_iff a z).symm
  · obtain ⟨a, rfl⟩ := R.names.markEquiv.surjective m
    obtain ⟨b, rfl⟩ := R.names.markEquiv.surjective l
    exact congrArg _ (hone z hz a b ((R.names.markLiesOn_iff _ _).1 hm)
      ((R.names.markLiesOn_iff _ _).1 hl))
  · obtain ⟨a, rfl⟩ := R.names'.markEquiv.surjective m
    obtain ⟨b, rfl⟩ := R.names'.markEquiv.surjective l
    exact congrArg _ (hone' z hz a b ((R.names'.markLiesOn_iff _ _).1 hm)
      ((R.names'.markLiesOn_iff _ _).1 hl))
  · obtain ⟨s, rfl, hs⟩ := hk
    exact R.card_innerArcs s hs
  · obtain ⟨s, rfl, hs⟩ := hk'
    have h := R.symm.card_innerArcs s hs
    rw [← R.toLocal_symm] at h
    exact h

/-- Inner arcs that start on two given points. -/
theorem hasInnerArcsAt {z z' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} {a b c d : K}
    (hab : R.IsInnerArc a b) (hcd : R.IsInnerArc c d) (hne : a ≠ c)
    (ha : R.names.owner a = pointMark D z) (hc : R.names.owner c = pointMark D z') :
    R.toLocal.HasInnerArcsAt z z' := by
  obtain ⟨j, hjn, hj⟩ := R.exists_index hab
  obtain ⟨j', hjn', hj'⟩ := R.exists_index hcd
  refine ⟨j, j', R.names.markEquiv a, R.names.markEquiv c, fun h => ?_, hjn, hjn',
    congrArg Prod.fst hj, (R.names.markLiesOn_iff _ _).2 ha, congrArg Prod.fst hj',
    (R.names.markLiesOn_iff _ _).2 hc⟩
  subst h
  exact hne (R.names.variableOf_injective (congrArg Prod.fst (hj.symm.trans hj')))

/-- The mark of a slot outside follows a map of the slots that follows the names. -/
theorem follows (σ : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4)
    (h : ∀ x a', a' ∈ R.common (R.names.slotName x) → R.names'.slotName (σ x) = a')
    (x : Fin D.numCrossings × Fin 4) (m : R.toLocal.marking.InternalMark)
    (m' l : R.toLocal.marking'.InternalMark) (hm : m' ∈ R.toLocal.marks m)
    (hx : R.toLocal.marking.slotVariable x = X m)
    (hl : R.toLocal.marking'.slotVariable (σ x) = X l) : m' = l := by
  obtain rfl : R.names.markEquiv (R.names.slotName x) = m :=
    X_injective ((R.names.slotVariable_eq x).symm.trans hx)
  obtain ⟨a', rfl⟩ := R.names'.markEquiv.surjective m'
  obtain rfl : R.names'.markEquiv (R.names'.slotName (σ x)) = l :=
    X_injective ((R.names'.slotVariable_eq _).symm.trans hl)
  exact congrArg _ (h x a' (R.markMap_markEquiv.1 hm)).symm

end NamedReplacement

end Canon.LinkHomology.KhovanovRozansky
