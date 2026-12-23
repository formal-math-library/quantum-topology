import Canon.Lemmas.InfinityCat.NFinDouble
import Canon.Lemmas.SatakeTheory.Existence.Joins.Words

/-!
# A tuple of colours beside its base colours

Every colour of the factorisation operad can be read as one of base kind.  The functor that puts
these base colours beside a tuple has three maps to the tuple or to its base colours: either copy
may be forgotten, or the base colours act on the others.

## Main definitions

* `SatakeTheory.BesideBase.forgetKinds`: all colours read as base colours.
* `SatakeTheory.BesideBase.withBase`: a tuple beside its base colours.
* `SatakeTheory.BesideBase.keepBase`, `keepSelf`, `actBase`: the three maps.
* `SatakeTheory.BesideBase.putBase`: the base colours as a part of the tuple beside them, with its
  composites `putBase_comp_actBase` and `putBase_comp_keepSelf`.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory.BesideBase

variable {X Y Z : FactorisationOperad.{w}}

/-- The tuple whose colours are those of another one, read as base colours. -/
abbrev baseTuple (X : FactorisationOperad.{w}) : FactorisationOperad.{w} :=
  ⟨X.index, fun a => ⟨(X.colour a).size, (X.colour a).cluster, false⟩⟩

/-- A map of tuples on their base colours. -/
def baseMap (f : X ⟶ Y) : baseTuple X ⟶ baseTuple Y :=
  rankedMap (Hom.index (X := X) (Y := Y) f) (Hom.label (X := X) (Y := Y) f)
    (Hom.reflects (X := X) (Y := Y) f) (fun _ _ _ _ => rfl) (fun _ h => nomatch h) (fun a => a)
    fun _ _ _ h => nomatch h

/-- Maps from base colours are determined by their positions and labels. -/
theorem hom_ext_of_base (hX : ∀ a, (X.colour a).isHecke = false) {f g : Hom X Y}
    (hi : f.index = g.index) (hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i) : f = g :=
  hom_ext_of_before hi hl fun b j a a' h =>
    nomatch (hX a).symm.trans (f.meets_of_before b j a a' h).1.1

/-- All colours read as base colours. -/
def forgetKinds : FactorisationOperad.{w} ⥤ FactorisationOperad.{w} where
  obj := baseTuple
  map := baseMap
  map_id _ := hom_ext_of_base (fun _ => rfl) rfl fun _ _ _ _ _ => rfl
  map_comp _ _ := hom_ext_of_base (fun _ => rfl) rfl fun _ _ _ _ _ => rfl

/-- Maps with the same positions and labels agree as soon as the order of one refines that of the
other on the inputs that are compared. -/
theorem hom_ext_of_meets {f g : Hom X Y} (hi : f.index = g.index)
    (hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i)
    (hb : ∀ b j a a', Meets g.index g.label b j a → Meets g.index g.label b j a' →
      f.before b j a a' → g.before b j a a') : f = g := by
  refine hom_ext_of_before hi hl fun b j a a' h => ?_
  have hm : ∀ {a}, Meets f.index f.label b j a → Meets g.index g.label b j a :=
    fun {a} ⟨hk, hb, i, hij⟩ => ⟨hk, hi ▸ hb, i, hl a b hb (hi ▸ hb) i ▸ hij⟩
  obtain ⟨h₁, h₂⟩ := f.meets_of_before _ _ _ _ h
  exact hb _ _ _ _ (hm h₁) (hm h₂) h

/-- The copy in which a position of two copies lies. -/
def copyOf {n : ℕ} (p : Fin (2 * n)) : Fin 2 := (finProdFinEquiv.symm p).1

/-- The position of which a position of two copies is a copy. -/
def placeOf {n : ℕ} (p : Fin (2 * n)) : Fin n := (finProdFinEquiv.symm p).2

theorem copyOf_block {n : FinPtd.{w}} (k : Fin 2) (i : Fin n.card) :
    copyOf (FinPtd.block k i) = k :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k, i))

theorem placeOf_block {n : FinPtd.{w}} (k : Fin 2) (i : Fin n.card) :
    placeOf (FinPtd.block k i) = i :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, i))

theorem position_ext {n : ℕ} {p q : Fin (2 * n)} (h : copyOf p = copyOf q)
    (h' : placeOf p = placeOf q) : p = q :=
  finProdFinEquiv.symm.injective (Prod.ext h h')

/-- Each copy has every position. -/
theorem exists_position {n : ℕ} (k : Fin 2) (i : Fin n) :
    ∃ p : Fin (2 * n), copyOf p = k ∧ placeOf p = i :=
  ⟨finProdFinEquiv (k, i), congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k, i)),
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, i))⟩

/-- The value of the doubled map of positions. -/
theorem doubleMap_eq_some_iff {m n : FinPtd.{w}} {f : m ⟶ n} {p : Fin (2 * m.card)}
    {q : Fin (2 * n.card)} :
    FinPtd.doubleMap f p = some q ↔ copyOf p = copyOf q ∧ f (placeOf p) = some (placeOf q) := by
  refine Option.map_eq_some_iff.trans ⟨?_, fun ⟨h, h'⟩ => ⟨_, h', ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(copyOf_block _ b).symm, hb.trans (congrArg some (placeOf_block _ b).symm)⟩
  · exact position_ext ((copyOf_block _ _).trans h) (placeOf_block _ _)

/-- A tuple of colours beside its base colours: the copy `0` consists of the base colours. -/
abbrev doubledTuple (X : FactorisationOperad.{w}) : FactorisationOperad.{w} :=
  ⟨FinPtd.of (2 * X.index.card), fun p => ⟨(X.colour (placeOf p)).size,
    (X.colour (placeOf p)).cluster, decide (copyOf p = 1) && (X.colour (placeOf p)).isHecke⟩⟩

theorem isHecke_doubledTuple {p : Fin (2 * X.index.card)} :
    ((doubledTuple X).colour p).isHecke = true ↔
      copyOf p = 1 ∧ (X.colour (placeOf p)).isHecke = true := by
  rw [Bool.and_eq_true, decide_eq_true_iff]

/-- A map of tuples on both copies. -/
def doubledMap (f : Hom X Y) : Hom (doubledTuple X) (doubledTuple Y) where
  index := FinPtd.doubleMap f.index
  label p q h := f.label (placeOf p) (placeOf q) (doubleMap_eq_some_iff.1 h).2
  reflects p q h := f.reflects _ _ (doubleMap_eq_some_iff.1 h).2
  isHecke_eq_false p q h hq := by
    obtain ⟨h₁, h₂⟩ := doubleMap_eq_some_iff.1 h
    refine Bool.eq_false_of_not_eq_true fun hp => ?_
    obtain ⟨c, hp⟩ := isHecke_doubledTuple.1 hp
    exact nomatch hq.symm.trans (isHecke_doubledTuple.2 ⟨h₁.symm.trans c, f.hecke_of_meets h₂ hp⟩)
  exists_eq_label q hq j := by
    obtain ⟨c, h₂⟩ := isHecke_doubledTuple.1 hq
    obtain ⟨a, h, i, ha, rfl⟩ := f.exists_eq_label _ h₂ j
    obtain ⟨p, hp, rfl⟩ := exists_position 1 a
    exact ⟨p, doubleMap_eq_some_iff.2 ⟨hp.trans c.symm, h⟩, i, isHecke_doubledTuple.2 ⟨hp, ha⟩, rfl⟩
  before q j p p' := (copyOf q = 1 ∧ copyOf p = 1 ∧ copyOf p' = 1) ∧
    f.before (placeOf q) j (placeOf p) (placeOf p')
  before_congr q j j' h := by
    funext p p'
    rw [f.before_congr (placeOf q) j j' h]
  meets_of_before q j p p' := by
    rintro ⟨⟨h, h₁, h₂⟩, h₃⟩
    obtain ⟨⟨ha, hb, hi⟩, ⟨ha', hb', hi'⟩⟩ := f.meets_of_before _ _ _ _ h₃
    exact ⟨⟨isHecke_doubledTuple.2 ⟨h₁, ha⟩, doubleMap_eq_some_iff.2 ⟨h₁.trans h.symm, hb⟩, hi⟩,
      ⟨isHecke_doubledTuple.2 ⟨h₂, ha'⟩, doubleMap_eq_some_iff.2 ⟨h₂.trans h.symm, hb'⟩, hi'⟩⟩
  acyclic p h := f.acyclic (placeOf p) (h.lift placeOf fun _ _ ⟨q, j, h⟩ => ⟨_, j, h.2⟩)
  before_trans q j p p' p'' h h' := ⟨⟨h.1.1, h.1.2.1, h'.1.2.2⟩, f.before_trans _ _ _ _ _ h.2 h'.2⟩
  before_total q j p p' := by
    rintro ⟨hp, h, i, hi⟩ ⟨hp', h', i', hi'⟩ hne
    obtain ⟨h₁, h₂⟩ := doubleMap_eq_some_iff.1 h
    obtain ⟨h₁', h₂'⟩ := doubleMap_eq_some_iff.1 h'
    obtain ⟨c, hc⟩ := isHecke_doubledTuple.1 hp
    obtain ⟨c', hc'⟩ := isHecke_doubledTuple.1 hp'
    refine (f.before_total _ j _ _ ⟨hc, h₂, i, hi⟩ ⟨hc', h₂', i', hi'⟩ fun e =>
      hne (position_ext (c.trans c'.symm) e)).imp (fun h => ⟨⟨h₁.symm.trans c, c, c'⟩, h⟩)
        fun h => ⟨⟨h₁.symm.trans c, c', c⟩, h⟩

theorem doubledMap_id : doubledMap (Hom.id X) = Hom.id (doubledTuple X) := by
  refine hom_ext_of_before (FinPtd.double.map_id X.index) (fun _ _ _ _ _ => rfl)
    fun _ _ _ _ h => h.2.elim

theorem doubledMap_comp (f : Hom X Y) (g : Hom Y Z) :
    doubledMap (f.comp g) = (doubledMap f).comp (doubledMap g) := by
  refine hom_ext_of_meets (FinPtd.double.map_comp f.index g.index) (fun p r h h' i => ?_)
    fun r j p p' hp hp' => ?_
  · obtain ⟨q, hq, hr⟩ := exists_of_comp_eq_some h'
    rw [Hom.comp_label (doubledMap f) (doubledMap g) hq hr]
    exact Hom.comp_label f g (doubleMap_eq_some_iff.1 hq).2 (doubleMap_eq_some_iff.1 hr).2 i
  · rintro ⟨⟨hr, c, c'⟩, -, -, ⟨b, hb, i, h, h', hi, hlt⟩ | ⟨b, b', h, h', hlt⟩⟩
    · obtain ⟨q, hq, rfl⟩ := exists_position 1 b
      exact ⟨hp, hp', Or.inl ⟨q, doubleMap_eq_some_iff.2 ⟨hq.trans hr.symm, hb⟩, i,
        doubleMap_eq_some_iff.2 ⟨c.trans hq.symm, h⟩,
        doubleMap_eq_some_iff.2 ⟨c'.trans hq.symm, h'⟩, hi, ⟨hq, c, c'⟩, hlt⟩⟩
    · obtain ⟨q, hq, rfl⟩ := exists_position 1 b
      obtain ⟨q', hq', rfl⟩ := exists_position 1 b'
      exact ⟨hp, hp', Or.inr ⟨q, q', doubleMap_eq_some_iff.2 ⟨c.trans hq.symm, h⟩,
        doubleMap_eq_some_iff.2 ⟨c'.trans hq'.symm, h'⟩, ⟨hr, hq, hq'⟩, hlt⟩⟩

/-- A tuple beside its base colours. -/
def withBase : FactorisationOperad.{w} ⥤ FactorisationOperad.{w} where
  obj := doubledTuple
  map f := doubledMap f
  map_id _ := doubledMap_id
  map_comp f g := doubledMap_comp f g

/-- The positions of the copies in `P`. -/
def collapseIndex (P : Fin 2 → Bool) {n : ℕ} (p : Fin (2 * n)) : Option (Fin n) :=
  if P (copyOf p) then some (placeOf p) else none

theorem collapseIndex_eq_some_iff {P : Fin 2 → Bool} {n : ℕ} {p : Fin (2 * n)} {a : Fin n} :
    collapseIndex P p = some a ↔ P (copyOf p) = true ∧ placeOf p = a := by
  by_cases h : P (copyOf p) <;> simp [collapseIndex, h]

theorem collapseIndex_block (P : Fin 2 → Bool) {n : FinPtd.{w}} (k : Fin 2) (i : Fin n.card) :
    collapseIndex P (FinPtd.block k i) = if P k then some i else none := by
  rw [collapseIndex, copyOf_block, placeOf_block]

/-- The copies in `P` of a tuple of colours, one over the other, with given kinds. -/
def collapse (P : Fin 2 → Bool) (X : FactorisationOperad.{w}) (k : Fin X.index.card → Bool)
    (h₀ : ∀ a, k a = false → P 1 = true → (X.colour a).isHecke = false)
    (h₁ : ∀ a, k a = true → P 1 = true ∧ (X.colour a).isHecke = true) :
    Hom (doubledTuple X) ⟨X.index, fun a => ⟨(X.colour a).size, (X.colour a).cluster, k a⟩⟩ :=
  rankedMap (X := doubledTuple X)
    (Y := ⟨X.index, fun a => ⟨(X.colour a).size, (X.colour a).cluster, k a⟩⟩) (collapseIndex P)
    (fun p a h i => Fin.cast (by rw [← (collapseIndex_eq_some_iff.1 h).2]) i)
    (fun p a h i i' hi => by
      obtain ⟨-, rfl⟩ := collapseIndex_eq_some_iff.1 h
      exact hi)
    (fun p a h hk => by
      obtain ⟨hp, rfl⟩ := collapseIndex_eq_some_iff.1 h
      refine Bool.eq_false_of_not_eq_true fun hX => ?_
      obtain ⟨c, hX⟩ := isHecke_doubledTuple.1 hX
      exact nomatch hX.symm.trans (h₀ _ hk (c ▸ hp)))
    (fun a ha j => by
      obtain ⟨p, hp, rfl⟩ := exists_position 1 a
      exact ⟨p, collapseIndex_eq_some_iff.2 ⟨hp.symm ▸ (h₁ _ ha).1, rfl⟩, j,
        isHecke_doubledTuple.2 ⟨hp, (h₁ _ ha).2⟩, rfl⟩)
    (fun p => p) fun _ _ _ _ _ _ _ h => Fin.ext h

/-- At most one input over each position is of Hecke kind, so none are compared. -/
theorem not_before_collapse {P : Fin 2 → Bool} {k : Fin X.index.card → Bool} {h₀ h₁} {a j p p'} :
    ¬ (collapse P X k h₀ h₁).before a j p p' := by
  rintro ⟨⟨hp, h, -⟩, ⟨hp', h', -⟩, hlt⟩
  obtain rfl := position_ext
    ((isHecke_doubledTuple.1 hp).1.trans (isHecke_doubledTuple.1 hp').1.symm)
    ((collapseIndex_eq_some_iff.1 h).2.trans (collapseIndex_eq_some_iff.1 h').2.symm)
  exact lt_irrefl _ hlt

theorem doubledMap_comp_collapse {P : Fin 2 → Bool} {k : Fin X.index.card → Bool}
    {k' : Fin Y.index.card → Bool} {h₀ h₁ h₀' h₁'} (f : Hom X Y)
    (F : Hom ⟨X.index, fun a => ⟨(X.colour a).size, (X.colour a).cluster, k a⟩⟩
      ⟨Y.index, fun a => ⟨(Y.colour a).size, (Y.colour a).cluster, k' a⟩⟩)
    (hi : F.index = f.index) (hl : ∀ a b h h' i, F.label a b h i = f.label a b h' i)
    (hb : ∀ b j a a', k' b = true → f.before b j a a' → F.before b j a a') :
    (doubledMap f).comp (collapse P Y k' h₀' h₁') = (collapse P X k h₀ h₁).comp F := by
  have hF : ∀ {a b}, f.index a = some b → F.index a = some b := fun h => hi ▸ h
  refine hom_ext_of_meets (funext fun p => Option.ext fun c => ?_) (fun p c h h' i => ?_)
    fun c j p p' hp hp' => ?_
  · refine Option.bind_eq_some_iff.trans (Iff.trans ?_ Option.bind_eq_some_iff.symm)
    constructor
    · rintro ⟨q, h, h'⟩
      obtain ⟨h₁, h₂⟩ := doubleMap_eq_some_iff.1 h
      obtain ⟨h₃, rfl⟩ := collapseIndex_eq_some_iff.1 h'
      exact ⟨_, collapseIndex_eq_some_iff.2 ⟨h₁ ▸ h₃, rfl⟩, hF h₂⟩
    · rintro ⟨a, h, h'⟩
      obtain ⟨h₁, rfl⟩ := collapseIndex_eq_some_iff.1 h
      obtain ⟨q, hq, rfl⟩ := exists_position (copyOf p) c
      exact ⟨q, doubleMap_eq_some_iff.2 ⟨hq.symm, hi ▸ h'⟩,
        collapseIndex_eq_some_iff.2 ⟨hq.symm ▸ h₁, rfl⟩⟩
  · obtain ⟨q, hq, hc⟩ := exists_of_comp_eq_some h
    obtain ⟨hP, rfl⟩ := collapseIndex_eq_some_iff.1 hc
    obtain ⟨h₂, h₃⟩ := doubleMap_eq_some_iff.1 hq
    have hp : collapseIndex P p = some (placeOf p) :=
      collapseIndex_eq_some_iff.2 ⟨h₂ ▸ hP, rfl⟩
    rw [Hom.comp_label (doubledMap f) (collapse P Y k' h₀' h₁') hq hc,
      Hom.comp_label (collapse P X k h₀ h₁) F hp (hF h₃)]
    exact (hl _ _ (hF h₃) h₃ i).symm
  · rintro ⟨-, -, ⟨q, hq, i, h, h', hi, ⟨c₀, c₁, c₂⟩, hlt⟩ | ⟨q, q', -, -, h⟩⟩
    · obtain ⟨hP, rfl⟩ := collapseIndex_eq_some_iff.1 hq
      have hk : k' (placeOf q) = true := by
        obtain ⟨hk, h, -⟩ := hp
        exact Hom.hecke_of_meets ((collapse P X k h₀ h₁).comp F) h hk
      refine ⟨hp, hp', Or.inr ⟨placeOf p, placeOf p', collapseIndex_eq_some_iff.2 ⟨?_, rfl⟩,
        collapseIndex_eq_some_iff.2 ⟨?_, rfl⟩, hb _ _ _ _ hk ?_⟩⟩
      · rw [c₁, ← c₀, hP]
      · rw [c₂, ← c₀, hP]
      · exact f.before_congr _ _ _ hi ▸ hlt
    · exact (not_before_collapse h).elim

/-- The base colours beside a tuple. -/
def keepBase : withBase.{w} ⟶ forgetKinds where
  app X := collapse (fun s => decide (s = 0)) X (fun _ => false) (fun _ _ h => nomatch h)
    fun _ h => nomatch h
  naturality _ _ f := doubledMap_comp_collapse f (baseMap f) rfl (fun _ _ _ _ _ => rfl)
    fun _ _ _ _ h => nomatch h

/-- A tuple beside its base colours. -/
def keepSelf : withBase.{w} ⟶ 𝟭 _ where
  app X := collapse (fun s => decide (s = 1)) X (fun a => (X.colour a).isHecke) (fun _ h _ => h)
    fun _ h => ⟨rfl, h⟩
  naturality _ _ f := doubledMap_comp_collapse f f rfl (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ h => h

/-- The base colours act on the tuple. -/
def actBase : withBase.{w} ⟶ 𝟭 _ where
  app X := collapse (fun _ => true) X (fun a => (X.colour a).isHecke) (fun _ h _ => h)
    fun _ h => ⟨rfl, h⟩
  naturality _ _ f := doubledMap_comp_collapse f f rfl (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ h => h

/-- A position in the first copy. -/
theorem placeOf_eq_of_block {n : FinPtd.{w}} {k : Fin 2} {a : Fin n.card} {p : Fin (2 * n.card)}
    (h : some (FinPtd.block k a) = some p) : placeOf p = a :=
  Option.some_inj.1 h ▸ placeOf_block k a

/-- A label moves along equalities of positions. -/
theorem cast_label (f : Hom X Y) {a a' : Fin X.index.card} {b b' : Fin Y.index.card} (ha : a = a')
    (hb : b = b') (h : f.index a = some b) (h' : f.index a' = some b') (i : (X.colour a).Label) :
    Fin.cast (by rw [hb]) (f.label a b h i) = f.label a' b' h' (Fin.cast (by rw [ha]) i) := by
  subst ha hb
  rfl

/-- Base colours as the first of two copies. -/
def firstCopy (X : FactorisationOperad.{w}) :
    Hom (baseTuple X) (baseTuple (doubledTuple X)) :=
  rankedMap (X := baseTuple X) (Y := baseTuple (doubledTuple X))
    (fun a => some (FinPtd.block 0 a))
    (fun a p h i => Fin.cast (by rw [← placeOf_eq_of_block h]) i)
    (fun a p h i i' hi => by
      obtain rfl := placeOf_eq_of_block h
      exact hi)
    (fun _ _ _ _ => rfl) (fun _ h => nomatch h) (fun a => a) fun _ _ _ h => nomatch h

theorem baseMap_comp_firstCopy (f : Hom X Y) : Hom.comp (baseMap f) (firstCopy Y) =
    Hom.comp (firstCopy X) (baseMap (doubledMap f)) := by
  refine hom_ext_of_base (fun _ => rfl) (funext fun a => ?_) fun a p h h' i => ?_
  · exact Option.map_eq_bind.symm.trans (FinPtd.doubleMap_block f.index 0 a).symm
  · obtain ⟨b, hb, hp⟩ := exists_of_comp_eq_some h
    obtain ⟨p', hp', hq⟩ := exists_of_comp_eq_some h'
    rw [Hom.comp_label _ _ hb hp, Hom.comp_label _ _ hp' hq]
    exact cast_label f (placeOf_eq_of_block hp').symm (placeOf_eq_of_block hp).symm hb _ i

/-- Base colours as the first of two copies. -/
def putBase : forgetKinds.{w} ⟶ withBase ⋙ forgetKinds where
  app := firstCopy
  naturality _ _ f := baseMap_comp_firstCopy f

theorem firstCopy_comp_actBase (X : FactorisationOperad.{w}) :
    Hom.comp (firstCopy X) (baseMap (actBase.app X)) = Hom.id (baseTuple X) := by
  refine hom_ext_of_base (fun _ => rfl) (funext fun a => ?_) fun a b h h' i => ?_
  · exact collapseIndex_block (fun _ => true) 0 a
  · obtain ⟨p, hp, hq⟩ := exists_of_comp_eq_some h
    rw [Hom.comp_label _ _ hp hq]
    exact Fin.ext rfl

/-- The base colours of the first copy act as themselves. -/
theorem putBase_comp_actBase : putBase ≫ Functor.whiskerRight actBase.{w} forgetKinds = 𝟙 _ :=
  NatTrans.ext (funext firstCopy_comp_actBase)

/-- The map to base colours that forgets all positions. -/
noncomputable def forgetful (X Y : FactorisationOperad.{w})
    (hY : ∀ b, (Y.colour b).isHecke = false) : Hom X Y :=
  rankedMap (X := X) (Y := Y) (fun _ => none) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun _ _ h => nomatch h) (fun b h => nomatch (hY b).symm.trans h) (fun a => a)
    fun _ _ _ _ _ h => nomatch h

/-- Maps out of base colours that forget all positions are equal. -/
theorem eq_of_index_eq_none (hX : ∀ a, (X.colour a).isHecke = false) {f g : Hom X Y}
    (hf : ∀ a, f.index a = none) (hg : ∀ a, g.index a = none) : f = g :=
  hom_ext_of_base hX (funext fun a => (hf a).trans (hg a).symm) fun a _ h =>
    nomatch (hf a).symm.trans h

/-- The tuple without colours. -/
abbrev noColours : FactorisationOperad.{w} := ⟨FinPtd.of 0, Fin.elim0⟩

/-- All base colours are forgotten. -/
def forgetAll : forgetKinds.{w} ⟶ (Functor.const _).obj noColours where
  app X := forgetful (baseTuple X) noColours fun a => a.elim0
  naturality _ _ _ := eq_of_index_eq_none (fun _ => rfl)
    (fun _ => Option.bind_eq_none_iff.2 fun _ _ => rfl) fun _ => rfl

/-- Base colours beside no colours. -/
def addAll : (Functor.const _).obj noColours ⟶ forgetKinds.{w} where
  app X := forgetful noColours (baseTuple X) fun _ => rfl
  naturality _ _ _ := eq_of_index_eq_none (fun a => a.elim0) (fun a => a.elim0) fun a => a.elim0

/-- The first copy is forgotten with the base colours. -/
theorem putBase_comp_keepSelf :
    putBase ≫ Functor.whiskerRight keepSelf.{w} forgetKinds = forgetAll ≫ addAll :=
  NatTrans.ext (funext fun _ => eq_of_index_eq_none (fun _ => rfl)
    (collapseIndex_block (fun s => decide (s = 1)) 0) fun _ => rfl)

end SatakeTheory.BesideBase

end
