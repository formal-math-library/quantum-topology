import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ColourCommutators
import Canon.Lemmas.SatakeTheory.Existence.Duals.OperationParts

/-!
# Joins beside a base colour

A base colour and two Hecke colours are joined in two ways: the base colour acts on the second Hecke
colour before the join, or on the join.  These are the same operation.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.CommonLabels.exists_ofParts`: operations with common labels are the
  families of their parts.
* `SatakeTheory.MainEquivalence.actBase`: a base colour acts on a Hecke colour.
* `SatakeTheory.MainEquivalence.joinBesideBase_actBase`: **it may act before or after the join.**
-/

universe w u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad SatakeTheory.CoarseFunctor
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory

section Parts

variable {X Y : FactorisationOperad.{w}} {f : X ⟶ Y} {b : Fin Y.index.card}
  {p : X ⟶ single (Y.colour b)}

/-- The inputs of a part. -/
theorem index_eq_some_iff_of_part (h : f ≫ positionMap Y b = p) {a : Fin X.index.card} :
    f.index a = some b ↔ p.index a = some (0 : Fin 1) := by
  subst h
  refine ⟨fun h => comp_eq_some h (index_positionMap.2 rfl), fun h => ?_⟩
  obtain ⟨b', hb, h⟩ := exists_of_comp_eq_some h
  rwa [index_positionMap.1 h] at hb

/-- The labels of a part. -/
theorem sends_of_part (h : f ≫ positionMap Y b = p) {a : Fin X.index.card}
    {i : (X.colour a).Label} {j : (Y.colour b).Label} (hp : Sends p a i (0 : Fin 1) j) :
    Sends f a i b j :=
  Sends.of_comp_positionMap (c := 0) (h ▸ hp)

/-- The rank of one input is arbitrary. -/
theorem followsRank_positionMap (a : Fin X.index.card) (q : Fin X.index.card → ℕ) :
    FollowsRank (positionMap X a) q :=
  followsRank_of_injective (fun _ _ _ h h' =>
    (index_positionMap.1 h).trans (index_positionMap.1 h').symm) q

end Parts

namespace CoarseFunctor.CommonLabels

variable {ι : Type} {x y : CommonLabels.{w} ι}

/-- One of the colours, with its labels. -/
abbrev part (y : CommonLabels.{w} ι) (b : Fin y.colours.index.card) : CommonLabels.{w} ι where
  colours := single (y.colours.colour b)
  cluster _ := y.cluster b
  mark _ := y.mark b

/-- The map to one of the colours. -/
def toPart (y : CommonLabels.{w} ι) (b : Fin y.colours.index.card) : y ⟶ y.part b :=
  ⟨positionMap y.colours b, fun a (c : Fin 1) h i => by
    obtain rfl := index_positionMap.1 h
    obtain ⟨_, e⟩ := sends_positionMap a i c
    exact congrArg (y.mark a) e⟩

/-- **A map with given parts.**  No input may be used twice. -/
theorem exists_ofParts (f : ∀ b, x ⟶ y.part b) (hf : ∀ a b b',
    (f b).1.index a = some (0 : Fin 1) → (f b').1.index a = some (0 : Fin 1) → b = b') :
    ∃ g : x ⟶ y, ∀ b, g.1 ≫ positionMap y.colours b = (f b).1 := by
  obtain ⟨g, hg⟩ := SatakeTheory.exists_ofParts (fun b => (f b).1) hf
  refine ⟨⟨g, fun a b h i => ?_⟩, hg⟩
  obtain ⟨h', e⟩ : Sends (f b).1 a i (0 : Fin 1) (g.label a b h i) :=
    hg b ▸ Sends.comp ⟨h, rfl⟩ (sends_positionMap b _ 0)
  exact (congrArg (y.mark b) e).symm.trans ((f b).2 a (0 : Fin 1) h' i)

/-- A map with two given parts. -/
theorem exists_ofPair (c : Fin 2 → FactorisationColour.{w}) (cl mk)
    (f : x ⟶ part ⟨⟨FinPtd.of 2, c⟩, cl, mk⟩ (0 : Fin 2))
    (g : x ⟶ part ⟨⟨FinPtd.of 2, c⟩, cl, mk⟩ (1 : Fin 2))
    (h : ∀ a, f.1.index a = some (0 : Fin 1) → g.1.index a = some (0 : Fin 1) → False) :
    ∃ e : x ⟶ ⟨⟨FinPtd.of 2, c⟩, cl, mk⟩, e.1 ≫ positionMap ⟨FinPtd.of 2, c⟩ (0 : Fin 2) = f.1 ∧
      e.1 ≫ positionMap ⟨FinPtd.of 2, c⟩ (1 : Fin 2) = g.1 := by
  obtain ⟨e, he⟩ := exists_ofParts (x := x) (y := ⟨⟨FinPtd.of 2, c⟩, cl, mk⟩)
    (fun b : Fin 2 => match b with
      | 0 => f
      | 1 => g) fun a (b : Fin 2) (b' : Fin 2) h₁ h₂ => match b, b', h₁, h₂ with
        | 0, 0, _, _ => rfl
        | 1, 1, _, _ => rfl
        | 0, 1, h₁, h₂ => (h a h₁ h₂).elim
        | 1, 0, h₁, h₂ => (h a h₂ h₁).elim
  exact ⟨e, he (0 : Fin 2), he (1 : Fin 2)⟩

end CoarseFunctor.CommonLabels

namespace MainEquivalence

variable {r s l n : ℕ}

/-- A base colour beside a Hecke colour, with one cluster each. -/
abbrev baseBeside (s n : ℕ) : FactorisationOperad.{w} := couple (whole s false) (whole n true)

/-- A base colour acts on a Hecke colour at some of its labels. -/
def actBase (ψ : Fin (s + 1) → Fin (n + 1)) : baseBeside.{w} s n ⟶ single (whole n true) where
  index := fun _ : Fin 2 => some (0 : Fin 1)
  label (a : Fin 2) _ _ := match a with
    | 0 => ψ
    | 1 => id
  reflects (a : Fin 2) _ _ _ _ _ := match a with
    | 0 => trivial
    | 1 => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 b), j, rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (a : Fin 2) (a' : Fin 2) ha ha' hne := match a, a', ha.1, ha'.1 with
    | 1, 1, _, _ => absurd rfl hne

/-- A base colour and two Hecke colours, with one cluster each. -/
abbrev baseBesidePair (r s : ℕ) : FactorisationOperad.{w} where
  index := FinPtd.of 3
  colour := (fun a => match a with
    | 0 => whole s false
    | 1 => whole r true
    | 2 => whole s true : Fin 3 → FactorisationColour.{w})

/-- A base colour beside a Hecke colour, with common labels. -/
abbrev baseBesideLabels (ψ : Fin (s + 1) → Fin (n + 1)) (χ : Fin (l + 1) → Fin (n + 1)) :
    CommonLabels.{u + 1} (Fin (n + 1)) where
  colours := baseBeside s l
  cluster (a : Fin 2) := match a with
    | 0 => fun _ _ => trivial
    | 1 => fun _ _ => trivial
  mark (a : Fin 2) := match a with
    | 0 => ψ
    | 1 => χ

/-- The action of a base colour, with common labels. -/
def besideAct {χ : Fin (l + 1) → Fin (n + 1)} {ψ' : Fin (s + 1) → Fin (l + 1)}
    {ψ : Fin (s + 1) → Fin (n + 1)} (h : ∀ i, χ (ψ' i) = ψ i) :
    baseBesideLabels.{u} ψ χ ⟶ (CommonLabels.relabel χ).obj (CommonLabels.whole l) :=
  ⟨actBase ψ', fun (a : Fin 2) _ _ i => match a with
    | 0 => h i
    | 1 => rfl⟩

section

variable (φ : Fin (r + 1) → Fin (n + 1)) (ψ : Fin (s + 1) → Fin (n + 1))

/-- A base colour and two Hecke colours, with common labels. -/
abbrev besidePairLabels : CommonLabels.{u + 1} (Fin (n + 1)) where
  colours := baseBesidePair r s
  cluster (a : Fin 3) := match a with
    | 0 => fun _ _ => trivial
    | 1 => fun _ _ => trivial
    | 2 => fun _ _ => trivial
  mark (a : Fin 3) := match a with
    | 0 => ψ
    | 1 => φ
    | 2 => ψ

theorem exists_keepPair : ∃ e : besidePairLabels.{u} φ ψ ⟶ pairLabels φ ψ,
    e.1 ≫ positionMap (pairColours r s) (0 : Fin 2) = positionMap (baseBesidePair r s) (1 : Fin 3) ∧
      e.1 ≫ positionMap (pairColours r s) (1 : Fin 2) =
        positionMap (baseBesidePair r s) (2 : Fin 3) :=
  CommonLabels.exists_ofPair (pairColours r s).colour (pairLabels φ ψ).cluster (pairLabels φ ψ).mark
    ((besidePairLabels φ ψ).toPart (1 : Fin 3)) ((besidePairLabels φ ψ).toPart (2 : Fin 3))
    fun _ h h' => nomatch (index_positionMap.1 h).symm.trans (index_positionMap.1 h')

/-- The Hecke colours are kept. -/
def keepPair : besidePairLabels.{u} φ ψ ⟶ pairLabels φ ψ :=
  (exists_keepPair φ ψ).choose

theorem keepPair_spec :
    (keepPair.{u} φ ψ).1 ≫ positionMap (pairColours r s) (0 : Fin 2) =
      positionMap (baseBesidePair r s) (1 : Fin 3) ∧
    (keepPair.{u} φ ψ).1 ≫ positionMap (pairColours r s) (1 : Fin 2) =
      positionMap (baseBesidePair r s) (2 : Fin 3) :=
  (exists_keepPair φ ψ).choose_spec

theorem exists_keepSecond : ∃ e : besidePairLabels.{u} φ ψ ⟶ baseBesideLabels ψ ψ,
    e.1 ≫ positionMap (baseBeside s s) (0 : Fin 2) = positionMap (baseBesidePair r s) (0 : Fin 3) ∧
      e.1 ≫ positionMap (baseBeside s s) (1 : Fin 2) =
        positionMap (baseBesidePair r s) (2 : Fin 3) :=
  CommonLabels.exists_ofPair (baseBeside s s).colour (baseBesideLabels ψ ψ).cluster
    (baseBesideLabels ψ ψ).mark ((besidePairLabels φ ψ).toPart (0 : Fin 3))
    ((besidePairLabels φ ψ).toPart (2 : Fin 3))
    fun _ h h' => nomatch (index_positionMap.1 h).symm.trans (index_positionMap.1 h')

/-- The base colour and the second Hecke colour are kept. -/
def keepSecond : besidePairLabels.{u} φ ψ ⟶ baseBesideLabels ψ ψ :=
  (exists_keepSecond φ ψ).choose

theorem keepSecond_spec :
    (keepSecond.{u} φ ψ).1 ≫ positionMap (baseBeside s s) (0 : Fin 2) =
      positionMap (baseBesidePair r s) (0 : Fin 3) ∧
    (keepSecond.{u} φ ψ).1 ≫ positionMap (baseBeside s s) (1 : Fin 2) =
      positionMap (baseBesidePair r s) (2 : Fin 3) :=
  (exists_keepSecond φ ψ).choose_spec

/-- The positions of the base colour and the second Hecke colour. -/
theorem eq_of_index_keepSecond (a : Fin 3) (b : Fin 2)
    (h : (keepSecond.{u} φ ψ).1.index a = some b) : (![0, 2] b : Fin 3) = a :=
  match b, h with
  | 0, h =>
    (index_positionMap.1 ((index_eq_some_iff_of_part (keepSecond_spec.{u} φ ψ).1).1 h)).symm
  | 1, h =>
    (index_positionMap.1 ((index_eq_some_iff_of_part (keepSecond_spec.{u} φ ψ).2).1 h)).symm

theorem exists_actSecond : ∃ e : besidePairLabels.{u} φ ψ ⟶ pairLabels φ ψ,
    e.1 ≫ positionMap (pairColours r s) (0 : Fin 2) = positionMap (baseBesidePair r s) (1 : Fin 3) ∧
      e.1 ≫ positionMap (pairColours r s) (1 : Fin 2) = (keepSecond.{u} φ ψ).1 ≫ actBase id :=
  CommonLabels.exists_ofPair (pairColours r s).colour (pairLabels φ ψ).cluster
    (pairLabels φ ψ).mark ((besidePairLabels φ ψ).toPart (1 : Fin 3))
    (keepSecond φ ψ ≫ besideAct (χ := ψ) (ψ' := id) fun _ => rfl) fun (a : Fin 3) h h' => by
      obtain rfl := index_positionMap.1 h
      obtain ⟨b, hb, -⟩ := exists_of_comp_eq_some h'
      exact (by decide : ∀ b : Fin 2, (![0, 2] b : Fin 3) ≠ 1) b (eq_of_index_keepSecond φ ψ 1 b hb)

/-- The base colour acts on the second Hecke colour. -/
def actSecond : besidePairLabels.{u} φ ψ ⟶ pairLabels φ ψ :=
  (exists_actSecond φ ψ).choose

theorem actSecond_spec :
    (actSecond.{u} φ ψ).1 ≫ positionMap (pairColours r s) (0 : Fin 2) =
      positionMap (baseBesidePair r s) (1 : Fin 3) ∧
    (actSecond.{u} φ ψ).1 ≫ positionMap (pairColours r s) (1 : Fin 2) =
      (keepSecond.{u} φ ψ).1 ≫ actBase id :=
  (exists_actSecond φ ψ).choose_spec

/-- The positions of the Hecke colours. -/
theorem eq_of_index_keepPair (a : Fin 3) (b : Fin 2)
    (h : (keepPair.{u} φ ψ).1.index a = some b) : b.succ = a :=
  match b, h with
  | 0, h => (index_positionMap.1 ((index_eq_some_iff_of_part (keepPair_spec.{u} φ ψ).1).1 h)).symm
  | 1, h => (index_positionMap.1 ((index_eq_some_iff_of_part (keepPair_spec.{u} φ ψ).2).1 h)).symm

variable {φ ψ} (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2))

theorem exists_joinBesideBase : ∃ e : besidePairLabels.{u} φ ψ ⟶ baseBesideLabels ψ id,
    e.1 ≫ positionMap (baseBeside s n) (0 : Fin 2) = positionMap (baseBesidePair r s) (0 : Fin 3) ∧
      e.1 ≫ positionMap (baseBeside s n) (1 : Fin 2) = (keepPair.{u} φ ψ).1 ≫ joinPair h o :=
  CommonLabels.exists_ofPair (baseBeside s n).colour (baseBesideLabels ψ id).cluster
    (baseBesideLabels ψ id).mark ((besidePairLabels φ ψ).toPart (0 : Fin 3))
    (keepPair φ ψ ≫ pairedJoin h o) fun (a : Fin 3) h h' => by
      obtain rfl := index_positionMap.1 h
      obtain ⟨b, hb, -⟩ := exists_of_comp_eq_some h'
      exact Fin.succ_ne_zero _ (eq_of_index_keepPair φ ψ 0 b hb)

/-- The two Hecke colours are joined beside the base colour. -/
def joinBesideBase : besidePairLabels.{u} φ ψ ⟶ baseBesideLabels ψ id :=
  (exists_joinBesideBase h o).choose

theorem joinBesideBase_spec :
    (joinBesideBase.{u} h o).1 ≫ positionMap (baseBeside s n) (0 : Fin 2) =
      positionMap (baseBesidePair r s) (0 : Fin 3) ∧
    (joinBesideBase.{u} h o).1 ≫ positionMap (baseBeside s n) (1 : Fin 2) =
      (keepPair.{u} φ ψ).1 ≫ joinPair h o :=
  (exists_joinBesideBase h o).choose_spec

/-- **The base colour may act before or after the join.** -/
theorem joinBesideBase_actBase : (joinBesideBase.{u} h o).1 ≫ actBase ψ =
    (actSecond.{u} φ ψ).1 ≫ joinPair h o := by
  have p₁ (i) : Sends (keepPair.{u} φ ψ).1 (1 : Fin 3) i (0 : Fin 2) i :=
    sends_of_part (keepPair_spec.{u} φ ψ).1 (sends_positionMap _ i 0)
  have p₂ (i) : Sends (keepPair.{u} φ ψ).1 (2 : Fin 3) i (1 : Fin 2) i :=
    sends_of_part (keepPair_spec.{u} φ ψ).2 (sends_positionMap _ i 0)
  have s₀ (i) : Sends (keepSecond.{u} φ ψ).1 (0 : Fin 3) i (0 : Fin 2) i :=
    sends_of_part (keepSecond_spec.{u} φ ψ).1 (sends_positionMap _ i 0)
  have s₂ (i) : Sends (keepSecond.{u} φ ψ).1 (2 : Fin 3) i (1 : Fin 2) i :=
    sends_of_part (keepSecond_spec.{u} φ ψ).2 (sends_positionMap _ i 0)
  have hj : FollowsRank (joinPair.{u + 1} h o) fun a : Fin 2 => (o a).val :=
    fun b j a a' hb => ((isOrderedBy_ofOrder _ _ _ _ _ _ _ _ b j a a').1 hb).2.2
  have ha {m} (χ : Fin (s + 1) → Fin (m + 1)) : FollowsRank (actBase.{u + 1} χ) fun _ => 0 :=
    fun _ _ _ _ hb => hb.elim
  have w (a : Fin 3) (b : Fin 2) (hb : (actSecond.{u} φ ψ).1.index a = some b) :
      (![1, 0, 1] a : Fin 2) = b := by
    have h₁ : (actSecond.{u} φ ψ).1.index (1 : Fin 3) = some (0 : Fin 2) :=
      (index_eq_some_iff_of_part (actSecond_spec.{u} φ ψ).1).2 (index_positionMap.2 rfl)
    have h₂ (a : Fin 3) : (actSecond.{u} φ ψ).1.index a = some (0 : Fin 2) → a = (1 : Fin 3) :=
      fun h => index_positionMap.1 ((index_eq_some_iff_of_part (actSecond_spec.{u} φ ψ).1).1 h)
    match a, b, hb with
    | 1, _, hb => exact Option.some_injective _ (h₁.symm.trans hb)
    | 0, 1, _ => rfl
    | 2, 1, _ => rfl
    | 0, 0, hb => exact nomatch h₂ 0 hb
    | 2, 0, hb => exact nomatch h₂ 2 hb
  refine hom_ext_of_sends (fun (a : Fin 3) => match a with
    | 0 => fun i => ⟨(0 : Fin 1), ψ i, (sends_of_part (joinBesideBase_spec.{u} h o).1
        (sends_positionMap _ i 0)).comp (g := actBase.{u + 1} ψ) (b := (0 : Fin 2)) ⟨rfl, rfl⟩,
        (sends_of_part (actSecond_spec.{u} φ ψ).2 ((s₀ i).comp (g := actBase.{u + 1} id)
          (b := (0 : Fin 2)) ⟨rfl, rfl⟩)).comp (b := (1 : Fin 2)) ⟨rfl, rfl⟩⟩
    | 1 => fun i => ⟨(0 : Fin 1), φ i, (sends_of_part (joinBesideBase_spec.{u} h o).2 ((p₁ i).comp
        (b := (0 : Fin 2)) ⟨rfl, rfl⟩)).comp (g := actBase.{u + 1} ψ) (b := (1 : Fin 2)) ⟨rfl, rfl⟩,
        (sends_of_part (actSecond_spec.{u} φ ψ).1 (sends_positionMap _ i 0)).comp (b := (0 : Fin 2))
          ⟨rfl, rfl⟩⟩
    | 2 => fun i => ⟨(0 : Fin 1), ψ i, (sends_of_part (joinBesideBase_spec.{u} h o).2 ((p₂ i).comp
        (b := (1 : Fin 2)) ⟨rfl, rfl⟩)).comp (g := actBase.{u + 1} ψ) (b := (1 : Fin 2)) ⟨rfl, rfl⟩,
        (sends_of_part (actSecond_spec.{u} φ ψ).2 ((s₂ i).comp (g := actBase.{u + 1} id)
          (b := (1 : Fin 2)) ⟨rfl, rfl⟩)).comp (b := (1 : Fin 2)) ⟨rfl, rfl⟩⟩)
    (fun a : Fin 3 => (o (![1, 0, 1] a)).val) ?_ ?_
  · refine FollowsRank.comp (followsRank_of_positionMap fun b : Fin 2 => match b with
        | 0 => ?_
        | 1 => ?_) (ha ψ) fun _ _ _ _ _ _ h => absurd h (lt_irrefl 0)
    · rw [(joinBesideBase_spec.{u} h o).1]
      exact followsRank_positionMap _ _
    · rw [(joinBesideBase_spec.{u} h o).2]
      refine FollowsRank.comp (f := (keepPair.{u} φ ψ).1)
        (followsRank_of_injective (f := (keepPair.{u} φ ψ).1)
          (fun a a' b h h' => (eq_of_index_keepPair φ ψ a b h).symm.trans
            (eq_of_index_keepPair φ ψ a' b h')) _) hj
        fun a a' (b : Fin 2) (b' : Fin 2) h h' hlt => ?_
      obtain rfl := eq_of_index_keepPair φ ψ a b h
      obtain rfl := eq_of_index_keepPair φ ψ a' b' h'
      match b, b', hlt with
      | 0, 0, hlt => exact hlt
      | 0, 1, hlt => exact hlt
      | 1, 0, hlt => exact hlt
      | 1, 1, hlt => exact hlt
  · refine FollowsRank.comp (f := (actSecond.{u} φ ψ).1) (followsRank_of_positionMap
      fun b : Fin 2 => match b with
        | 0 => ?_
        | 1 => ?_) hj fun a a' b b' h h' hlt => ?_
    · rw [(actSecond_spec.{u} φ ψ).1]
      exact followsRank_positionMap _ _
    · rw [(actSecond_spec.{u} φ ψ).2]
      exact FollowsRank.comp (f := (keepSecond.{u} φ ψ).1)
        (followsRank_of_injective (f := (keepSecond.{u} φ ψ).1)
          (fun a a' b h h' => (eq_of_index_keepSecond φ ψ a b h).symm.trans
            (eq_of_index_keepSecond φ ψ a' b h')) _) (ha id)
        fun _ _ _ _ _ _ h => absurd h (lt_irrefl 0)
    · obtain rfl := w a b h
      obtain rfl := w a' b' h'
      exact hlt

end

end MainEquivalence

end SatakeTheory
