import Canon.Lemmas.SatakeTheory.Tori.Orbit.Operators

/-!
# Scalars as base colours

A complex of vector spaces is a constant sheaf on the curve.  So a scalar colour may be replaced by
a base colour with one label, which acts at a further label of the module.  This is a functor from
all operators of Hecke actions to those without scalar colours.

## Main definitions

* `SatakeTheory.withBase P s`: the colours `P` followed by `s` base colours with one label.
* `SatakeTheory.scalarsAsColours`: the functor.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

namespace SatakeTheory

/-- The colours `P` followed by `s` base colours with one label. -/
def withBase (P : FactorisationOperad.{w}) (s : ℕ) : FactorisationOperad.{w} where
  index := FinPtd.of (P.index.card + s)
  colour := Fin.append P.colour fun _ => FactorisationColour.whole 0 false

namespace WithBase

variable {P Q R : FactorisationOperad.{w}} {s t r : ℕ}

lemma colour_left (a : Fin P.index.card) :
    (withBase P s).colour (Fin.castAdd s a) = P.colour a :=
  Fin.append_left P.colour (fun _ => FactorisationColour.whole 0 false) a

lemma colour_right (i : Fin s) :
    (withBase P s).colour (Fin.natAdd P.index.card i) = FactorisationColour.whole 0 false :=
  Fin.append_right P.colour (fun _ => FactorisationColour.whole 0 false) i

/-- The labels of equal colours. -/
def castLabel {c c' : FactorisationColour.{w}} (e : c = c') (i : c.Label) : c'.Label :=
  Fin.cast (congrArg (fun c => c.size + 1) e) i

lemma cluster_castLabel {c c' : FactorisationColour.{w}} (e : c = c') (i j : c.Label) :
    c'.cluster (castLabel e i) (castLabel e j) ↔ c.cluster i j := by
  subst e
  rfl

lemma castLabel_castLabel {c c' : FactorisationColour.{w}} (e : c = c') (e' : c' = c)
    (i : c.Label) : castLabel e' (castLabel e i) = i :=
  rfl

lemma eq_of_base {c : FactorisationColour.{w}} (e : c = FactorisationColour.whole 0 false)
    (i j : c.Label) : i = j := by
  subst e
  exact Subsingleton.elim (α := Fin 1) i j

variable (F : P ⟶ Q) (σ : Fin s → Option (Fin t)) (G : Q ⟶ R) (τ : Fin t → Option (Fin r))

/-- The map of positions. -/
def index : Fin (P.index.card + s) → Option (Fin (Q.index.card + t)) :=
  Fin.addCases (fun a => (F.index a).map (Fin.castAdd t)) fun i => (σ i).map (Fin.natAdd _)

variable {F σ}

lemma index_left (a : Fin P.index.card) :
    index F σ (Fin.castAdd s a) = (F.index a).map (Fin.castAdd t) :=
  Fin.addCases_left a

lemma index_right (i : Fin s) :
    index F σ (Fin.natAdd _ i) = (σ i).map (Fin.natAdd Q.index.card) :=
  Fin.addCases_right i

lemma castAdd_ne_natAdd {m n : ℕ} (a : Fin m) (i : Fin n) : Fin.castAdd n a ≠ Fin.natAdd m i :=
  fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega

lemma index_left_eq {a : Fin P.index.card} {b : Fin Q.index.card} :
    index F σ (Fin.castAdd s a) = some (Fin.castAdd t b) ↔ F.index a = some b := by
  rw [index_left, Option.map_eq_some_iff]
  exact ⟨fun ⟨c, hc, h⟩ => hc.trans (congrArg some (Fin.castAdd_injective _ _ h)),
    fun h => ⟨b, h, rfl⟩⟩

lemma index_left_ne {a : Fin P.index.card} {j : Fin t} :
    index F σ (Fin.castAdd s a) ≠ some (Fin.natAdd Q.index.card j) := by
  rw [index_left, Ne, Option.map_eq_some_iff]
  exact fun ⟨c, _, h⟩ => castAdd_ne_natAdd _ _ h

lemma index_right_eq {i : Fin s} {j : Fin t} :
    index F σ (Fin.natAdd _ i) = some (Fin.natAdd Q.index.card j) ↔ σ i = some j := by
  rw [index_right, Option.map_eq_some_iff]
  exact ⟨fun ⟨c, hc, h⟩ => hc.trans (congrArg some (Fin.natAdd_injective _ _ h)),
    fun h => ⟨j, h, rfl⟩⟩

lemma index_right_ne {i : Fin s} {b : Fin Q.index.card} :
    index F σ (Fin.natAdd _ i) ≠ some (Fin.castAdd t b) := by
  rw [index_right, Ne, Option.map_eq_some_iff]
  exact fun ⟨c, _, h⟩ => castAdd_ne_natAdd _ _ h.symm

variable (F σ)

/-- The maps of labels. -/
def label : ∀ (a : Fin (P.index.card + s)) (b : Fin (Q.index.card + t)), index F σ a = some b →
    ((withBase P s).colour a).Label → ((withBase Q t).colour b).Label :=
  Fin.addCases
    (fun a => Fin.addCases
      (fun b h i => castLabel (colour_left b).symm
        (F.label a b (index_left_eq.1 h) (castLabel (colour_left a) i)))
      fun _ h => absurd h index_left_ne)
    fun _ _ _ _ => ⟨0, Nat.succ_pos _⟩

variable {F σ}

lemma label_left {a : Fin P.index.card} {b : Fin Q.index.card}
    (h : index F σ (Fin.castAdd s a) = some (Fin.castAdd t b))
    (i : ((withBase P s).colour (Fin.castAdd s a)).Label) :
    label F σ _ _ h i = castLabel (colour_left b).symm
      (F.label a b (index_left_eq.1 h) (castLabel (colour_left a) i)) := by
  simp only [label, Fin.addCases_left]

/-- The order: that of the colours. -/
def before (F : P ⟶ Q) : ∀ b : Fin (Q.index.card + t), ((withBase Q t).colour b).Label →
    Fin (P.index.card + s) → Fin (P.index.card + s) → Prop :=
  Fin.addCases
    (fun b j a a' => ∃ c c', Fin.castAdd s c = a ∧ Fin.castAdd s c' = a' ∧
      F.before b (castLabel (colour_left b) j) c c')
    fun _ _ _ _ => False

lemma before_left {b : Fin Q.index.card} {j : ((withBase Q t).colour (Fin.castAdd t b)).Label}
    {a a' : Fin (P.index.card + s)} : before F (Fin.castAdd t b) j a a' ↔
      ∃ c c', Fin.castAdd s c = a ∧ Fin.castAdd s c' = a' ∧
        F.before b (castLabel (colour_left b) j) c c' := by
  simp only [before, Fin.addCases_left]

lemma not_before_right {i : Fin t} {j : ((withBase Q t).colour (Fin.natAdd _ i)).Label}
    {a a' : Fin (P.index.card + s)} : ¬ before F (Fin.natAdd _ i) j a a' := by
  simp only [before, Fin.addCases_right, not_false_eq_true]

lemma isHecke_left (a : Fin P.index.card) :
    ((withBase P s).colour (Fin.castAdd s a)).isHecke = (P.colour a).isHecke :=
  congrArg FactorisationColour.isHecke (colour_left a)

lemma isHecke_right (i : Fin s) :
    ((withBase P s).colour (Fin.natAdd P.index.card i)).isHecke = false :=
  congrArg FactorisationColour.isHecke (colour_right i)

lemma meets_left {b : Fin Q.index.card} {j : ((withBase Q t).colour (Fin.castAdd t b)).Label}
    {a : Fin (P.index.card + s)} :
    FactorisationOperad.Meets (X := withBase P s) (Y := withBase Q t) (index F σ) (label F σ)
      (Fin.castAdd t b) j a ↔ ∃ c, Fin.castAdd s c = a ∧
        FactorisationOperad.Meets F.index F.label b (castLabel (colour_left b) j) c := by
  induction a using Fin.addCases with
  | left a =>
    constructor
    · rintro ⟨hk, h, i, hi⟩
      refine ⟨a, rfl, (isHecke_left a).symm.trans hk, index_left_eq.1 h,
        castLabel (colour_left a) i, ?_⟩
      rw [label_left h, ← cluster_castLabel (colour_left b)] at hi
      exact hi
    · rintro ⟨c, hc, hk, h, i, hi⟩
      obtain rfl := Fin.castAdd_injective _ _ hc
      refine ⟨(isHecke_left c).trans hk, index_left_eq.2 h, castLabel (colour_left c).symm i, ?_⟩
      rw [label_left (index_left_eq.2 h), ← cluster_castLabel (colour_left b)]
      exact hi
  | right i =>
    refine iff_of_false (fun h => ?_) fun ⟨c, hc, _⟩ => castAdd_ne_natAdd _ _ hc
    exact nomatch (isHecke_right (P := P) i).symm.trans h.1

lemma precedes {a a' : Fin (P.index.card + s)}
    (h : Relation.TransGen (fun a a' => ∃ (b : Fin (Q.index.card + t)) (j : _),
      before F b j a a') a a') :
    ∃ c c', Fin.castAdd s c = a ∧ Fin.castAdd s c' = a' ∧ Relation.TransGen F.Precedes c c' := by
  have step : ∀ {a a'}, (∃ (b : Fin (Q.index.card + t)) (j : _), before (s := s) F b j a a') →
      ∃ c c', Fin.castAdd s c = a ∧ Fin.castAdd s c' = a' ∧ F.Precedes c c' := by
    rintro a a' ⟨b, j, h⟩
    induction b using Fin.addCases with
    | left b =>
      obtain ⟨c, c', ha, ha', h⟩ := before_left.1 h
      exact ⟨c, c', ha, ha', b, _, h⟩
    | right i => exact absurd h not_before_right
  induction h with
  | single h =>
    obtain ⟨c, c', ha, ha', h⟩ := step h
    exact ⟨c, c', ha, ha', .single h⟩
  | tail _ h ih =>
    obtain ⟨c, c', ha, ha', ih⟩ := ih
    obtain ⟨d, d', hd, hd', h⟩ := step h
    obtain rfl := Fin.castAdd_injective _ _ (ha'.trans hd.symm)
    exact ⟨c, d', ha, hd', ih.tail h⟩

end WithBase

open WithBase

variable {P Q R : FactorisationOperad.{w}} {s t r : ℕ}

/-- A map of colours beside a map of base colours with one label. -/
def withBaseMap (F : P ⟶ Q) (σ : Fin s → Option (Fin t)) : withBase P s ⟶ withBase Q t where
  index := index F σ
  label := label F σ
  reflects a b h i i' hi := by
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        rw [label_left h, label_left h, cluster_castLabel] at hi
        exact (cluster_castLabel (colour_left a) i i').1 (F.reflects a b _ _ _ hi)
      | right j => exact absurd h index_left_ne
    | right i₀ =>
      rw [eq_of_base (colour_right i₀) i i']
  isHecke_eq_false a b h hb := by
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        exact (isHecke_left a).trans (F.isHecke_eq_false a b (index_left_eq.1 h)
          ((isHecke_left b).symm.trans hb))
      | right j => exact absurd h index_left_ne
    | right i => exact isHecke_right i
  exists_eq_label b hb j := by
    induction b using Fin.addCases with
    | left b =>
      obtain ⟨a, h, i, ha, hi⟩ := F.exists_eq_label b ((isHecke_left b).symm.trans hb)
        (castLabel (colour_left b) j)
      refine ⟨Fin.castAdd s a, index_left_eq.2 h, castLabel (colour_left a).symm i,
        (isHecke_left a).trans ha, (label_left _ _).trans ?_⟩
      exact congrArg (castLabel (colour_left b).symm) hi
    | right i => exact nomatch (isHecke_right i).symm.trans hb
  before := before F
  before_congr b j j' h := by
    induction b using Fin.addCases with
    | left b =>
      funext a a'
      refine propext (before_left.trans (Iff.trans ?_ before_left.symm))
      rw [F.before_congr b _ _ ((cluster_castLabel (colour_left b) j j').2 h)]
    | right i => rw [eq_of_base (colour_right i) j j']
  meets_of_before b j a a' h := by
    induction b using Fin.addCases with
    | left b =>
      obtain ⟨c, c', rfl, rfl, hc⟩ := before_left.1 h
      obtain ⟨hm, hm'⟩ := F.meets_of_before b _ c c' hc
      exact ⟨meets_left.2 ⟨c, rfl, hm⟩, meets_left.2 ⟨c', rfl, hm'⟩⟩
    | right i => exact absurd h not_before_right
  acyclic a h := by
    obtain ⟨c, c', rfl, hc', h⟩ := precedes h
    obtain rfl := Fin.castAdd_injective _ _ hc'
    exact F.acyclic _ h
  before_trans b j a a' a'' h h' := by
    induction b using Fin.addCases with
    | left b =>
      obtain ⟨c, c', rfl, rfl, hc⟩ := before_left.1 h
      obtain ⟨d, d', hd, rfl, hc'⟩ := before_left.1 h'
      obtain rfl := Fin.castAdd_injective _ _ hd
      exact before_left.2 ⟨c, d', rfl, rfl, F.before_trans b _ _ _ _ hc hc'⟩
    | right i => exact absurd h not_before_right
  before_total b j a a' h h' hne := by
    induction b using Fin.addCases with
    | left b =>
      obtain ⟨c, rfl, hc⟩ := meets_left.1 h
      obtain ⟨c', rfl, hc'⟩ := meets_left.1 h'
      exact (F.before_total b _ c c' hc hc' fun e => hne (congrArg _ e)).imp
        (fun h => before_left.2 ⟨c, c', rfl, rfl, h⟩) fun h => before_left.2 ⟨c', c, rfl, rfl, h⟩
    | right i =>
      obtain ⟨ha, hb, -⟩ := h
      induction a using Fin.addCases with
      | left a => exact absurd hb index_left_ne
      | right i' => exact nomatch (isHecke_right i').symm.trans ha

lemma withBaseMap_id : withBaseMap (𝟙 P) (some : Fin s → Option (Fin s)) = 𝟙 (withBase P s) := by
  have hi : index (𝟙 P) (some : Fin s → Option (Fin s)) = some := by
    funext a
    induction a using Fin.addCases with
    | left a => exact index_left_eq.2 rfl
    | right i => exact index_right_eq.2 rfl
  refine factorisation_hom_ext hi (fun a b h h' i => ?_) fun b j a a' _ _ hlt => ?_
  · obtain rfl : a = b := Option.some_injective _ h'
    induction a using Fin.addCases with
    | left a => exact label_left h i
    | right i₀ => exact eq_of_base (colour_right i₀) _ _
  · change before (𝟙 P) b j a a' at hlt
    induction b using Fin.addCases with
    | left b =>
      obtain ⟨_, _, _, _, h⟩ := before_left.1 hlt
      exact h
    | right i => exact not_before_right hlt

lemma withBaseMap_comp (F : P ⟶ Q) (σ : Fin s → Option (Fin t)) (G : Q ⟶ R)
    (τ : Fin t → Option (Fin r)) :
    withBaseMap (F ≫ G) (fun i => (σ i).bind τ) = withBaseMap F σ ≫ withBaseMap G τ := by
  have hi : index (F ≫ G) (fun i => (σ i).bind τ) = fun a => (index F σ a).bind (index G τ) := by
    funext a
    induction a using Fin.addCases with
    | left a =>
      rw [index_left, index_left]
      change ((F.index a).bind G.index).map _ = _
      rcases F.index a with _ | b
      · rfl
      · exact (index_left (F := G) (σ := τ) b).symm
    | right i =>
      rw [index_right, index_right]
      rcases σ i with _ | j
      · rfl
      · exact (index_right (F := G) (σ := τ) j).symm
  refine factorisation_hom_ext hi (fun a c h h' i => ?_) fun c j a a' ha ha' hlt => ⟨ha, ha', ?_⟩
  · obtain ⟨b, hb, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h'
    refine Eq.trans ?_ (FactorisationOperad.compLabel_eq (withBaseMap F σ) (withBaseMap G τ) hb hc
      i).symm
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        induction c using Fin.addCases with
        | left c =>
          refine (label_left (F := F ≫ G) (σ := fun i => (σ i).bind τ) h i).trans
            (Eq.trans ?_ (((label_left hc _).trans (congrArg
            (fun k => castLabel (colour_left c).symm (G.label b c (index_left_eq.1 hc)
              (castLabel (colour_left b) k))) (label_left hb i))).symm))
          exact congrArg (castLabel (colour_left c).symm) (FactorisationOperad.compLabel_eq F G
            (index_left_eq.1 hb) (index_left_eq.1 hc) _)
        | right j => exact absurd hc index_left_ne
      | right j => exact absurd hb index_left_ne
    | right i₀ =>
      induction b using Fin.addCases with
      | left b => exact absurd hb index_right_ne
      | right j =>
        induction c using Fin.addCases with
        | left c => exact absurd hc index_right_ne
        | right k => exact eq_of_base (colour_right k) _ _
  · change before (F ≫ G) c j a a' at hlt
    induction c using Fin.addCases with
    | right i => exact absurd hlt not_before_right
    | left c =>
      obtain ⟨a, a', rfl, rfl, -, -, h⟩ := before_left.1 hlt
      rcases h with ⟨b, hc, i, hb, hb', hi, h⟩ | ⟨b, b', hb, hb', h⟩
      · refine Or.inl ⟨Fin.castAdd t b, index_left_eq.2 hc, castLabel (colour_left b).symm i,
          index_left_eq.2 hb, index_left_eq.2 hb', ?_, before_left.2 ⟨a, a', rfl, rfl, h⟩⟩
        refine (cluster_castLabel (colour_left c) _ _).1 ?_
        exact (congrArg (fun k => (R.colour c).cluster (castLabel (colour_left c) k)
          (castLabel (colour_left c) j)) (label_left (index_left_eq.2 hc) _)).mpr hi
      · exact Or.inr ⟨Fin.castAdd t b, Fin.castAdd t b', index_left_eq.2 hb, index_left_eq.2 hb',
          before_left.2 ⟨b, b', rfl, rfl, h⟩⟩

namespace ScalarsAsColours

variable {X Y Z : HeckeActionOperad.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The scalars that are kept. -/
def scalars (i : Fin X.scalars.card) : Option (Fin Y.scalars.card) :=
  (HeckeActionOperad.Hom.scalars f i).elem?

/-- What acts: a scalar that acts does so at the new label. -/
def act : ∀ a : Fin (X.points.index.card + X.scalars.card),
    Option (((withBase X.points X.scalars.card).colour a).Label → Fin (Y.size + 1)) :=
  Fin.addCases
    (fun a => (HeckeActionOperad.Hom.act f a).map fun l i =>
      (l (castLabel (colour_left a) i)).succ)
    fun i => if HeckeActionOperad.Hom.scalars f i = MarkedPos.marked () then some fun _ => 0
      else none

lemma act_left (a : Fin X.points.index.card) : act f (Fin.castAdd _ a) =
    (HeckeActionOperad.Hom.act f a).map fun l i => (l (castLabel (colour_left a) i)).succ :=
  Fin.addCases_left a

lemma act_right (i : Fin X.scalars.card) : act f (Fin.natAdd _ i) =
    if HeckeActionOperad.Hom.scalars f i = MarkedPos.marked () then some fun _ => 0 else none :=
  Fin.addCases_right i

lemma isSome_act_left {a : Fin X.points.index.card} :
    (act f (Fin.castAdd _ a)).isSome ↔ (HeckeActionOperad.Hom.act f a).isSome := by
  rw [act_left, Option.isSome_map]

lemma isSome_act_right {i : Fin X.scalars.card} : (act f (Fin.natAdd _ i)).isSome ↔
    HeckeActionOperad.Hom.scalars f i = MarkedPos.marked () := by
  rw [act_right]
  split <;> simp [*]

lemma isActingHecke {a : Fin (X.points.index.card + X.scalars.card)} :
    HeckeActionOperad.IsActingHecke (X := ⟨withBase X.points X.scalars.card, MarkedFin.of 0,
        X.size + 1⟩) (Y := ⟨withBase Y.points Y.scalars.card, MarkedFin.of 0, Y.size + 1⟩)
      (act f) a ↔ ∃ c, Fin.castAdd _ c = a ∧
        HeckeActionOperad.IsActingHecke (HeckeActionOperad.Hom.act f) c := by
  induction a using Fin.addCases with
  | left a =>
    refine ⟨fun h => ⟨a, rfl, (isSome_act_left f).1 h.1, (isHecke_left a).symm.trans h.2⟩, ?_⟩
    rintro ⟨c, hc, h⟩
    obtain rfl := Fin.castAdd_injective _ _ hc
    exact ⟨(isSome_act_left f).2 h.1, (isHecke_left c).trans h.2⟩
  | right i =>
    refine iff_of_false (fun h => ?_) fun ⟨c, hc, _⟩ => castAdd_ne_natAdd _ _ hc
    exact nomatch (isHecke_right (P := X.points) i).symm.trans h.2

/-- The map of the labels of the module, which keeps the new one. -/
def label : Fin (X.size + 1) → Fin (Y.size + 1) :=
  Fin.cases 0 fun i => (HeckeActionOperad.Hom.label f i).succ

/-- An operation, with its scalars as base colours. -/
def map : (⟨withBase X.points X.scalars.card, MarkedFin.of 0, X.size + 1⟩ :
    HeckeActionOperad.{w}) ⟶ ⟨withBase Y.points Y.scalars.card, MarkedFin.of 0, Y.size + 1⟩ where
  points := withBaseMap (HeckeActionOperad.Hom.points f) (scalars f)
  scalars := fun i => Fin.elim0 i
  act := act f
  index_of_act a ha := by
    induction a using Fin.addCases with
    | left a =>
      exact (index_left a).trans (congrArg (Option.map _)
        (HeckeActionOperad.Hom.index_of_act f a ((isSome_act_left f).1 ha)))
    | right i =>
      refine (index_right i).trans ?_
      rw [scalars, (isSome_act_right f).1 ha]
      rfl
  cluster_of_act a ha i i' := by
    induction a using Fin.addCases with
    | left a =>
      exact (cluster_castLabel (colour_left a) i i').1
        (HeckeActionOperad.Hom.cluster_of_act f a ((isSome_act_left f).1 ha) _ _)
    | right i₀ => rw [eq_of_base (colour_right i₀) i i']
  label := label f
  before a a' := ∃ c c', Fin.castAdd _ c = a ∧ Fin.castAdd _ c' = a' ∧
    HeckeActionOperad.Hom.before f c c'
  acting_of_before a a' := by
    rintro ⟨c, c', rfl, rfl, h⟩
    obtain ⟨h₁, h₂⟩ := HeckeActionOperad.Hom.acting_of_before f c c' h
    exact ⟨(isActingHecke f).2 ⟨c, rfl, h₁⟩, (isActingHecke f).2 ⟨c', rfl, h₂⟩⟩
  before_irrefl a := by
    rintro ⟨c, c', rfl, hc, h⟩
    obtain rfl := Fin.castAdd_injective _ _ hc
    exact HeckeActionOperad.Hom.before_irrefl f _ h
  before_trans a a' a'' := by
    rintro ⟨c, c', rfl, rfl, h⟩ ⟨d, d', hd, rfl, h'⟩
    obtain rfl := Fin.castAdd_injective _ _ hd
    exact ⟨c, d', rfl, rfl, HeckeActionOperad.Hom.before_trans f _ _ _ h h'⟩
  before_total a a' ha ha' hne := by
    obtain ⟨c, rfl, h⟩ := (isActingHecke f).1 ha
    obtain ⟨c', rfl, h'⟩ := (isActingHecke f).1 ha'
    exact (HeckeActionOperad.Hom.before_total f c c' h h' fun e => hne (congrArg _ e)).imp
      (fun h => ⟨c, c', rfl, rfl, h⟩) fun h => ⟨c', c, rfl, rfl, h⟩

lemma map_id (X : HeckeActionOperad.{w}) : map (𝟙 X) = 𝟙 _ := by
  refine action_hom_ext withBaseMap_id (funext fun i => Fin.elim0 i) (fun a => ?_)
    (funext fun i => ?_) fun a a' _ _ h => ?_
  · induction a using Fin.addCases with
    | left a => exact act_left (𝟙 X) a
    | right i => exact (act_right (𝟙 X) i).trans (if_neg fun h => nomatch h)
  · induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  · obtain ⟨_, _, _, _, h⟩ := h
    exact h

lemma scalars_comp (i : Fin X.scalars.card) :
    scalars (f ≫ g) i = (scalars f i).bind (scalars g) := by
  change ((HeckeActionOperad.Hom.scalars f i).bind (HeckeActionOperad.Hom.scalars g)).elem? = _
  rw [scalars]
  rcases HeckeActionOperad.Hom.scalars f i with _ | _ | j <;> rfl

lemma act_comp (a : Fin (X.points.index.card + X.scalars.card)) :
    act (f ≫ g) a = HeckeActionOperad.compAct (map f) (map g) a := by
  induction a using Fin.addCases with
  | left a =>
    refine (act_left (f ≫ g) a).trans ?_
    change (HeckeActionOperad.compAct f g a).map _ = _
    rcases hb : (HeckeActionOperad.Hom.points f).index a with _ | b
    · rw [HeckeActionOperad.compAct_of_none f g hb,
        HeckeActionOperad.compAct_of_none (map f) (map g)
          ((index_left a).trans (congrArg (Option.map _) hb))]
      refine Eq.trans ?_ (congrArg (Option.map _) (act_left f a)).symm
      rw [Option.map_map, Option.map_map]
      rfl
    · rw [HeckeActionOperad.compAct_of_index f g hb,
        HeckeActionOperad.compAct_of_index (map f) (map g) (index_left_eq.2 hb)]
      refine Eq.trans ?_ (congrArg (Option.map _) (act_left g b)).symm
      rw [Option.map_map, Option.map_map]
      refine congrArg (fun k => Option.map k _) (funext fun l => funext fun i => ?_)
      exact congrArg (fun j => (l (castLabel (colour_left b) j)).succ)
        (label_left (index_left_eq.2 hb) i).symm
  | right i =>
    refine (act_right (f ≫ g) i).trans ?_
    have hc : HeckeActionOperad.Hom.scalars (f ≫ g) i =
      (HeckeActionOperad.Hom.scalars f i).bind (HeckeActionOperad.Hom.scalars g) := rfl
    have hi : (map f).points.index (Fin.natAdd _ i) =
      ((HeckeActionOperad.Hom.scalars f i).elem?).map (Fin.natAdd _) := index_right i
    rcases h : HeckeActionOperad.Hom.scalars f i with _ | _ | j
    · rw [h] at hi hc
      rw [HeckeActionOperad.compAct_of_none (map f) (map g) hi, hc, if_neg fun h => nomatch h]
      refine (congrArg (Option.map _) ((act_right f i).trans (if_neg ?_))).symm
      exact fun h' => nomatch h.symm.trans h'
    · rw [h] at hi hc
      rw [HeckeActionOperad.compAct_of_none (map f) (map g) hi, hc]
      refine Eq.trans ?_ (congrArg (Option.map _) ((act_right f i).trans (if_pos h))).symm
      rfl
    · rw [h] at hi hc
      rw [HeckeActionOperad.compAct_of_index (map f) (map g) hi, hc]
      refine Eq.trans ?_ (congrArg (Option.map _) (act_right g j)).symm
      change (if HeckeActionOperad.Hom.scalars g j = MarkedPos.marked () then _ else _) = _
      split <;> rfl

lemma map_comp : map (f ≫ g) = map f ≫ map g := by
  refine action_hom_ext ?_ (funext fun i => Fin.elim0 i) (act_comp f g) (funext fun i => ?_)
    fun a a' ha ha' h => ⟨ha, ha', ?_⟩
  · exact (congrArg (withBaseMap _) (funext (scalars_comp f g))).trans (withBaseMap_comp _ _ _ _)
  · induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  · obtain ⟨a, a', rfl, rfl, -, -, h⟩ := h
    rcases h with ⟨h₁, h₂, h⟩ | ⟨h₁, h₂⟩ | ⟨b, b', hb, hb', h⟩
    · exact Or.inl ⟨(isSome_act_left f).2 h₁, (isSome_act_left f).2 h₂, a, a', rfl, rfl, h⟩
    · exact Or.inr (Or.inl ⟨(isSome_act_left f).2 h₁, fun h => h₂ ((isSome_act_left f).1 h)⟩)
    · refine Or.inr (Or.inr ⟨Fin.castAdd _ b, Fin.castAdd _ b', index_left_eq.2 hb,
        index_left_eq.2 hb', ?_⟩)
      rcases h with h | ⟨rfl, j, h⟩
      · exact Or.inl ⟨b, b', rfl, rfl, h⟩
      · exact Or.inr ⟨rfl, castLabel (colour_left b).symm j, before_left.2 ⟨a, a', rfl, rfl, h⟩⟩

end ScalarsAsColours

/-- **Scalars as base colours**: a scalar colour becomes a base colour with one label, and the
module has a further label, at which these colours act. -/
def scalarsAsColours : HeckeActionOperad.{w} ⥤ PlainOperator.{w} where
  obj X := ⟨withBase X.points X.scalars.card, X.size + 1⟩
  map f := ScalarsAsColours.map f
  map_id := ScalarsAsColours.map_id
  map_comp f g := ScalarsAsColours.map_comp f g

end SatakeTheory
