import Canon.LanglandsStatement.HeckeActionOperad.Composition

/-!
# The module as a colour

A module with a non-empty set of labels becomes a Hecke colour of the factorisation operad, put
before the other colours: what acted on the module is now convolved with it, the module coming
first.  This is functorial for the operations that reach all labels of the module.

## Main definitions

* `SatakeTheory.withModule P m`: the colours `P` with a further first one, with `m + 1` labels.
* `SatakeTheory.withModuleMap`: its maps.
* `SatakeTheory.actFirst`: the further colour acts on a module without labels.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

namespace SatakeTheory

/-- Maps of colours with the same positions and labels are equal as soon as the order of one implies
that of the other, the orders being total. -/
lemma factorisation_hom_ext {X Y : FactorisationOperad.{w}} {f g : FactorisationOperad.Hom X Y}
    (hi : f.index = g.index) (hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i)
    (hb : ∀ b j a a', FactorisationOperad.Meets g.index g.label b j a →
      FactorisationOperad.Meets g.index g.label b j a' → f.before b j a a' → g.before b j a a') :
    f = g := by
  have hm : ∀ {b j a}, FactorisationOperad.Meets f.index f.label b j a ↔
      FactorisationOperad.Meets g.index g.label b j a := by
    intro b j a
    refine and_congr_right fun _ => ⟨fun ⟨h, i, hj⟩ => ?_, fun ⟨h, i, hj⟩ => ?_⟩
    · have h' := (congrFun hi a).symm.trans h
      exact ⟨h', i, (congrArg (fun k => (Y.colour b).cluster k j) (hl a b h h' i)).mp hj⟩
    · have h' := (congrFun hi a).trans h
      exact ⟨h', i, (congrArg (fun k => (Y.colour b).cluster k j) (hl a b h' h i)).mpr hj⟩
  refine FactorisationOperad.Hom.ext_of hi hl fun b j a a' => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ha, ha'⟩ := f.meets_of_before b j a a' h
    exact hb b j a a' (hm.1 ha) (hm.1 ha') h
  · obtain ⟨ha, ha'⟩ := g.meets_of_before b j a a' h
    refine (f.before_total b j a a' (hm.2 ha) (hm.2 ha') ?_).resolve_right fun h' =>
      g.before_irrefl b j a (g.before_trans b j a a' a h (hb b j a' a ha' ha h'))
    rintro rfl
    exact g.before_irrefl b j a h

/-- Operations with the same parts are equal as soon as the order of one implies that of the
other. -/
lemma action_hom_ext {X Y : HeckeActionOperad.{w}} {f g : HeckeActionOperad.Hom X Y}
    (hp : f.points = g.points) (hs : f.scalars = g.scalars) (ha : ∀ a, f.act a = g.act a)
    (hl : f.label = g.label) (hb : ∀ a a', HeckeActionOperad.IsActingHecke g.act a →
      HeckeActionOperad.IsActingHecke g.act a' → f.before a a' → g.before a a') : f = g := by
  have hm : f.act = g.act := funext ha
  refine HeckeActionOperad.Hom.ext_of hp hs ha hl fun a a' => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := f.acting_of_before a a' h
    exact hb a a' (hm ▸ h₁) (hm ▸ h₂) h
  · obtain ⟨h₁, h₂⟩ := g.acting_of_before a a' h
    refine (f.before_total a a' (hm ▸ h₁) (hm ▸ h₂) ?_).resolve_right fun h' =>
      g.before_irrefl a (g.before_trans a a' a h (hb a' a h₂ h₁ h'))
    rintro rfl
    exact g.before_irrefl a h

/-- A tuple of colours with a further first one, of Hecke kind with `m + 1` labels in one
cluster. -/
def withModule (P : FactorisationOperad.{w}) (m : ℕ) : FactorisationOperad.{w} where
  index := FinPtd.of (P.index.card + 1)
  colour := Fin.cons (FactorisationColour.whole m true) P.colour

namespace WithModule

variable {P Q R : FactorisationOperad.{w}} {S T U : MarkedFin.{w} Unit} {l m n : ℕ}
  (f : (⟨P, S, m + 1⟩ : HeckeActionOperad.{w}) ⟶ ⟨Q, T, n + 1⟩)
  (g : (⟨Q, T, n + 1⟩ : HeckeActionOperad.{w}) ⟶ ⟨R, U, l + 1⟩)

/-- The map of positions: what acts on the module goes to it. -/
def index : Fin (P.index.card + 1) → Option (Fin (Q.index.card + 1)) :=
  Fin.cons (some 0) fun a => if (f.act a).isSome then some 0 else (f.points.index a).map Fin.succ

variable {f}

/-- What goes to the module acts. -/
lemma isSome_act {a : Fin P.index.card} (h : index f a.succ = some 0) : (f.act a).isSome := by
  change (if (f.act a).isSome then some 0 else (f.points.index a).map Fin.succ) = some 0 at h
  split at h
  · assumption
  · obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.1 h
    exact absurd hb (Fin.succ_ne_zero b)

/-- The other colours go where they went. -/
lemma index_eq {a : Fin P.index.card} {b : Fin Q.index.card} (h : index f a.succ = some b.succ) :
    f.points.index a = some b := by
  change (if (f.act a).isSome then some 0 else (f.points.index a).map Fin.succ) = some b.succ at h
  split at h
  · exact absurd (Option.some_injective _ h).symm (Fin.succ_ne_zero b)
  · obtain ⟨c, hc, hb⟩ := Option.map_eq_some_iff.1 h
    rw [hc, Fin.succ_injective _ hb]

lemma index_of_act {a : Fin P.index.card} (h : (f.act a).isSome) : index f a.succ = some 0 :=
  if_pos h

lemma index_of_index {a : Fin P.index.card} {b : Fin Q.index.card}
    (h : f.points.index a = some b) : index f a.succ = some b.succ :=
  (if_neg (HeckeActionOperad.not_isSome_act f h)).trans (congrArg (Option.map Fin.succ) h)

lemma index_of_none {a : Fin P.index.card} (h : ¬ (f.act a).isSome)
    (h' : f.points.index a = none) : index f a.succ = none :=
  (if_neg h).trans (congrArg (Option.map Fin.succ) h')

lemma zero_of_index {b : Fin (Q.index.card + 1)} (h : index f 0 = some b) : b = 0 :=
  (Option.some_injective _ h).symm

variable (f)

/-- The maps of labels. -/
def label : ∀ (a : Fin (P.index.card + 1)) (b : Fin (Q.index.card + 1)), index f a = some b →
    ((withModule P m).colour a).Label → ((withModule Q n).colour b).Label :=
  Fin.cases
    (Fin.cases (fun _ => f.label) fun _ h => absurd (zero_of_index h) (Fin.succ_ne_zero _))
    fun a => Fin.cases (fun h => (f.act a).get (isSome_act h)) fun b h =>
      f.points.label a b (index_eq h)

/-- The order: the module comes first. -/
def before : ∀ b : Fin (Q.index.card + 1), ((withModule Q n).colour b).Label →
    Fin (P.index.card + 1) → Fin (P.index.card + 1) → Prop :=
  Fin.cases (fun _ => Fin.cases (Fin.cases False fun a => HeckeActionOperad.IsActingHecke f.act a)
      fun a => Fin.cases False (f.before a))
    fun b j => Fin.cases (fun _ => False) fun a => Fin.cases False (f.points.before b j a)

variable {f} in
/-- The order of everything together has no cycle: a path stays in the factorisation part or among
what acts. -/
lemma before_cases {a a' : Fin (P.index.card + 1)}
    (h : Relation.TransGen (fun a a' => ∃ b j, before f b j a a') a a') :
    ∃ c', a' = Fin.succ c' ∧ (a = 0 ∧ (f.act c').isSome ∨ ∃ c, a = Fin.succ c ∧
      (f.before c c' ∨ Relation.TransGen f.points.Precedes c c')) := by
  have step : ∀ {a a'}, (∃ b j, before f b j a a') → ∃ c', a' = Fin.succ c' ∧
      (a = 0 ∧ (f.act c').isSome ∨ ∃ c, a = Fin.succ c ∧
        (f.before c c' ∨ f.points.Precedes c c')) := by
    rintro a a' ⟨b, j, h⟩
    induction b using Fin.cases with
    | zero =>
      induction a using Fin.cases with
      | zero =>
        induction a' using Fin.cases with
        | zero => exact h.elim
        | succ c' => exact ⟨c', rfl, Or.inl ⟨rfl, h.1⟩⟩
      | succ c =>
        induction a' using Fin.cases with
        | zero => exact h.elim
        | succ c' => exact ⟨c', rfl, Or.inr ⟨c, rfl, Or.inl h⟩⟩
    | succ b =>
      induction a using Fin.cases with
      | zero => exact h.elim
      | succ c =>
        induction a' using Fin.cases with
        | zero => exact h.elim
        | succ c' => exact ⟨c', rfl, Or.inr ⟨c, rfl, Or.inr ⟨b, j, h⟩⟩⟩
  have none_of : ∀ {c c'}, f.points.Precedes c c' → ¬ (f.act c).isSome ∧ ¬ (f.act c').isSome := by
    rintro c c' ⟨b, j, h⟩
    obtain ⟨⟨-, hb, -⟩, -, hb', -⟩ := f.points.meets_of_before b j c c' h
    exact ⟨HeckeActionOperad.not_isSome_act f hb, HeckeActionOperad.not_isSome_act f hb'⟩
  induction h with
  | single h =>
    obtain ⟨c', rfl, h | ⟨c, rfl, h | h⟩⟩ := step h
    · exact ⟨c', rfl, Or.inl h⟩
    · exact ⟨c', rfl, Or.inr ⟨c, rfl, Or.inl h⟩⟩
    · exact ⟨c', rfl, Or.inr ⟨c, rfl, Or.inr (.single h)⟩⟩
  | tail _ h ih =>
    obtain ⟨c, rfl, ih⟩ := ih
    obtain ⟨c', rfl, ⟨h, -⟩ | ⟨_, hc, h⟩⟩ := step h
    · exact absurd h (Fin.succ_ne_zero c)
    obtain rfl := Fin.succ_injective _ hc
    refine ⟨c', rfl, ?_⟩
    rcases ih with ⟨ha, hact⟩ | ⟨c₀, ha, ih | ih⟩
    · rcases h with h | h
      · exact Or.inl ⟨ha, (f.acting_of_before _ _ h).2.1⟩
      · exact absurd hact (none_of h).1
    · rcases h with h | h
      · exact Or.inr ⟨c₀, ha, Or.inl (f.before_trans _ _ _ ih h)⟩
      · exact absurd (f.acting_of_before _ _ ih).2.1 (none_of h).1
    · rcases h with h | h
      · obtain ⟨_, -, hl⟩ := Relation.TransGen.tail'_iff.1 ih
        exact absurd (f.acting_of_before _ _ h).1.1 (none_of hl).2
      · exact Or.inr ⟨c₀, ha, Or.inr (ih.tail h)⟩

end WithModule

open WithModule

variable {P Q R : FactorisationOperad.{w}} {S T U : MarkedFin.{w} Unit} {l m n : ℕ}

/-- An operation that reaches all labels of the module, with the module as a colour. -/
def withModuleMap (f : (⟨P, S, m + 1⟩ : HeckeActionOperad.{w}) ⟶ ⟨Q, T, n + 1⟩)
    (hf : Function.Surjective f.label) : withModule P m ⟶ withModule Q n where
  index := index f
  label := label f
  reflects a b h i i' hi := by
    induction a using Fin.cases with
    | zero => trivial
    | succ a =>
      induction b using Fin.cases with
      | zero => exact f.cluster_of_act a (isSome_act h) i i'
      | succ b => exact f.points.reflects a b (index_eq h) i i' hi
  isHecke_eq_false a b h hb := by
    induction b using Fin.cases with
    | zero => exact nomatch hb
    | succ b =>
      induction a using Fin.cases with
      | zero => exact absurd (zero_of_index h) (Fin.succ_ne_zero b)
      | succ a => exact f.points.isHecke_eq_false a b (index_eq h) hb
  exists_eq_label b hb j := by
    induction b using Fin.cases with
    | zero =>
      obtain ⟨i, hi⟩ := hf j
      exact ⟨(0 : Fin (P.index.card + 1)), rfl, i, rfl, hi⟩
    | succ b =>
      obtain ⟨a, h, i, ha, hi⟩ := f.points.exists_eq_label b hb j
      exact ⟨a.succ, index_of_index h, i, ha, hi⟩
  before := before f
  before_congr b j j' h := by
    induction b using Fin.cases with
    | zero => rfl
    | succ b =>
      funext a a'
      induction a using Fin.cases with
      | zero => rfl
      | succ a =>
        induction a' using Fin.cases with
        | zero => rfl
        | succ a' => exact congrFun₂ (f.points.before_congr b j j' h) a a'
  meets_of_before b j a a' h := by
    induction b using Fin.cases with
    | zero =>
      have hm : ∀ c, HeckeActionOperad.IsActingHecke f.act c →
          FactorisationOperad.Meets (X := withModule P m) (Y := withModule Q n) (index f) (label f)
            (0 : Fin (Q.index.card + 1)) j c.succ := fun c hc =>
        ⟨hc.2, index_of_act hc.1, ⟨0, Nat.succ_pos _⟩, trivial⟩
      induction a using Fin.cases with
      | zero =>
        induction a' using Fin.cases with
        | zero => exact h.elim
        | succ c' => exact ⟨⟨rfl, rfl, ⟨0, Nat.succ_pos _⟩, trivial⟩, hm c' h⟩
      | succ c =>
        induction a' using Fin.cases with
        | zero => exact h.elim
        | succ c' => exact ⟨hm c (f.acting_of_before _ _ h).1, hm c' (f.acting_of_before _ _ h).2⟩
    | succ b =>
      induction a using Fin.cases with
      | zero => exact h.elim
      | succ c =>
        induction a' using Fin.cases with
        | zero => exact h.elim
        | succ c' =>
          obtain ⟨⟨hc, hb, i, hi⟩, hc', hb', i', hi'⟩ := f.points.meets_of_before b j c c' h
          exact ⟨⟨hc, index_of_index hb, i, hi⟩, hc', index_of_index hb', i', hi'⟩
  acyclic a h := by
    obtain ⟨c', rfl, ⟨h, -⟩ | ⟨c, hc, h⟩⟩ := before_cases h
    · exact Fin.succ_ne_zero c' h
    · obtain rfl := Fin.succ_injective _ hc
      rcases h with h | h
      · exact f.before_irrefl _ h
      · exact f.points.acyclic _ h
  before_trans b j a₁ a₂ a₃ h h' := by
    induction b using Fin.cases with
    | zero =>
      induction a₃ using Fin.cases with
      | zero => induction a₂ using Fin.cases <;> exact h'.elim
      | succ c₃ =>
        induction a₂ using Fin.cases with
        | zero => induction a₁ using Fin.cases <;> exact h.elim
        | succ c₂ =>
          induction a₁ using Fin.cases with
          | zero => exact (f.acting_of_before _ _ h').2
          | succ c₁ => exact f.before_trans _ _ _ h h'
    | succ b =>
      induction a₃ using Fin.cases with
      | zero => induction a₂ using Fin.cases <;> exact h'.elim
      | succ c₃ =>
        induction a₂ using Fin.cases with
        | zero => exact h'.elim
        | succ c₂ =>
          induction a₁ using Fin.cases with
          | zero => exact h.elim
          | succ c₁ => exact f.points.before_trans b j _ _ _ h h'
  before_total b j a a' h h' hne := by
    induction b using Fin.cases with
    | zero =>
      have hm : ∀ c : Fin P.index.card, FactorisationOperad.Meets (X := withModule P m)
          (Y := withModule Q n) (index f) (label f)
            (0 : Fin (Q.index.card + 1)) j c.succ → HeckeActionOperad.IsActingHecke f.act c :=
        fun c hc => ⟨isSome_act hc.2.choose, hc.1⟩
      induction a using Fin.cases with
      | zero =>
        induction a' using Fin.cases with
        | zero => exact absurd rfl hne
        | succ c' => exact Or.inl (hm c' h')
      | succ c =>
        induction a' using Fin.cases with
        | zero => exact Or.inr (hm c h)
        | succ c' => exact f.before_total c c' (hm c h) (hm c' h') fun e => hne (congrArg _ e)
    | succ b =>
      induction a using Fin.cases with
      | zero => exact absurd (zero_of_index h.2.choose) (Fin.succ_ne_zero b)
      | succ c =>
        induction a' using Fin.cases with
        | zero => exact absurd (zero_of_index h'.2.choose) (Fin.succ_ne_zero b)
        | succ c' =>
          obtain ⟨hc, hb, i, hi⟩ := h
          obtain ⟨hc', hb', i', hi'⟩ := h'
          exact f.points.before_total b j c c' ⟨hc, index_eq hb, i, hi⟩
            ⟨hc', index_eq hb', i', hi'⟩ fun e => hne (congrArg _ e)

lemma withModuleMap_id (h : Function.Surjective (𝟙 (⟨P, S, m + 1⟩ : HeckeActionOperad.{w}) :
    HeckeActionOperad.Hom _ _).label) :
    withModuleMap (𝟙 (⟨P, S, m + 1⟩ : HeckeActionOperad.{w})) h = 𝟙 (withModule P m) := by
  refine FactorisationOperad.Hom.ext_of (funext fun a => ?_) (fun a b h h' i => ?_)
    fun b j a a' => ?_
  · induction a using Fin.cases with
    | zero => rfl
    | succ a => rfl
  · obtain rfl : a = b := Option.some_injective _ h'
    induction a using Fin.cases with
    | zero => rfl
    | succ a => rfl
  · refine iff_false_right (fun h => h) |>.2 fun h => ?_
    induction b using Fin.cases with
    | zero =>
      induction a using Fin.cases with
      | zero =>
        induction a' using Fin.cases with
        | zero => exact h
        | succ a' => exact nomatch h.1
      | succ a =>
        induction a' using Fin.cases with
        | zero => exact h
        | succ a' => exact h
    | succ b =>
      induction a using Fin.cases with
      | zero => exact h
      | succ a =>
        induction a' using Fin.cases with
        | zero => exact h
        | succ a' => exact h

variable (f : (⟨P, S, m + 1⟩ : HeckeActionOperad.{w}) ⟶ ⟨Q, T, n + 1⟩)
  (g : (⟨Q, T, n + 1⟩ : HeckeActionOperad.{w}) ⟶ ⟨R, U, l + 1⟩)

lemma WithModule.index_comp (a : Fin (P.index.card + 1)) :
    WithModule.index (f ≫ g) a = (WithModule.index f a).bind (WithModule.index g) := by
  induction a using Fin.cases with
  | zero => rfl
  | succ a =>
    by_cases ha : (f.act a).isSome
    · rw [index_of_act ha, index_of_act ((HeckeActionOperad.isSome_compAct f g a).2 (Or.inl ha))]
      rfl
    rcases hb : f.points.index a with _ | b
    · have hn : ¬ (HeckeActionOperad.compAct f g a).isSome := fun h => by
        rcases (HeckeActionOperad.isSome_compAct f g a).1 h with h | ⟨b, hb', -⟩
        · exact ha h
        · cases hb.symm.trans hb'
      rw [index_of_none ha hb]
      refine (if_neg hn).trans ?_
      change Option.map _ ((f.points.index a).bind g.points.index) = _
      rw [hb]
      rfl
    · rw [index_of_index hb, Option.bind_some]
      by_cases hg : (g.act b).isSome
      · rw [index_of_act hg,
          index_of_act ((HeckeActionOperad.isSome_compAct f g a).2 (Or.inr ⟨b, hb, hg⟩))]
      · have hn : ¬ (HeckeActionOperad.compAct f g a).isSome := fun h => by
          rcases (HeckeActionOperad.isSome_compAct f g a).1 h with h | ⟨b', hb', h⟩
          · exact ha h
          · obtain rfl := Option.some_injective _ (hb.symm.trans hb')
            exact hg h
        refine (if_neg hn).trans (Eq.trans ?_ (if_neg hg).symm)
        change Option.map _ ((f.points.index a).bind g.points.index) = _
        rw [hb]
        rfl

lemma WithModule.label_comp {a : Fin (P.index.card + 1)} {b : Fin (Q.index.card + 1)}
    {c : Fin (R.index.card + 1)} (hb : index f a = some b) (hc : index g b = some c)
    (h : index (f ≫ g) a = some c) (i : ((withModule P m).colour a).Label) :
    label (f ≫ g) a c h i = label g b c hc (label f a b hb i) := by
  induction a using Fin.cases with
  | zero =>
    obtain rfl := zero_of_index hb
    obtain rfl := zero_of_index hc
    rfl
  | succ a =>
    induction b using Fin.cases with
    | zero =>
      obtain rfl := zero_of_index hc
      have ha := isSome_act hb
      refine congrFun (f := (HeckeActionOperad.compAct f g a).get (isSome_act h))
        (g := fun j => g.label ((f.act a).get ha j))
        (Option.some_injective _ ((Option.some_get _).trans ?_)) i
      rw [HeckeActionOperad.compAct_of_none f g (f.index_of_act a ha),
        ← congrArg (Option.map _) (Option.some_get ha)]
      rfl
    | succ b =>
      have hb' := index_eq hb
      induction c using Fin.cases with
      | zero =>
        have hgb := isSome_act hc
        refine congrFun (f := (HeckeActionOperad.compAct f g a).get (isSome_act h))
          (g := fun j => (g.act b).get hgb (f.points.label a b hb' j))
          (Option.some_injective _ ((Option.some_get _).trans ?_)) i
        rw [HeckeActionOperad.compAct_of_index f g hb',
          ← congrArg (Option.map _) (Option.some_get hgb)]
        rfl
      | succ c => exact FactorisationOperad.Hom.comp_label f.points g.points hb' (index_eq hc) i

lemma withModuleMap_comp (hf : Function.Surjective f.label) (hg : Function.Surjective g.label)
    (h : Function.Surjective (f ≫ g : HeckeActionOperad.Hom _ _).label) :
    withModuleMap (f ≫ g) h = withModuleMap f hf ≫ withModuleMap g hg := by
  have hi : (withModuleMap (f ≫ g) h).index =
      (withModuleMap f hf).index ≫ (withModuleMap g hg).index :=
    funext (WithModule.index_comp f g)
  have hl : ∀ a b h₁ h₂ i, (withModuleMap (f ≫ g) h).label a b h₁ i =
      (withModuleMap f hf ≫ withModuleMap g hg : FactorisationOperad.Hom _ _).label a b h₂ i := by
    intro a b h₁ h₂ i
    obtain ⟨c, hc, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h₂
    exact (WithModule.label_comp f g hc hb h₁ i).trans
      (FactorisationOperad.Hom.comp_label (withModuleMap f hf) (withModuleMap g hg) hc hb i).symm
  refine factorisation_hom_ext hi hl fun b j a a' ha ha' hlt => ⟨ha, ha', ?_⟩
  induction b using Fin.cases with
  | zero =>
    induction a' using Fin.cases with
    | zero => induction a using Fin.cases <;> exact hlt.elim
    | succ a' =>
      induction a using Fin.cases with
      | zero =>
        rcases HeckeActionOperad.acting_comp f g hlt with hs | ⟨b, hb, hs⟩
        · exact Or.inl ⟨(0 : Fin (Q.index.card + 1)), rfl, ⟨0, Nat.succ_pos _⟩, rfl,
            index_of_act hs.1, trivial, hs⟩
        · exact Or.inr ⟨(0 : Fin (Q.index.card + 1)), b.succ, rfl, index_of_index hb, hs⟩
      | succ a =>
        obtain ⟨hka, hka', ⟨s, s', hlt⟩ | ⟨s, n'⟩ | ⟨b, b', hb, hb', hlt | ⟨rfl, i, hlt⟩⟩⟩ := hlt
        · exact Or.inl ⟨(0 : Fin (Q.index.card + 1)), rfl, ⟨0, Nat.succ_pos _⟩, index_of_act s,
            index_of_act s', trivial, hlt⟩
        · obtain ⟨b', hb', hs⟩ := (HeckeActionOperad.acting_comp f g hka').resolve_left
            fun hs => n' hs.1
          exact Or.inr ⟨(0 : Fin (Q.index.card + 1)), b'.succ, index_of_act s, index_of_index hb',
            hs⟩
        · exact Or.inr ⟨b.succ, b'.succ, index_of_index hb, index_of_index hb', hlt⟩
        · obtain ⟨b', hb₁, hs⟩ := (HeckeActionOperad.acting_comp f g hka).resolve_left
            fun hs => HeckeActionOperad.not_isSome_act f hb hs.1
          obtain rfl := Option.some_injective _ (hb₁.symm.trans hb)
          exact Or.inl ⟨b'.succ, index_of_act hs.1, i, index_of_index hb, index_of_index hb',
            trivial, hlt⟩
  | succ c =>
    induction a using Fin.cases with
    | zero => exact hlt.elim
    | succ a =>
      induction a' using Fin.cases with
      | zero => exact hlt.elim
      | succ a' =>
        obtain ⟨-, -, ⟨b, hc, i, hb, hb', hcl, hlt⟩ | ⟨b, b', hb, hb', hlt⟩⟩ := hlt
        · exact Or.inl ⟨b.succ, index_of_index hc, i, index_of_index hb, index_of_index hb', hcl,
            hlt⟩
        · exact Or.inr ⟨b.succ, b'.succ, index_of_index hb, index_of_index hb', hlt⟩

/-- The map of colours that forgets the first one. -/
def forgetFirst (P : FactorisationOperad.{w}) (m : ℕ) : withModule P m ⟶ P where
  index := Fin.cons (α := fun _ => Option (Fin P.index.card)) none some
  label := Fin.cases (fun _ h => nomatch h) (FactorisationOperad.Hom.id P).label
  reflects := Fin.cases (fun _ h => nomatch h) (FactorisationOperad.Hom.id P).reflects
  isHecke_eq_false := Fin.cases (fun _ h => nomatch h)
    (FactorisationOperad.Hom.id P).isHecke_eq_false
  exists_eq_label b hb j := ⟨b.succ, rfl, j, hb, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic a h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b j a a' := by
    rintro ⟨-, h, -⟩ ⟨-, h', -⟩ hne
    induction a using Fin.cases with
    | zero => exact nomatch h
    | succ a =>
      induction a' using Fin.cases with
      | zero => exact nomatch h'
      | succ a' => exact absurd (congrArg Fin.succ (Option.some_injective _ (h.trans h'.symm))) hne

/-- Forgetting the module is natural. -/
lemma withModuleMap_forgetFirst (hf : Function.Surjective f.label) :
    withModuleMap f hf ≫ forgetFirst Q n = forgetFirst P m ≫ f.points := by
  refine factorisation_hom_ext (funext fun a => ?_) (fun a b h h' i => ?_)
    fun b j a a' ha ha' hlt => ⟨ha, ha', ?_⟩
  · induction a using Fin.cases with
    | zero => rfl
    | succ a =>
      change (WithModule.index f a.succ).bind (Fin.cons none some) = f.points.index a
      rcases hb : f.points.index a with _ | b
      · by_cases h : (f.act a).isSome
        · rw [index_of_act h]
          rfl
        · rw [index_of_none h hb]
          rfl
      · rw [index_of_index hb]
        rfl
  · obtain ⟨c, hc, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h
    induction c using Fin.cases with
    | zero => exact nomatch hb
    | succ c =>
      obtain rfl : c = b := Option.some_injective _ hb
      induction a using Fin.cases with
      | zero => exact nomatch h'
      | succ a =>
        exact (FactorisationOperad.Hom.comp_label (withModuleMap f hf) (forgetFirst Q n) hc hb
          i).trans (FactorisationOperad.Hom.comp_label (forgetFirst P m) f.points (b := a) rfl h'
            i).symm
  · obtain ⟨-, -, ⟨c, hc, i, -, -, hcl, hlt⟩ | ⟨_, _, _, _, h⟩⟩ := hlt
    · induction c using Fin.cases with
      | zero => exact nomatch hc
      | succ c =>
        obtain rfl : c = b := Option.some_injective _ hc
        induction a using Fin.cases with
        | zero => exact hlt.elim
        | succ a =>
          induction a' using Fin.cases with
          | zero => exact hlt.elim
          | succ a' =>
            exact Or.inr ⟨a, a', rfl, rfl, f.points.before_congr c i j hcl ▸ hlt⟩
    · exact h.elim

/-- The first colour acts on the module without labels. -/
def actFirst (P : FactorisationOperad.{w}) (m : ℕ) :
    (⟨withModule P m, MarkedFin.of 0, 0⟩ : HeckeActionOperad.{w}) ⟶ ⟨P, MarkedFin.of 0, m + 1⟩ where
  points := forgetFirst P m
  scalars := fun i => Fin.elim0 i
  act := Fin.cases (some fun i => i) fun _ => none
  index_of_act := Fin.cases (fun _ => rfl) fun _ h => nomatch h
  cluster_of_act := Fin.cases (fun _ _ _ => trivial) fun _ h => nomatch h
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' h h' hne := by
    induction a using Fin.cases with
    | zero =>
      induction a' using Fin.cases with
      | zero => exact absurd rfl hne
      | succ a' => exact nomatch h'.1
    | succ a => exact nomatch h.1

/-- Acting on the module without labels is natural. -/
lemma ofPoints_comp_actFirst (f : (⟨P, MarkedFin.of 0, m + 1⟩ : HeckeActionOperad.{w}) ⟶
    ⟨Q, MarkedFin.of 0, n + 1⟩) (hf : Function.Surjective f.label) :
    HeckeActionOperad.ofPoints (withModuleMap f hf) id ≫ actFirst Q n = actFirst P m ≫ f := by
  let F := HeckeActionOperad.ofPoints (withModuleMap f hf) (id : Fin 0 → Fin 0)
  refine action_hom_ext (withModuleMap_forgetFirst f hf) (funext fun i => Fin.elim0 i) (fun a => ?_)
    (funext fun i => Fin.elim0 i) fun a a' ha ha' hlt => ⟨ha, ha', ?_⟩
  · change HeckeActionOperad.compAct F (actFirst Q n) a =
      HeckeActionOperad.compAct (actFirst P m) f a
    induction a using Fin.cases with
    | zero =>
      exact (HeckeActionOperad.compAct_of_index F (actFirst Q n) (a := (0 : Fin (P.index.card + 1)))
        (b := (0 : Fin (Q.index.card + 1))) rfl).trans
          (HeckeActionOperad.compAct_of_none (actFirst P m) f
            (a := (0 : Fin (P.index.card + 1))) rfl).symm
    | succ a =>
      refine Eq.trans ?_ (HeckeActionOperad.compAct_of_index (actFirst P m) f (a := a.succ)
        (b := a) rfl).symm
      refine Eq.trans ?_ Option.map_id'.symm
      by_cases h : (f.act a).isSome
      · exact (HeckeActionOperad.compAct_of_index F (actFirst Q n) (a := a.succ)
          (b := (0 : Fin (Q.index.card + 1))) (index_of_act h)).trans (Option.some_get h)
      · refine Eq.trans ?_ (Option.not_isSome_iff_eq_none.1 h).symm
        rcases hb : f.points.index a with _ | b
        · exact HeckeActionOperad.compAct_of_none F (actFirst Q n) (a := a.succ)
            (index_of_none h hb)
        · exact HeckeActionOperad.compAct_of_index F (actFirst Q n) (a := a.succ) (b := b.succ)
            (index_of_index hb)
  · obtain ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', hb, hb', h | ⟨rfl, j, h⟩⟩⟩ := hlt
    · exact nomatch h
    · exact nomatch h
    · exact h.elim
    · induction b using Fin.cases with
      | zero =>
        induction a' using Fin.cases with
        | zero => induction a using Fin.cases <;> exact h.elim
        | succ a' =>
          induction a using Fin.cases with
          | zero => exact Or.inr (Or.inl ⟨rfl, fun h => nomatch h⟩)
          | succ a => exact Or.inr (Or.inr ⟨a, a', rfl, rfl, Or.inl h⟩)
      | succ b =>
        induction a using Fin.cases with
        | zero => exact h.elim
        | succ a =>
          rcases (HeckeActionOperad.isSome_compAct (actFirst P m) f a.succ).1 ha.1 with
            h | ⟨c, hc, h⟩
          · exact nomatch h
          · obtain rfl : a = c := Option.some_injective _ hc
            exact absurd h (HeckeActionOperad.not_isSome_act f (index_eq hb))

end SatakeTheory
