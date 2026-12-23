import Canon.Lemmas.SatakeTheory.Existence.Exchange.OrderedOperations

/-!
# Operations from their parts

An operation of the factorisation operad is known from the label to which it sends each label of
its inputs and from a rank of the inputs that its orders follow.  An operation to a tuple of colours
is a family of operations to its colours in which no input is used twice.

## Main definitions and results

* `SatakeTheory.Sends f a i b j`, `SatakeTheory.FollowsRank f o`: labels and ranks.
* `SatakeTheory.hom_ext_of_sends`: equality of operations.
* `SatakeTheory.exists_ofParts`: the operation with given parts.
* `SatakeTheory.epi_of_isHecke`: operations to tuples of Hecke colours are epimorphisms.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {X Y Z : FactorisationOperad.{w}}

/-- The operation `f` sends the label `i` of the input `a` to the label `j` of the output `b`. -/
def Sends (f : X ⟶ Y) (a : Fin X.index.card) (i : (X.colour a).Label) (b : Fin Y.index.card)
    (j : (Y.colour b).Label) : Prop :=
  ∃ h, f.label a b h i = j

theorem Sends.comp {f : X ⟶ Y} {g : Y ⟶ Z} {a : Fin X.index.card} {i : (X.colour a).Label}
    {b : Fin Y.index.card} {j : (Y.colour b).Label} {c : Fin Z.index.card} {l : (Z.colour c).Label}
    (h : Sends f a i b j) (h' : Sends g b j c l) : Sends (f ≫ g) a i c l := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  exact ⟨comp_eq_some h h', compLabel_eq f g h h' i⟩

theorem sends_positionMap (b : Fin Y.index.card) (i : (Y.colour b).Label) (c : Fin 1) :
    Sends (positionMap Y b) b i c i :=
  ⟨positionIndex_self b c, rfl⟩

/-- The labels of an operation are those of its parts. -/
theorem Sends.of_comp_positionMap {f : X ⟶ Y} {a : Fin X.index.card} {i : (X.colour a).Label}
    {b : Fin Y.index.card} {j : (Y.colour b).Label} {c : Fin 1}
    (h : Sends (f ≫ positionMap Y b) a i c j) : Sends f a i b j := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨b', hb, hc⟩ := exists_of_comp_eq_some h
  obtain rfl := eq_of_positionIndex hc
  exact ⟨hb, (compLabel_eq f (positionMap Y b') hb hc i).symm⟩

/-- The orders of the inputs of `f` follow the rank `o`. -/
def FollowsRank (f : X ⟶ Y) (o : Fin X.index.card → ℕ) : Prop :=
  ∀ b j a a', f.before b j a a' → o a < o a'

theorem FollowsRank.comp {f : X ⟶ Y} {g : Y ⟶ Z} {o : Fin X.index.card → ℕ}
    {p : Fin Y.index.card → ℕ} (hf : FollowsRank f o) (hg : FollowsRank g p)
    (h : ∀ a a' b b', f.index a = some b → f.index a' = some b' → p b < p b' → o a < o a') :
    FollowsRank (f ≫ g) o := by
  rintro c j a a' ⟨-, -, ⟨b, -, i, -, -, -, hb⟩ | ⟨b, b', ha, ha', hb⟩⟩
  · exact hf b i a a' hb
  · exact h a a' b b' ha ha' (hg c j b b' hb)

/-- The rank of an operation with at most one input over each output is arbitrary. -/
theorem followsRank_of_injective {f : X ⟶ Y}
    (h : ∀ a a' b, f.index a = some b → f.index a' = some b → a = a')
    (o : Fin X.index.card → ℕ) : FollowsRank f o := fun b j a a' hb => by
  obtain ⟨h₁, h₂⟩ := f.meets_of_before b j a a' hb
  obtain rfl := h a a' b h₁.2.choose h₂.2.choose
  exact absurd hb (f.before_irrefl b j a)

/-- **Operations with the same labels and a common rank are equal.** -/
theorem hom_ext_of_sends {f g : X ⟶ Y} (h : ∀ a i, ∃ b j, Sends f a i b j ∧ Sends g a i b j)
    (o : Fin X.index.card → ℕ) (hf : FollowsRank f o) (hg : FollowsRank g o) : f = g := by
  have hi : f.index = g.index := funext fun a => by
    obtain ⟨b, j, ⟨h, -⟩, h', -⟩ := h a 0
    exact h.trans h'.symm
  have hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i := fun a b h₁ h₂ i => by
    obtain ⟨b', j, ⟨h, hj⟩, h', hj'⟩ := h a i
    obtain rfl := Option.some_injective _ (h.symm.trans h₁)
    exact hj.trans hj'.symm
  refine hom_ext_of_before hi hl fun b j a a' hb => ?_
  have hm : ∀ {a}, Meets f.index f.label b j a → Meets g.index g.label b j a :=
    fun {a} ⟨hk, hb, i, hij⟩ => ⟨hk, hi ▸ hb, i, (hl a b hb (hi ▸ hb) i) ▸ hij⟩
  obtain ⟨h₁, h₂⟩ := f.meets_of_before b j a a' hb
  have hlt := hf b j a a' hb
  exact (g.before_total b j a a' (hm h₁) (hm h₂) fun e => hlt.ne (congrArg o e)).resolve_right
    fun hb' => lt_asymm hlt (hg b j a' a hb')

/-- The orders of an operation follow a rank when those of its parts do. -/
theorem followsRank_of_positionMap {f : X ⟶ Y} {o : Fin X.index.card → ℕ}
    (h : ∀ b, FollowsRank (f ≫ positionMap Y b) o) : FollowsRank f o := fun b j a a' hb => by
  obtain ⟨⟨ha, hab, i, hi⟩, ⟨ha', hab', i', hi'⟩⟩ := f.meets_of_before b j a a' hb
  exact h b (0 : Fin 1) j a a'
    ⟨(meets_comp_iff f (positionMap Y b)).2 ⟨ha, b, hab, positionIndex_self b 0, i, hi⟩,
      (meets_comp_iff f (positionMap Y b)).2 ⟨ha', b, hab', positionIndex_self b 0, i', hi'⟩,
      Or.inl ⟨b, positionIndex_self b 0, j, hab, hab', (Y.colour b).cluster.refl j, hb⟩⟩

open Classical in
/-- **An operation with given parts.**  No input may be used twice. -/
theorem exists_ofParts (f : ∀ b, X ⟶ single (Y.colour b)) (hf : ∀ a b b',
    (f b).index a = some (0 : Fin 1) → (f b').index a = some (0 : Fin 1) → b = b') :
    ∃ g : X ⟶ Y, ∀ b, g ≫ positionMap Y b = f b := by
  let u : Fin X.index.card → Option (Fin Y.index.card) := fun a =>
    if h : ∃ b, (f b).index a = some (0 : Fin 1) then some h.choose else none
  have hu : ∀ {a b}, u a = some b ↔ (f b).index a = some (0 : Fin 1) := fun {a b} => by
    constructor
    · intro h
      simp only [u] at h
      split_ifs at h with h'
      exact Option.some_injective _ h ▸ h'.choose_spec
    · intro h
      have h' : ∃ b, (f b).index a = some (0 : Fin 1) := ⟨b, h⟩
      exact (dif_pos h').trans (congrArg some (hf a _ _ h'.choose_spec h))
  let g : Hom X Y :=
    { index := u
      label a b h i := (f b).label a (0 : Fin 1) (hu.1 h) i
      reflects a b h i i' := (f b).reflects a (0 : Fin 1) (hu.1 h) i i'
      isHecke_eq_false a b h := (f b).isHecke_eq_false a (0 : Fin 1) (hu.1 h)
      exists_eq_label b hk j := by
        obtain ⟨a, h, i, hi, e⟩ := (f b).exists_eq_label (0 : Fin 1) hk j
        exact ⟨a, hu.2 h, i, hi, e⟩
      before b j := (f b).before (0 : Fin 1) j
      before_congr b j j' h := (f b).before_congr (0 : Fin 1) j j' h
      meets_of_before b j a a' h := by
        obtain ⟨⟨h₁, h₂, i, hi⟩, h₁', h₂', i', hi'⟩ := (f b).meets_of_before (0 : Fin 1) j a a' h
        exact ⟨⟨h₁, hu.2 h₂, i, hi⟩, h₁', hu.2 h₂', i', hi'⟩
      acyclic a h := by
        suffices ∀ {x y}, Relation.TransGen (fun a a' => ∃ b j, (f b).before (0 : Fin 1) j a a')
            x y → ∃ b, (f b).index y = some (0 : Fin 1) ∧
              Relation.TransGen (f b).Precedes x y by
          obtain ⟨b, -, h⟩ := this h
          exact (f b).acyclic a h
        intro x y h
        induction h with
        | single h =>
          obtain ⟨b, j, h⟩ := h
          exact ⟨b, ((f b).meets_of_before _ _ _ _ h).2.2.choose, .single ⟨(0 : Fin 1), j, h⟩⟩
        | tail _ h ih =>
          obtain ⟨b, hb, h₁⟩ := ih
          obtain ⟨b', j, h⟩ := h
          obtain rfl := hf _ b b' hb ((f b').meets_of_before _ _ _ _ h).1.2.choose
          exact ⟨b, ((f b).meets_of_before _ _ _ _ h).2.2.choose, h₁.tail ⟨(0 : Fin 1), j, h⟩⟩
      before_trans b j := (f b).before_trans (0 : Fin 1) j
      before_total b j a a' h h' := (f b).before_total (0 : Fin 1) j a a'
        ⟨h.1, hu.1 h.2.choose, h.2.choose_spec⟩ ⟨h'.1, hu.1 h'.2.choose, h'.2.choose_spec⟩ }
  refine ⟨g, fun b => hom_ext_of_before (funext fun a => Option.ext fun c => ?_)
    (fun a c h h' i => ?_) fun c j a a' h => ?_⟩
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 c
    refine ⟨fun h => ?_, fun h => comp_eq_some (hu.2 h) (positionIndex_self b 0)⟩
    obtain ⟨b', hb', h⟩ := exists_of_comp_eq_some h
    obtain rfl := eq_of_positionIndex h
    exact hu.1 hb'
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 c
    exact compLabel_eq g (positionMap Y b) (hu.2 h') (positionIndex_self b 0) i
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 c
    obtain ⟨-, -, ⟨b', h, i, -, -, hi, hb⟩ | ⟨_, _, -, -, h⟩⟩ := h
    · obtain rfl := eq_of_positionIndex h
      exact (f b').before_congr (0 : Fin 1) i j hi ▸ hb
    · exact h.elim

/-- **Operations to tuples of Hecke colours are epimorphisms**, as they reach every label. -/
theorem epi_of_isHecke (g : X ⟶ Y) (hY : ∀ b, (Y.colour b).isHecke = true) : Epi g where
  left_cancellation {Z} h h' e := by
    have hi : ∀ a, (g ≫ h).index a = (g ≫ h').index a := fun a => by rw [e]
    have hl : ∀ a c p p' i, (g ≫ h).label a c p i = (g ≫ h').label a c p' i := by
      rw [e]
      exact fun _ _ _ _ _ => rfl
    refine hom_ext_of_before (funext fun b => ?_) (fun b c p p' j => ?_) fun c j b b' hb => ?_
    · obtain ⟨a, ha, -⟩ := g.exists_eq_label b (hY b) 0
      have := hi a
      change (g.index a).bind h.index = (g.index a).bind h'.index at this
      rwa [ha] at this
    · obtain ⟨a, ha, i, -, rfl⟩ := g.exists_eq_label b (hY b) j
      exact (compLabel_eq g h ha p i).symm.trans
        ((hl a c (comp_eq_some ha p) (comp_eq_some ha p') i).trans (compLabel_eq g h' ha p' i))
    · obtain ⟨⟨-, p, i, hij⟩, -, p', i', hij'⟩ := h.meets_of_before c j b b' hb
      obtain ⟨a, ha, l, hk, rfl⟩ := g.exists_eq_label b (hY b) i
      obtain ⟨a', ha', l', hk', rfl⟩ := g.exists_eq_label b' (hY b') i'
      have key : (g ≫ h).before c j a a' :=
        ⟨(meets_comp_iff g h).2 ⟨hk, b, ha, p, l, hij⟩,
          (meets_comp_iff g h).2 ⟨hk', b', ha', p', l', hij'⟩, Or.inr ⟨b, b', ha, ha', hb⟩⟩
      rw [e] at key
      obtain ⟨-, -, ⟨d, -, _, hd, hd', -, -⟩ | ⟨d, d', hd, hd', hlt⟩⟩ := key
      · obtain rfl := Option.some_injective _ (ha.symm.trans hd)
        obtain rfl := Option.some_injective _ (ha'.symm.trans hd')
        exact absurd hb (h.before_irrefl c j b')
      · obtain rfl := Option.some_injective _ (ha.symm.trans hd)
        obtain rfl := Option.some_injective _ (ha'.symm.trans hd')
        exact hlt

end SatakeTheory
