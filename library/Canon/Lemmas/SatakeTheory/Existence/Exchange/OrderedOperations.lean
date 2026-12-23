import Canon.Lemmas.SatakeTheory.Existence.Joins.Positions

/-!
# Operations ordered by one order of their inputs

An operation of the factorisation operad has an order of its Hecke inputs for each cluster of an
output.  When all these are restrictions of one order of the positions, the operation is known from
its positions, its labels and that order, and composites are ordered lexicographically.

## Main definitions and results

* `SatakeTheory.IsOrderedBy f o`: the operation `f` orders its inputs by `o`.
* `SatakeTheory.IsOrderedBy.before_comp_iff`: composites.
* `SatakeTheory.hom_ext_of_meets`: equality of operations.
* `SatakeTheory.hom_ext_positionMap`: an operation is the family of its parts.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {X Y Z : FactorisationOperad.{w}}

/-- The operation `f` orders the inputs that meet a cluster by `o`. -/
def IsOrderedBy (f : X ⟶ Y) (o : Fin X.index.card → ℕ) : Prop :=
  ∀ b j a a', f.before b j a a' ↔
    Meets f.index f.label b j a ∧ Meets f.index f.label b j a' ∧ o a < o a'

/-- In a composite, inputs are ordered by their images first. -/
theorem IsOrderedBy.before_comp_iff {f : X ⟶ Y} {g : Y ⟶ Z} {o : Fin X.index.card → ℕ}
    {p : Fin Y.index.card → ℕ} (hf : IsOrderedBy f o) (hg : IsOrderedBy g p)
    (c : Fin Z.index.card) (j : (Z.colour c).Label) (a a' : Fin X.index.card) :
    (f ≫ g).before c j a a' ↔ Meets (f ≫ g).index (f ≫ g).label c j a ∧
      Meets (f ≫ g).index (f ≫ g).label c j a' ∧ ∃ b b', f.index a = some b ∧
        f.index a' = some b' ∧ (p b < p b' ∨ b = b' ∧ o a < o a') := by
  change compBefore f g c j a a' ↔ Meets (f.index ≫ g.index) (compLabel f g) c j a ∧
    Meets (f.index ≫ g.index) (compLabel f g) c j a' ∧ _
  refine and_congr_right fun h => and_congr_right fun h' => ?_
  obtain ⟨hk, b, hb, hc, i, hi⟩ := (meets_comp_iff f g).1 h
  obtain ⟨hk', b', hb', hc', i', hi'⟩ := (meets_comp_iff f g).1 h'
  constructor
  · rintro (⟨d, -, l, hd, hd', -, hlt⟩ | ⟨d, d', hd, hd', hlt⟩)
    · exact ⟨d, d, hd, hd', Or.inr ⟨rfl, ((hf _ _ _ _).1 hlt).2.2⟩⟩
    · exact ⟨d, d', hd, hd', Or.inl ((hg _ _ _ _).1 hlt).2.2⟩
  · rintro ⟨d, d', hd, hd', hlt⟩
    obtain rfl := Option.some_injective _ (hb.symm.trans hd)
    obtain rfl := Option.some_injective _ (hb'.symm.trans hd')
    rcases hlt with hlt | ⟨rfl, hlt⟩
    · exact Or.inr ⟨b, b', hb, hb', (hg _ _ _ _).2
        ⟨⟨f.hecke_of_meets hb hk, hc, _, hi⟩, ⟨f.hecke_of_meets hb' hk', hc', _, hi'⟩, hlt⟩⟩
    · exact Or.inl ⟨b, hc, f.label a b hb i, hb, hb', hi, (hf _ _ _ _).2
        ⟨⟨hk, hb, i, (Y.colour b).cluster.refl _⟩, ⟨hk', hb', i', g.reflects b c hc _ _
          ((Z.colour c).cluster.trans hi' ((Z.colour c).cluster.symm hi))⟩, hlt⟩⟩

/-- Operations are equal when they have the same positions and labels and compare the same inputs
that meet a cluster. -/
theorem hom_ext_of_meets {f g : X ⟶ Y} (hi : ∀ a, f.index a = g.index a)
    (hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i)
    {r s : Fin Y.index.card → Fin X.index.card → Fin X.index.card → Prop}
    (hf : ∀ b j a a', f.before b j a a' ↔
      Meets f.index f.label b j a ∧ Meets f.index f.label b j a' ∧ r b a a')
    (hg : ∀ b j a a', g.before b j a a' ↔
      Meets g.index g.label b j a ∧ Meets g.index g.label b j a' ∧ s b a a')
    (ho : ∀ a a' b, f.index a = some b → f.index a' = some b → (r b a a' ↔ s b a a')) :
    f = g := by
  have hi' : f.index = g.index := funext hi
  refine Hom.ext_of hi' hl fun b j a a' => ?_
  have hm : ∀ a, Meets f.index f.label b j a ↔ Meets g.index g.label b j a := fun a =>
    and_congr_right fun _ => ⟨fun ⟨h, i, h'⟩ => ⟨hi' ▸ h, i, hl a b h (hi' ▸ h) i ▸ h'⟩,
      fun ⟨h, i, h'⟩ => ⟨hi' ▸ h, i, (hl a b (hi' ▸ h) h i).symm ▸ h'⟩⟩
  rw [hf, hg, hm a, hm a']
  exact and_congr_right fun h => and_congr_right fun h' =>
    ho a a' b ((hm a).2 h).2.choose ((hm a').2 h').2.choose

/-- The order `q` of the inputs is that of their images under `f`, ordered by `p`, and then `o`. -/
def IsLexOrder (f : X ⟶ Y) (o : Fin X.index.card → ℕ) (p : Fin Y.index.card → ℕ)
    (q : Fin X.index.card → ℕ) : Prop :=
  ∀ a a' b b', f.index a = some b → f.index a' = some b' →
    (q a < q a' ↔ p b < p b' ∨ b.val = b'.val ∧ o a < o a')

/-- For an operation that keeps all inputs, it is enough to compare their images. -/
theorem isLexOrder_of_total {f : X ⟶ Y} {o q : Fin X.index.card → ℕ} {p : Fin Y.index.card → ℕ}
    (u : Fin X.index.card → Fin Y.index.card) (hu : ∀ a, f.index a = some (u a))
    (h : ∀ a a', q a < q a' ↔ p (u a) < p (u a') ∨ (u a).val = (u a').val ∧ o a < o a') :
    IsLexOrder f o p q := by
  intro a a' b b' hb hb'
  obtain rfl := Option.some_injective _ ((hu a).symm.trans hb)
  obtain rfl := Option.some_injective _ ((hu a').symm.trans hb')
  exact h a a'

/-- Composites are equal when positions, labels and the lexicographic orders agree. -/
theorem IsOrderedBy.comp_eq_comp {Y' : FactorisationOperad.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} {o o' q : Fin X.index.card → ℕ} {p : Fin Y.index.card → ℕ}
    {p' : Fin Y'.index.card → ℕ} (hf : IsOrderedBy f o) (hg : IsOrderedBy g p)
    (hf' : IsOrderedBy f' o') (hg' : IsOrderedBy g' p') (hq : IsLexOrder f o p q)
    (hq' : IsLexOrder f' o' p' q) (hi : ∀ a, (f ≫ g).index a = (f' ≫ g').index a)
    (hl : ∀ a b b' c hb hb' hc hc' i,
      g.label b c hc (f.label a b hb i) = g'.label b' c hc' (f'.label a b' hb' i)) :
    f ≫ g = f' ≫ g' := by
  have key : ∀ {W : FactorisationOperad.{w}} {h : X ⟶ W} {o : Fin X.index.card → ℕ}
      {p : Fin W.index.card → ℕ} (_ : IsLexOrder h o p q) {a a' : Fin X.index.card}
      {b b' : Fin W.index.card} (_ : h.index a = some b) (_ : h.index a' = some b'),
      (∃ b b', h.index a = some b ∧ h.index a' = some b' ∧ (p b < p b' ∨ b = b' ∧ o a < o a')) ↔
        q a < q a' := by
    intro W h o p hq a a' b b' hb hb'
    rw [hq a a' b b' hb hb']
    refine ⟨fun ⟨d, d', hd, hd', h⟩ => ?_, fun h => ⟨b, b', hb, hb', by rwa [Fin.ext_iff]⟩⟩
    obtain rfl := Option.some_injective _ (hb.symm.trans hd)
    obtain rfl := Option.some_injective _ (hb'.symm.trans hd')
    rwa [Fin.ext_iff] at h
  refine hom_ext_of_meets hi (fun a c h h' i => ?_)
    (fun c => hf.before_comp_iff hg c) (fun c => hf'.before_comp_iff hg' c) fun a a' c h h' => ?_
  · obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some h
    obtain ⟨b', hb', hc'⟩ := exists_of_comp_eq_some h'
    exact (compLabel_eq f g hb hc i).trans
      ((hl a b b' c hb hb' hc hc' i).trans (compLabel_eq f' g' hb' hc' i).symm)
  · obtain ⟨b₁, hb₁, -⟩ := exists_of_comp_eq_some h
    obtain ⟨b₂, hb₂, -⟩ := exists_of_comp_eq_some h'
    obtain ⟨b₁', hb₁', -⟩ := exists_of_comp_eq_some ((hi a).symm.trans h)
    obtain ⟨b₂', hb₂', -⟩ := exists_of_comp_eq_some ((hi a').symm.trans h')
    rw [key hq hb₁ hb₂, key hq' hb₁' hb₂']

/-- Composites of operations that keep all inputs are equal when positions, labels and the
lexicographic orders agree. -/
theorem IsOrderedBy.comp_eq_comp_of_total {Y' : FactorisationOperad.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} {o o' : Fin X.index.card → ℕ} {p : Fin Y.index.card → ℕ}
    {p' : Fin Y'.index.card → ℕ} (hf : IsOrderedBy f o) (hg : IsOrderedBy g p)
    (hf' : IsOrderedBy f' o') (hg' : IsOrderedBy g' p') (q : Fin X.index.card → ℕ)
    (u : Fin X.index.card → Fin Y.index.card) (u' : Fin X.index.card → Fin Y'.index.card)
    (hu : ∀ a, f.index a = some (u a)) (hu' : ∀ a, f'.index a = some (u' a))
    (hi : ∀ a, g.index (u a) = g'.index (u' a))
    (hl : ∀ a c hc hc' i, g.label (u a) c hc (f.label a (u a) (hu a) i) =
      g'.label (u' a) c hc' (f'.label a (u' a) (hu' a) i))
    (hq : ∀ a a', q a < q a' ↔ p (u a) < p (u a') ∨ (u a).val = (u a').val ∧ o a < o a')
    (hq' : ∀ a a', q a < q a' ↔
      p' (u' a) < p' (u' a') ∨ (u' a).val = (u' a').val ∧ o' a < o' a') : f ≫ g = f' ≫ g' := by
  refine hf.comp_eq_comp hg hf' hg' (isLexOrder_of_total u hu hq) (isLexOrder_of_total u' hu' hq')
    (fun a => ?_) fun a b b' c hb hb' hc hc' i => ?_
  · exact (congrArg (·.bind g.index) (hu a)).trans
      ((hi a).trans (congrArg (·.bind g'.index) (hu' a)).symm)
  · obtain rfl := Option.some_injective _ ((hu a).symm.trans hb)
    obtain rfl := Option.some_injective _ ((hu' a).symm.trans hb')
    exact hl a c hc hc' i

/-- The operation on colours of Hecke kind with given positions, labels and order. -/
def ofOrder (u : Fin X.index.card → Option (Fin Y.index.card))
    (l : ∀ a b, u a = some b → (X.colour a).Label → (Y.colour b).Label)
    (o : Fin X.index.card → ℕ) (ho : Function.Injective o)
    (hX : ∀ a, (X.colour a).isHecke = true) (hY : ∀ b, (Y.colour b).isHecke = true)
    (hr : ∀ a b h i i', (Y.colour b).cluster (l a b h i) (l a b h i') → (X.colour a).cluster i i')
    (hs : ∀ b j, ∃ a h i, l a b h i = j) : X ⟶ Y where
  index := u
  label := l
  reflects := hr
  isHecke_eq_false _ b _ h := nomatch h.symm.trans (hY b)
  exists_eq_label b _ j := (hs b j).imp fun a ⟨h, i, e⟩ => ⟨h, i, hX a, e⟩
  before b j a a' := Meets (X := X) (Y := Y) u l b j a ∧ Meets (X := X) (Y := Y) u l b j a' ∧
    o a < o a'
  before_congr b j j' h := by
    have key : ∀ a, Meets (X := X) (Y := Y) u l b j a ↔ Meets (X := X) (Y := Y) u l b j' a :=
      fun a => and_congr_right fun _ => exists_congr fun _ => exists_congr fun i =>
        ⟨fun e => (Y.colour b).cluster.trans e h, fun e =>
          (Y.colour b).cluster.trans e ((Y.colour b).cluster.symm h)⟩
    funext a a'
    rw [key a, key a']
  meets_of_before _ _ _ _ h := ⟨h.1, h.2.1⟩
  acyclic a h := by
    suffices ∀ x y, Relation.TransGen (fun a a' => ∃ b j, Meets (X := X) (Y := Y) u l b j a ∧
        Meets (X := X) (Y := Y) u l b j a' ∧ o a < o a') x y → o x < o y from
      lt_irrefl _ (this a a h)
    intro x y h
    induction h with
    | single h => obtain ⟨_, _, _, _, h⟩ := h; exact h
    | tail _ h ih => obtain ⟨_, _, _, _, h⟩ := h; exact ih.trans h
  before_trans _ _ _ _ _ h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  before_total _ _ _ _ h h' hne := (lt_or_gt_of_ne fun e => hne (ho e)).imp
    (fun e => ⟨h, h', e⟩) fun e => ⟨h', h, e⟩

theorem isOrderedBy_ofOrder (u : Fin X.index.card → Option (Fin Y.index.card))
    (l : ∀ a b, u a = some b → (X.colour a).Label → (Y.colour b).Label)
    (o : Fin X.index.card → ℕ) (ho hX hY hr hs) :
    IsOrderedBy (ofOrder (X := X) (Y := Y) u l o ho hX hY hr hs) o :=
  fun _ _ _ _ => Iff.rfl

theorem index_positionMap {Y : FactorisationOperad.{w}} {a b : Fin Y.index.card} {c : Fin 1} :
    (positionMap Y b).index a = some c ↔ a = b :=
  ⟨eq_of_positionIndex, fun h => h ▸ positionIndex_self b c⟩

/-- **An operation is the family of its parts** at the positions of the target. -/
theorem hom_ext_positionMap {f g : X ⟶ Y} (h : ∀ b, f ≫ positionMap Y b = g ≫ positionMap Y b) :
    f = g := by
  have hi : ∀ (f : X ⟶ Y) a b, f.index a = some b ↔
      (f ≫ positionMap Y b).index a = some (0 : Fin 1) := fun f a b => by
    refine ⟨fun hb => comp_eq_some hb (index_positionMap.2 rfl), fun h => ?_⟩
    obtain ⟨b', hb', hc⟩ := exists_of_comp_eq_some h
    rwa [index_positionMap.1 hc] at hb'
  have hl : ∀ (f : X ⟶ Y) a b (hb : f.index a = some b) i,
      (f ≫ positionMap Y b).label a (0 : Fin 1) ((hi f a b).1 hb) i = f.label a b hb i :=
    fun f a b hb i => compLabel_eq f (positionMap Y b) hb (index_positionMap.2 rfl) i
  have hb : ∀ (f : X ⟶ Y) b (j : (Y.colour b).Label) a a', f.before b j a a' ↔
      (f ≫ positionMap Y b).before (0 : Fin 1) j a a' := fun f b j a a' => by
    constructor
    · intro h
      obtain ⟨⟨ha, hab, i, hi⟩, ⟨ha', hab', i', hi'⟩⟩ := f.meets_of_before b j a a' h
      exact ⟨(meets_comp_iff f (positionMap Y b)).2 ⟨ha, b, hab, index_positionMap.2 rfl, i, hi⟩,
        (meets_comp_iff f (positionMap Y b)).2 ⟨ha', b, hab', index_positionMap.2 rfl, i', hi'⟩,
        Or.inl ⟨b, index_positionMap.2 rfl, j, hab, hab', (Y.colour b).cluster.refl j, h⟩⟩
    · rintro ⟨-, -, ⟨d, hd, i, -, -, hi, h⟩ | ⟨_, _, -, -, h⟩⟩
      · obtain rfl : d = b := index_positionMap.1 hd
        exact f.before_congr d i j hi ▸ h
      · exact h.elim
  refine Hom.ext_of (funext fun a => Option.ext fun b => ?_) (fun a b h₁ h₂ i => ?_)
    fun b j a a' => ?_
  · rw [hi f, hi g, h]
  · have key : ∀ (u v : X ⟶ single (Y.colour b)), u = v → ∀ h₁ h₂,
        u.label a (0 : Fin 1) h₁ i = v.label a (0 : Fin 1) h₂ i := by
      rintro u _ rfl h₁ h₂
      rfl
    exact (hl f a b h₁ i).symm.trans ((key _ _ (h b) _ _).trans (hl g a b h₂ i))
  · rw [hb f, hb g, h]

end SatakeTheory
