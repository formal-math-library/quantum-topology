import Canon.Lemmas.SatakeTheory.Existence.JoinOperations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign

/-!
# Words in the labels of a tuple

A map from steps with one label to a tuple of colours sends some of the steps to labels of Hecke
kind, all of which are reached, and orders those that meet: it is a word in these labels.

## Main definitions and results

* `SatakeTheory.rankedMap`: a map whose inputs are ordered by a rank.
* `SatakeTheory.word φ hφ o`: the steps with labels `φ` in the order `o`.
* `SatakeTheory.exists_select_word`: every map from steps is a word at some of them.
* `SatakeTheory.selectSteps_word`, `SatakeTheory.stepsMap_word`: renumbered and repeated letters.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap)

noncomputable section

namespace SatakeTheory

variable {X Y Z : FactorisationOperad.{w}}

/-- A map with given positions and labels whose inputs are ordered by a rank. -/
def rankedMap (index : X.index ⟶ Y.index)
    (label : ∀ a b, index a = some b → (X.colour a).Label → (Y.colour b).Label)
    (reflects : ∀ a b h i i', (Y.colour b).cluster (label a b h i) (label a b h i') →
      (X.colour a).cluster i i')
    (isHecke_eq_false : ∀ a b, index a = some b → (Y.colour b).isHecke = false →
      (X.colour a).isHecke = false)
    (exists_eq_label : ∀ b, (Y.colour b).isHecke = true → ∀ j, ∃ a h i,
      (X.colour a).isHecke = true ∧ label a b h i = j)
    (o : Fin X.index.card → ℕ) (ho : ∀ a a' b, (X.colour a).isHecke = true →
      (X.colour a').isHecke = true → index a = some b → index a' = some b → o a = o a' → a = a') :
    X ⟶ Y where
  index := index
  label := label
  reflects := reflects
  isHecke_eq_false := isHecke_eq_false
  exists_eq_label := exists_eq_label
  before b j a a' := Meets index label b j a ∧ Meets index label b j a' ∧ o a < o a'
  before_congr b j j' h := by
    have key : ∀ {k k'}, (Y.colour b).cluster k k' → ∀ a, Meets index label b k a →
        Meets index label b k' a := fun h a ⟨hk, hb, i, hi⟩ =>
      ⟨hk, hb, i, (Y.colour b).cluster.trans hi h⟩
    funext a a'
    exact propext ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨key h _ h₁, key h _ h₂, h₃⟩,
      fun ⟨h₁, h₂, h₃⟩ => ⟨key ((Y.colour b).cluster.symm h) _ h₁,
        key ((Y.colour b).cluster.symm h) _ h₂, h₃⟩⟩
  meets_of_before _ _ _ _ h := ⟨h.1, h.2.1⟩
  acyclic a h := by
    suffices ∀ x y, Relation.TransGen (fun a a' => ∃ b j, Meets index label b j a ∧
        Meets index label b j a' ∧ o a < o a') x y → o x < o y from lt_irrefl _ (this a a h)
    intro x y h
    induction h with
    | single h => obtain ⟨_, _, _, _, h⟩ := h; exact h
    | tail _ h ih => obtain ⟨_, _, _, _, h⟩ := h; exact ih.trans h
  before_trans _ _ _ _ _ h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  before_total b j a a' h h' hne := by
    rcases lt_trichotomy (o a) (o a') with hlt | heq | hgt
    · exact Or.inl ⟨h, h', hlt⟩
    · exact absurd (ho a a' b h.1 h'.1 h.2.choose h'.2.choose heq) hne
    · exact Or.inr ⟨h', h, hgt⟩

/-- The order of the inputs of every map comes from a rank. -/
theorem exists_rank (f : X ⟶ Y) : ∃ o : Fin X.index.card → ℕ, Function.Injective o ∧
    ∀ b j a a', f.before b j a a' ↔ Meets f.index f.label b j a ∧ Meets f.index f.label b j a' ∧
      o a < o a' := by
  classical
  let r : Fin X.index.card → Fin X.index.card → Prop := Relation.TransGen f.Precedes
  let c : Fin X.index.card → ℕ := fun a => (Finset.univ.filter fun x => r x a).card
  have hc : ∀ {a a'}, f.Precedes a a' → c a < c a' := fun {a a'} h =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => Finset.mem_filter.2
      ⟨Finset.mem_univ x, (Finset.mem_filter.1 hx).2.tail h⟩, fun he => by
        have : a ∈ Finset.univ.filter fun x => r x a' :=
          Finset.mem_filter.2 ⟨Finset.mem_univ a, .single h⟩
        rw [← he] at this
        exact f.acyclic a (Finset.mem_filter.1 this).2⟩)
  let o : Fin X.index.card → ℕ := fun a => c a * X.index.card + a
  have ho : ∀ {a a'}, c a < c a' → o a < o a' := fun {a a'} h =>
    calc c a * X.index.card + a < c a * X.index.card + X.index.card := by
          exact Nat.add_lt_add_left a.2 _
      _ = (c a + 1) * X.index.card := (Nat.succ_mul _ _).symm
      _ ≤ c a' * X.index.card := Nat.mul_le_mul_right _ h
      _ ≤ _ := Nat.le_add_right _ _
  have hi : Function.Injective o := fun a a' h => by
    rcases lt_trichotomy (c a) (c a') with hlt | heq | hgt
    · exact absurd h (ho hlt).ne
    · exact Fin.ext (Nat.add_left_cancel (n := c a * X.index.card) (by
        change c a * X.index.card + a = c a' * X.index.card + a' at h
        rw [← heq] at h
        exact h))
    · exact absurd h (ho hgt).ne'
  refine ⟨o, hi, fun b j a a' => ⟨fun h => ?_, fun ⟨h, h', hlt⟩ => ?_⟩⟩
  · exact ⟨(f.meets_of_before _ _ _ _ h).1, (f.meets_of_before _ _ _ _ h).2, ho (hc ⟨b, j, h⟩)⟩
  · exact (f.before_total b j a a' h h' fun he => hlt.ne (congrArg o he)).resolve_right
      fun hb => lt_asymm hlt (ho (hc ⟨b, j, hb⟩))

/-- Maps with the same positions and labels agree as soon as one order refines the other. -/
theorem hom_ext_of_before {f g : X ⟶ Y} (hi : f.index = g.index)
    (hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i)
    (hb : ∀ b j a a', f.before b j a a' → g.before b j a a') : f = g := by
  refine Hom.ext_of hi hl fun b j a a' => ⟨hb b j a a', fun h => ?_⟩
  have hm : ∀ {a}, Meets g.index g.label b j a → Meets f.index f.label b j a :=
    fun {a} ⟨hk, hb, i, hij⟩ => ⟨hk, hi ▸ hb, i, (hl a b (hi ▸ hb) hb i).symm ▸ hij⟩
  obtain ⟨h₁, h₂⟩ := g.meets_of_before _ _ _ _ h
  exact (f.before_total b j a a' (hm h₁) (hm h₂) fun he => g.before_irrefl b j a
    (he ▸ h)).resolve_right fun h' =>
      g.before_irrefl b j a (g.before_trans b j _ _ _ h (hb _ _ _ _ h'))

/-- The labels of the colours of Hecke kind of a tuple. -/
abbrev HeckeLabel (X : FactorisationOperad.{w}) : Type :=
  Σ b : {b : Fin X.index.card // (X.colour b).isHecke = true}, (X.colour b).Label

variable {m : ℕ}

/-- Steps joined to a tuple: each goes to a label, and those that meet are ordered by `o`. -/
def word (φ : Fin m → HeckeLabel X) (hφ : Function.Surjective φ) (o : Equiv.Perm (Fin m)) :
    steps.{w} m ⟶ X :=
  rankedMap (fun a : Fin m => some (φ a).1.1)
    (fun (a : Fin m) b h _ => Fin.cast (by rw [Option.some_injective _ h]) (φ a).2)
    (fun _ _ _ _ _ _ => trivial)
    (fun (a : Fin m) b h hk => by
      have := (φ a).1.2
      rw [Option.some_injective _ h, hk] at this
      cases this)
    (fun b hk j => by
      obtain ⟨a, ha⟩ := hφ ⟨⟨b, hk⟩, j⟩
      have key : ∀ (x : HeckeLabel X), x = ⟨⟨b, hk⟩, j⟩ → ∃ h : some x.1.1 = some b,
          Fin.cast (by rw [Option.some_injective _ h]) x.2 = j := by
        rintro x rfl
        exact ⟨rfl, rfl⟩
      obtain ⟨h, hj⟩ := key _ ha
      exact ⟨a, h, 0, rfl, hj⟩)
    (fun a : Fin m => o a) fun a a' _ _ _ _ _ h => o.injective (Fin.ext h)

/-- An injective rank gives an order. -/
theorem exists_perm_of_rank (r : Fin m → ℕ) (hr : Function.Injective r) :
    ∃ o : Equiv.Perm (Fin m), ∀ a a', o a < o a' ↔ r a < r a' := by
  have h : StrictMono (r ∘ Tuple.sort r) :=
    (Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective)
  refine ⟨(Tuple.sort r)⁻¹, fun a a' => h.lt_iff_lt.symm.trans ?_⟩
  simp

/-- An input of a word meets the clusters of its label. -/
theorem meets_word {φ : Fin m → HeckeLabel X} {hφ : Function.Surjective φ}
    {o : Equiv.Perm (Fin m)} {b : Fin X.index.card} {j : (X.colour b).Label} {a : Fin m} :
    Meets (word φ hφ o).index (word φ hφ o).label b j a ↔
      ∃ h : (φ a).1.1 = b, (X.colour b).cluster (Fin.cast (by rw [h]) (φ a).2) j := by
  constructor
  · rintro ⟨-, h, i, hi⟩
    exact ⟨Option.some_injective _ h, hi⟩
  · rintro ⟨h, hi⟩
    exact ⟨rfl, congrArg some h, 0, hi⟩

theorem selectSteps_index {p q : ℕ} (g : Fin q ↪ Fin p) (b : Fin q) :
    (selectSteps.{w} g).index (g b) = some b := by
  have h : ∃ b', g b' = g b := ⟨b, rfl⟩
  exact (dif_pos h).trans (congrArg some (g.injective h.choose_spec))

theorem eq_of_selectSteps_index {p q : ℕ} {g : Fin q ↪ Fin p} {a : Fin p} {b : Fin q}
    (h : (selectSteps.{w} g).index a = some b) : g b = a := by
  by_cases h' : ∃ b', g b' = a
  · obtain ⟨b', rfl⟩ := h'
    exact congrArg g (Option.some_injective _ (h.symm.trans (selectSteps_index.{w} g b')))
  · cases (dif_neg h').symm.trans h

/-- **Every map from steps is a word at some of them.** -/
theorem exists_select_word {p : ℕ} (f : steps.{w} p ⟶ X) :
    ∃ (m : ℕ) (g : Fin m ↪ Fin p) (φ : Fin m → HeckeLabel X) (hφ : Function.Surjective φ)
      (o : Equiv.Perm (Fin m)), selectSteps g ≫ word φ hφ o = f := by
  classical
  obtain ⟨r, hr, hb⟩ := exists_rank f
  let A : Finset (Fin p) := Finset.univ.filter fun a => f.index a ≠ none
  let g : Fin A.card ↪ Fin p := (A.orderEmbOfFin rfl).toEmbedding
  have hg : ∀ b, ∃ c, f.index (g b) = some c := fun b =>
    Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 (A.orderEmbOfFin_mem rfl b)).2
  choose c hc using hg
  have hk : ∀ b, (X.colour (c b)).isHecke = true := fun b => by
    rcases h : (X.colour (c b)).isHecke
    · cases f.isHecke_eq_false _ _ (hc b) h
    · rfl
  have hA : ∀ {a b}, f.index a = some b → ∃ i, g i = a := fun {a b} h => by
    have : a ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [A.range_orderEmbOfFin rfl]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ a, by rw [h]; exact Option.some_ne_none b⟩
    exact this
  let φ : Fin A.card → HeckeLabel X := fun b => ⟨⟨c b, hk b⟩, f.label (g b) (c b) (hc b) 0⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨b, hb⟩, j⟩
    obtain ⟨a, ha, i, -, rfl⟩ := f.exists_eq_label b hb j
    obtain ⟨i', rfl⟩ := hA ha
    obtain rfl := Option.some_injective _ ((hc i').symm.trans ha)
    refine ⟨i', ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  obtain ⟨o, ho⟩ := exists_perm_of_rank (r ∘ g) (hr.comp g.injective)
  refine ⟨_, g, φ, hφ, o, hom_ext_of_before (funext fun (a : Fin p) => ?_)
    (fun (a : Fin p) b h h' i => ?_) fun b j (a : Fin p) (a' : Fin p) h => ?_⟩
  · change ((selectSteps g).index a).bind (word φ hφ o).index = f.index a
    rcases h : (selectSteps.{w} g).index a with _ | b
    · rcases h' : f.index a with _ | b
      · rfl
      · obtain ⟨i, rfl⟩ := hA h'
        cases h.symm.trans (selectSteps_index.{w} g i)
    · rw [← eq_of_selectSteps_index h, hc]
      rfl
  · obtain ⟨i', hi, hi'⟩ := exists_of_comp_eq_some h
    obtain rfl := eq_of_selectSteps_index hi
    obtain rfl := Option.some_injective _ hi'
    refine (Hom.comp_label (selectSteps g) (word φ hφ o) hi hi' i).trans ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · obtain ⟨h₁, h₂, ⟨_, _, _, _, _, _, h⟩ | ⟨i, i', hi, hi', h⟩⟩ := h
    · exact h.elim
    · obtain rfl := eq_of_selectSteps_index hi
      obtain rfl := eq_of_selectSteps_index hi'
      obtain ⟨hm, hm', hlt⟩ := h
      have key : ∀ {i}, Meets (word φ hφ o).index (word φ hφ o).label b j i →
          Meets f.index f.label b j (g i) := fun {i} hm => by
        obtain ⟨rfl, hm⟩ := meets_word.1 hm
        exact ⟨rfl, hc i, 0, hm⟩
      exact (hb b j _ _).2 ⟨key hm, key hm', (ho _ _).1 hlt⟩

/-- Steps may be renumbered before they are joined. -/
theorem selectSteps_word (π : Equiv.Perm (Fin m)) (φ : Fin m → HeckeLabel X)
    (hφ : Function.Surjective φ) (o : Equiv.Perm (Fin m)) :
    selectSteps.{w} π.toEmbedding ≫ word φ hφ o =
      word (φ ∘ π.symm) (hφ.comp π.symm.surjective) (π.symm.trans o) := by
  refine hom_ext_of_before (funext fun (a : Fin m) => ?_) (fun (a : Fin m) b h h' i => ?_)
    fun b j (a : Fin m) (a' : Fin m) h => ?_
  · obtain ⟨a, rfl⟩ := π.surjective a
    change ((selectSteps.{w} π.toEmbedding).index (π a)).bind (word φ hφ o).index = _
    rw [show (selectSteps.{w} π.toEmbedding).index (π a) = some a from selectSteps_index _ a]
    change some (φ a).1.1 = some (φ (π.symm (π a))).1.1
    rw [π.symm_apply_apply]
  · obtain ⟨i', hi, hi'⟩ := exists_of_comp_eq_some h
    refine (Hom.comp_label (selectSteps π.toEmbedding) (word φ hφ o) hi hi' i).trans ?_
    obtain rfl : π i' = a := eq_of_selectSteps_index hi
    change Fin m at i'
    have key : ∀ (x y : Fin m) (hx : (φ x).1.1 = b) (hy : (φ y).1.1 = b), x = y →
        Fin.cast (by rw [hx]) (φ x).2 = (Fin.cast (by rw [hy]) (φ y).2 : (X.colour b).Label) := by
      rintro x _ hx hy rfl
      rfl
    exact key i' (π.symm (π i')) (Option.some_injective _ hi') (Option.some_injective _ h')
      (π.symm_apply_apply i').symm
  · obtain ⟨h₁, h₂, ⟨_, _, _, _, _, _, h⟩ | ⟨i, i', hi, hi', h⟩⟩ := h
    · exact h.elim
    · obtain rfl : π i = a := eq_of_selectSteps_index hi
      obtain rfl : π i' = a' := eq_of_selectSteps_index hi'
      obtain ⟨hm, hm', hlt⟩ := h
      change Fin m at i i'
      have key : ∀ {i}, Meets (word φ hφ o).index (word φ hφ o).label b j i →
          Meets (word (φ ∘ π.symm) (hφ.comp π.symm.surjective) (π.symm.trans o)).index
            (word (φ ∘ π.symm) (hφ.comp π.symm.surjective) (π.symm.trans o)).label b j (π i) :=
        fun {i} hm => by
          have hi : (φ ∘ π.symm) (π i) = φ i := congrArg φ (π.symm_apply_apply i)
          rw [meets_word, hi]
          exact meets_word.1 hm
      refine ⟨key hm, key hm', ?_⟩
      change ((o (π.symm (π i)) : Fin m) : ℕ) < o (π.symm (π i'))
      rw [π.symm_apply_apply, π.symm_apply_apply]
      exact hlt

/-- Steps that follow each other may be convolved before they are joined. -/
theorem stepsMap_word {p : ℕ} (g : Fin p →o Fin m) (hg : Function.Surjective g)
    (φ : Fin m → HeckeLabel X) (hφ : Function.Surjective φ) :
    stepsMap.{w} g hg ≫ word φ hφ 1 = word (φ ∘ g) (hφ.comp hg) 1 := by
  symm
  refine hom_ext_of_before (funext fun (a : Fin p) => rfl) (fun (a : Fin p) b h h' i => ?_)
    fun b j (a : Fin p) (a' : Fin p) h => ?_
  · exact (Hom.comp_label (stepsMap g hg) (word φ hφ 1) (a := a) (b := g a) rfl h i).symm
  · obtain ⟨h₁, h₂, hlt⟩ := h
    have key : ∀ {i : Fin p}, Meets (word (φ ∘ g) (hφ.comp hg) 1).index
        (word (φ ∘ g) (hφ.comp hg) 1).label b j i → Meets (word φ hφ 1).index
          (word φ hφ 1).label b j (g i) := fun {i} hm =>
      meets_word.2 ((meets_word (φ := φ ∘ g) (hφ := hφ.comp hg) (o := 1)).1 hm)
    have key' : ∀ {i : Fin p}, Meets (word (φ ∘ g) (hφ.comp hg) 1).index
        (word (φ ∘ g) (hφ.comp hg) 1).label b j i → Meets (stepsMap.{w} g hg ≫ word φ hφ 1).index
          (stepsMap.{w} g hg ≫ word φ hφ 1).label b j i := fun {i} hm => by
      obtain ⟨h, hi⟩ := (meets_word (φ := φ ∘ g) (hφ := hφ.comp hg) (o := 1)).1 hm
      exact (meets_comp_iff (stepsMap g hg) (word φ hφ 1)).2
        ⟨rfl, g i, rfl, congrArg some h, 0, hi⟩
    refine ⟨key' h₁, key' h₂, ?_⟩
    change a < a' at hlt
    rcases (g.monotone hlt.le).eq_or_lt with he | hl
    · obtain ⟨h, hi⟩ := (meets_word (φ := φ ∘ g) (hφ := hφ.comp hg) (o := 1)).1 h₁
      exact Or.inl ⟨g a, congrArg some h, 0, rfl, congrArg some he.symm, hi, rfl, he.symm, hlt⟩
    · exact Or.inr ⟨g a, g a', rfl, rfl, key h₁, key h₂, hl⟩

end SatakeTheory
