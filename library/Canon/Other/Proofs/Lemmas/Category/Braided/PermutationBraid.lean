import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.TensorList
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

/-!
# Positive braids of rearranged lists

In a braided category the products of a list and of a rearrangement of it are identified by the
positive braid: each pair that changes its order is crossed once, by the braiding of the earlier
label with the later one. It is defined by taking out the labels of the target one after the
other. For a list without repetition it depends on the two lists only, it composes as long as no
pair is crossed twice, and it can be computed on blocks of neighbours, empty blocks included.

## Main definitions

* `Canon.ListRearrangement`: a rearrangement, as the sequence of the labels taken out.
* `Canon.positiveBraid`: the positive braid, and `Canon.positiveBraidNatIso` as a natural
  isomorphism.

## Main results

* `Canon.positiveBraid_trans`: composition when inversions add.
* `Canon.positiveBraid_append`: rearrangements side by side.
* `Canon.positiveBraid_swap`, `Canon.positiveBraid_front`: one crossing; one label to the front.
* `Canon.positiveBraid_flatMap`: blocks.
* `Canon.positiveBraid_map`: relabelling.
-/

open CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w}

/-- Two labels of a list come in one order or the other. -/
theorem sublist_pair_or {a b : α} : ∀ {L : List α}, a ∈ L → b ∈ L → a ≠ b →
    [a, b].Sublist L ∨ [b, a].Sublist L
  | c :: L, ha, hb, hne => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact .inl (List.Sublist.cons_cons a (List.singleton_sublist.2
        ((List.mem_cons.1 hb).resolve_left hne.symm)))
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact .inr (List.Sublist.cons_cons b (List.singleton_sublist.2 ha'))
    · exact (sublist_pair_or ha' hb' hne).imp (·.cons c) (·.cons c)

/-- In a list without repetition a pair is a sublist when both are in it in that order. -/
theorem pair_sublist_iff [DecidableEq α] {a b : α} : ∀ {L : List α}, L.Nodup →
    ([a, b].Sublist L ↔ b ∈ L ∧ L.idxOf a < L.idxOf b)
  | [], _ => by simp
  | c :: L, hL => by
    obtain ⟨hc, hL⟩ := List.nodup_cons.1 hL
    have ih := pair_sublist_iff (a := a) (b := b) hL
    rcases eq_or_ne c b with rfl | hcb
    · refine iff_of_false (fun h => hc ?_) (by simp)
      rcases List.sublist_cons_iff.1 h with h | ⟨t, ht, h⟩
      · exact h.subset (by simp)
      · obtain ⟨-, rfl⟩ := List.cons.inj ht
        exact List.singleton_sublist.1 h
    rcases eq_or_ne c a with rfl | hca
    · simp only [List.cons_sublist_cons, List.singleton_sublist, List.mem_cons, hcb.symm,
        false_or, List.idxOf_cons_self, List.idxOf_cons_ne _ hcb, Nat.succ_pos, and_true]
    · simp only [List.mem_cons, hcb.symm, false_or, List.idxOf_cons_ne _ hcb,
        List.idxOf_cons_ne _ hca, Nat.succ_lt_succ_iff, ← ih]
      exact ⟨fun h => (List.sublist_cons_iff.1 h).resolve_right
        fun ⟨_, ht, _⟩ => hca (List.cons.inj ht).1.symm, fun h => h.cons c⟩

/-- `ListExtraction L y L'`: an occurrence of `y` in `L`, with `L'` left when it is taken out. -/
inductive ListExtraction : List α → α → List α → Type w
  | head (a : α) (L : List α) : ListExtraction (a :: L) a L
  | tail (a : α) {L L' : List α} {y : α} :
      ListExtraction L y L' → ListExtraction (a :: L) y (a :: L')

/-- A rearrangement of a list: its labels taken out one after the other. -/
inductive ListRearrangement : List α → List α → Type w
  | nil : ListRearrangement [] []
  | cons {L L' M : List α} {y : α} :
      ListExtraction L y L' → ListRearrangement L' M → ListRearrangement L (y :: M)

namespace ListExtraction

/-- Taking out a label only rearranges. -/
theorem perm {L L' : List α} {y : α} : ListExtraction L y L' → L.Perm (y :: L')
  | head _ _ => List.Perm.refl _
  | tail a e => (e.perm.cons a).trans (List.Perm.swap _ _ _)

/-- The rest keeps its order. -/
theorem sublist {L L' : List α} {y : α} : ListExtraction L y L' → L'.Sublist L
  | head a L => List.sublist_cons_self a L
  | tail a e => e.sublist.cons_cons a

/-- The label taken out is in the list. -/
theorem mem {L L' : List α} {y : α} (e : ListExtraction L y L') : y ∈ L :=
  e.perm.mem_iff.2 List.mem_cons_self

/-- A rest of a list without repetition has none and lacks the label. -/
theorem nodup {L L' : List α} {y : α} (e : ListExtraction L y L') (hL : L.Nodup) :
    y ∉ L' ∧ L'.Nodup :=
  List.nodup_cons.1 (e.perm.nodup_iff.1 hL)

/-- Every label of a list can be taken out. -/
theorem nonempty {y : α} : ∀ {L : List α}, y ∈ L → ∃ L', Nonempty (ListExtraction L y L')
  | a :: L, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨L, ⟨head y L⟩⟩
    · obtain ⟨L', ⟨e⟩⟩ := nonempty h
      exact ⟨a :: L', ⟨tail a e⟩⟩

/-- Two other labels are left in their order. -/
theorem sublist_of_ne {L L' : List α} {y a b : α} (e : ListExtraction L y L')
    (h : [a, b].Sublist L) (ha : a ≠ y) (hb : b ≠ y) : [a, b].Sublist L' := by
  induction e generalizing a with
  | head c L =>
    rcases List.sublist_cons_iff.1 h with h | ⟨t, ht, -⟩
    · exact h
    · exact absurd (List.cons.inj ht).1 ha
  | @tail c L L' y e ih =>
    rcases List.sublist_cons_iff.1 h with h | ⟨t, ht, htL⟩
    · exact (ih h ha hb).cons c
    · obtain ⟨rfl, rfl⟩ := List.cons.inj ht
      refine List.Sublist.cons_cons a (List.singleton_sublist.2 ?_)
      rcases List.mem_cons.1 (e.perm.mem_iff.1 (List.singleton_sublist.1 htL)) with h | h
      · exact absurd h hb
      · exact h

/-- In a list without repetition a label is taken out in one way. -/
theorem unique {L L₁ : List α} {y : α} (hL : L.Nodup) (e₁ : ListExtraction L y L₁) :
    ∀ {L₂ : List α} (e₂ : ListExtraction L y L₂),
      (⟨L₁, e₁⟩ : Σ L', ListExtraction L y L') = ⟨L₂, e₂⟩ := by
  induction e₁ with
  | head a L =>
    intro L₂ e₂
    cases e₂ with
    | head => rfl
    | tail _ e₂ => exact absurd e₂.mem (List.nodup_cons.1 hL).1
  | tail a e₁ ih =>
    intro L₂ e₂
    cases e₂ with
    | head => exact absurd e₁.mem (List.nodup_cons.1 hL).1
    | tail _ e₂ => cases ih (List.nodup_cons.1 hL).2 e₂; rfl

end ListExtraction

namespace ListRearrangement

/-- A rearranged list is a permutation. -/
theorem perm {L M : List α} : ListRearrangement L M → L.Perm M
  | nil => List.Perm.refl _
  | cons e r => e.perm.trans (r.perm.cons _)

/-- Every permuted list is a rearrangement. -/
theorem nonempty : ∀ {L M : List α}, L.Perm M → Nonempty (ListRearrangement L M)
  | L, [], h => by obtain rfl := h.eq_nil; exact ⟨nil⟩
  | L, y :: M, h => by
    obtain ⟨L', ⟨e⟩⟩ := ListExtraction.nonempty (h.mem_iff.2 List.mem_cons_self)
    exact (nonempty ((e.perm.symm.trans h).cons_inv)).map (cons e)

/-- A list without repetition is rearranged into another in one way. -/
theorem unique {L M : List α} (hL : L.Nodup) (r : ListRearrangement L M) :
    ∀ s : ListRearrangement L M, r = s := by
  induction r with
  | nil => intro s; cases s; rfl
  | cons e r ih =>
    intro s
    cases s with
    | cons e' r' =>
      cases e.unique hL e'
      rw [ih (e.nodup hL).2 r']

/-- The rearrangement that keeps a list. -/
def refl : ∀ L : List α, ListRearrangement L L
  | [] => nil
  | a :: L => cons (ListExtraction.head a L) (refl L)

end ListRearrangement

variable [BraidedCategory C]

/-- Exchanging the two first factors by the braiding of the first with the second. -/
def braidingFront (X Y Z : C) : X ⊗ Y ⊗ Z ≅ Y ⊗ X ⊗ Z :=
  (α_ X Y Z).symm ≪≫ whiskerRightIso (β_ X Y) Z ≪≫ α_ Y X Z

/-- The exchange at the front is natural. -/
theorem braidingFront_naturality {X X' Y Y' Z Z' : C} (p : X ⟶ X') (q : Y ⟶ Y') (r : Z ⟶ Z') :
    (p ⊗ₘ q ⊗ₘ r) ≫ (braidingFront X' Y' Z').hom =
      (braidingFront X Y Z).hom ≫ (q ⊗ₘ p ⊗ₘ r) := by
  simp only [braidingFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    ← tensorHom_id]
  rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, braiding_naturality,
    Category.comp_id, ← associator_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The exchange at the front is natural in the factors behind. -/
@[reassoc]
theorem braidingFront_naturality_right (X Y : C) {Z Z' : C} (r : Z ⟶ Z') :
    X ◁ Y ◁ r ≫ (braidingFront X Y Z').hom = (braidingFront X Y Z).hom ≫ Y ◁ X ◁ r := by
  simpa only [← id_tensorHom] using braidingFront_naturality (𝟙 X) (𝟙 Y) r

/-- The Yang–Baxter equation for exchanges at the front. -/
theorem braidingFront_yang_baxter (A M N R : C) :
    (braidingFront A M (N ⊗ R)).hom ≫ M ◁ (braidingFront A N R).hom ≫
        (braidingFront M N (A ⊗ R)).hom =
      A ◁ (braidingFront M N R).hom ≫ (braidingFront A N (M ⊗ R)).hom ≫
        N ◁ (braidingFront A M R).hom := by
  calc _ = 𝟙 _ ⊗≫ ((α_ A M N).inv ≫ (β_ A M).hom ▷ N ≫ (α_ M A N).hom ≫ M ◁ (β_ A N).hom ≫
        (α_ M N A).inv ≫ (β_ M N).hom ▷ A ≫ (α_ N M A).hom) ▷ R ⊗≫ 𝟙 _ := by
        simp only [braidingFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
        monoidal
    _ = _ := by
        rw [BraidedCategory.yang_baxter]
        simp only [braidingFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
        monoidal

variable (f : α → C)

/-- A label is brought to the front by braiding each label before it with it. -/
def ListExtraction.braid : ∀ {L L' : List α} {y : α},
    ListExtraction L y L' → (tensorList f L ≅ f y ⊗ tensorList f L')
  | _, _, _, head _ _ => Iso.refl _
  | _, _, _, tail a e => whiskerLeftIso (f a) e.braid ≪≫ braidingFront _ _ _

/-- The positive braid of a rearrangement. -/
def ListRearrangement.braid : ∀ {L M : List α},
    ListRearrangement L M → (tensorList f L ≅ tensorList f M)
  | _, _, nil => Iso.refl _
  | _, _, cons e r => e.braid f ≪≫ whiskerLeftIso _ r.braid

variable {f}

/-- Bringing to the front is natural. -/
theorem ListExtraction.braid_naturality {g : α → C} (η : ∀ a, f a ⟶ g a) {L L' : List α}
    {y : α} (e : ListExtraction L y L') :
    tensorListMap η L ≫ (e.braid g).hom = (e.braid f).hom ≫ (η y ⊗ₘ tensorListMap η L') := by
  induction e with
  | head a L => simp [ListExtraction.braid]
  | @tail a L L' y e ih =>
    have key : ∀ {X X' Y Y' A A' B B' : C} (p : X ⟶ X') (r : Y ⟶ Y') (q : Y ⟶ A ⊗ B)
        (q' : Y' ⟶ A' ⊗ B') (s : A ⟶ A') (t : B ⟶ B'), r ≫ q' = q ≫ (s ⊗ₘ t) →
        (p ⊗ₘ r) ≫ X' ◁ q' ≫ (braidingFront X' A' B').hom =
          (X ◁ q ≫ (braidingFront X A B).hom) ≫ (s ⊗ₘ p ⊗ₘ t) := by
      intro X X' Y Y' A A' B B' p r q q' s t h
      simp only [← id_tensorHom, Category.assoc, ← braidingFront_naturality,
        tensorHom_comp_tensorHom_assoc, h, Category.comp_id, Category.id_comp]
    exact key _ _ _ _ _ _ ih

/-- The braid of a rearrangement is natural. -/
theorem ListRearrangement.braid_naturality {g : α → C} (η : ∀ a, f a ⟶ g a) {L M : List α}
    (r : ListRearrangement L M) :
    tensorListMap η L ≫ (r.braid g).hom = (r.braid f).hom ≫ tensorListMap η M := by
  induction r with
  | nil => simp [ListRearrangement.braid]
  | @cons L L' M y e r ih =>
    have key : ∀ {X X' Y Y' B B' D D' : C} (m : X ⟶ X') (q : X ⟶ Y ⊗ B) (q' : X' ⟶ Y' ⊗ B')
        (p : Y ⟶ Y') (t : B ⟶ B') (c : B ⟶ D) (c' : B' ⟶ D') (u : D ⟶ D'),
        m ≫ q' = q ≫ (p ⊗ₘ t) → t ≫ c' = c ≫ u →
        m ≫ q' ≫ Y' ◁ c' = (q ≫ Y ◁ c) ≫ (p ⊗ₘ u) := by
      intro X X' Y Y' B B' D D' m q q' p t c c' u h h'
      rw [reassoc_of% h]
      simp only [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom, h', Category.comp_id,
        Category.id_comp]
    exact key _ _ _ _ _ _ _ _ (e.braid_naturality η) ih

/-- The rearrangement that keeps a list does nothing. -/
theorem ListRearrangement.braid_refl : ∀ L : List α, (refl L).braid f = Iso.refl _
  | [] => rfl
  | a :: L => by
    ext
    simp [refl, ListRearrangement.braid, ListExtraction.braid, braid_refl L]

/-- Two labels brought to the front in either order: if `m` is before `n`, the order `n`, `m`
takes one crossing more. -/
theorem ListExtraction.exists_comm {L L₁ L₂ : List α} {m n : α} (e₁ : ListExtraction L m L₁)
    (hL : L.Nodup) (hb : [m, n].Sublist L) (e₂ : ListExtraction L₁ n L₂) :
    ∃ L₃, ∃ (e₃ : ListExtraction L n L₃) (e₄ : ListExtraction L₃ m L₂),
      (e₁.braid f).hom ≫ f m ◁ (e₂.braid f).hom ≫ (braidingFront (f m) (f n) _).hom =
        (e₃.braid f).hom ≫ f n ◁ (e₄.braid f).hom := by
  induction e₁ generalizing L₂ with
  | head a L =>
    refine ⟨_, tail a e₂, head a L₂, ?_⟩
    simp [ListExtraction.braid]
  | @tail a L L' m e₁ ih =>
    obtain ⟨haL, hL'⟩ := List.nodup_cons.1 hL
    cases e₂ with
    | head =>
      exfalso
      rcases List.sublist_cons_iff.1 hb with h | ⟨t, ht, -⟩
      · exact haL (h.subset (by simp))
      · exact haL ((List.cons.inj ht).1 ▸ e₁.mem)
    | @tail _ _ L₂' _ e₂ =>
      have hb' : [m, n].Sublist L := by
        rcases List.sublist_cons_iff.1 hb with h | ⟨t, ht, -⟩
        · exact h
        · exact absurd ((List.cons.inj ht).1 ▸ e₁.mem) haL
      obtain ⟨L₃, e₃, e₄, he⟩ := ih hL' hb' e₂
      refine ⟨a :: L₃, tail a e₃, tail a e₄, ?_⟩
      simp only [ListExtraction.braid, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp,
        Category.assoc, tensorList_cons]
      have he' := congrArg (fun k => f a ◁ k) he
      simp only [whiskerLeft_comp] at he'
      rw [← braidingFront_naturality_right_assoc, braidingFront_yang_baxter, reassoc_of% he',
        braidingFront_naturality_right_assoc]

/-- The label `n` is taken out before or after a rearrangement that does not carry another label
in front of it. -/
theorem ListRearrangement.exists_extract {M M' : List α} {n : α} (e : ListExtraction M n M') :
    ∀ {L : List α} (r : ListRearrangement L M), L.Nodup →
      (∀ a, [a, n].Sublist M → [a, n].Sublist L) →
      ∃ L', ∃ (e' : ListExtraction L n L') (r' : ListRearrangement L' M'),
        (r.braid f).hom ≫ (e.braid f).hom = (e'.braid f).hom ≫ f n ◁ (r'.braid f).hom := by
  induction e with
  | head a M =>
    intro L r _ _
    cases r with
    | cons e₁ r₁ => exact ⟨_, e₁, r₁, by simp [ListRearrangement.braid, ListExtraction.braid]⟩
  | @tail m M M' n e ih =>
    intro L r hL hn
    cases r with
    | @cons _ L₁ _ _ e₁ r₁ =>
      have hne : m ≠ n := fun h => (e₁.nodup hL).1 (h ▸ r₁.perm.mem_iff.2 e.mem)
      obtain ⟨L₂, e₂, r₂, h₂⟩ := ih r₁ (e₁.nodup hL).2 fun a ha => by
        have h := hn a (ha.trans (List.sublist_cons_self _ _))
        have ha' : a ∈ L₁ := r₁.perm.mem_iff.2 (ha.subset (by simp))
        have ham : a ≠ m := fun h' => (e₁.nodup hL).1 (h' ▸ ha')
        exact e₁.sublist_of_ne h ham hne.symm
      obtain ⟨L₃, e₃, e₄, h₃⟩ := e₁.exists_comm (f := f) hL
        (hn m (List.Sublist.cons_cons m (List.singleton_sublist.2 e.mem))) e₂
      refine ⟨L₃, e₃, cons e₄ r₂, ?_⟩
      simp only [ListRearrangement.braid, ListExtraction.braid, Iso.trans_hom, whiskerLeftIso_hom,
        whiskerLeft_comp, Category.assoc, tensorList_cons]
      rw [← whiskerLeft_comp_assoc, h₂, whiskerLeft_comp_assoc, braidingFront_naturality_right,
        reassoc_of% h₃]

/-- Rearrangements compose to a rearrangement when no pair is crossed twice. -/
theorem ListRearrangement.exists_comp {M N : List α} (s : ListRearrangement M N) :
    ∀ {L : List α} (r : ListRearrangement L M), L.Nodup →
      (∀ a b, [a, b].Sublist L → [b, a].Sublist M → [b, a].Sublist N) →
      ∃ t : ListRearrangement L N, (t.braid f).hom = (r.braid f).hom ≫ (s.braid f).hom := by
  induction s with
  | nil =>
    intro L r _ _
    exact ⟨r, (Category.comp_id _).symm⟩
  | @cons M M' N n e s ih =>
    intro L r hL hinv
    have hM : M.Nodup := r.perm.nodup_iff.1 hL
    obtain ⟨hnM', -⟩ := e.nodup hM
    have hnN : n ∉ N := fun h => hnM' (s.perm.mem_iff.2 h)
    have hfirst : ∀ {a b : α}, [a, b].Sublist (n :: N) → a ≠ n → [a, b].Sublist N :=
      fun h ha => (List.sublist_cons_iff.1 h).resolve_right fun ⟨_, ht, _⟩ =>
        ha (List.cons.inj ht).1
    obtain ⟨L', e', r', h⟩ := ListRearrangement.exists_extract (f := f) e r hL fun a ha => by
      have hne : a ≠ n := fun h => by simpa [h] using hM.sublist ha
      refine (sublist_pair_or (r.perm.mem_iff.2 (ha.subset (by simp)))
        (r.perm.mem_iff.2 (ha.subset (by simp))) hne).resolve_right fun hb => ?_
      exact hnN ((hfirst (hinv n a hb ha) hne).subset (by simp))
    obtain ⟨t, ht⟩ := ih r' (e'.nodup hL).2 fun a b ha hb => hfirst
      (hinv a b (ha.trans e'.sublist) (hb.trans e.sublist))
      fun h => hnM' (h ▸ hb.subset (by simp))
    refine ⟨cons e' t, ?_⟩
    show (e'.braid f).hom ≫ f n ◁ (t.braid f).hom =
      (r.braid f).hom ≫ (e.braid f).hom ≫ f n ◁ (s.braid f).hom
    rw [ht, whiskerLeft_comp, reassoc_of% h]

/-- An extraction from the first of two lists. -/
def ListExtraction.append : ∀ {L L' : List α} {y : α}, ListExtraction L y L' →
    ∀ M : List α, ListExtraction (L ++ M) y (L' ++ M)
  | _, _, _, head a L, M => head a (L ++ M)
  | _, _, _, tail a e, M => tail a (e.append M)

/-- Rearrangements of two lists, side by side. -/
def ListRearrangement.append : ∀ {L M L₂ M₂ : List α}, ListRearrangement L M →
    ListRearrangement L₂ M₂ → ListRearrangement (L ++ L₂) (M ++ M₂)
  | _, _, _, _, nil, s => s
  | _, _, _, _, @cons _ _ _ _ _ e r, s => cons (e.append _) (r.append s)

/-- Bringing to the front does not see a list behind. -/
theorem ListExtraction.braid_append {L L' : List α} {y : α} (e : ListExtraction L y L')
    (M : List α) :
    ((e.append M).braid f).hom ≫ f y ◁ (tensorListAppendIso f L' M).hom ≫
        (α_ _ _ _).inv =
      (tensorListAppendIso f L M).hom ≫ (e.braid f).hom ▷ tensorList f M := by
  induction e with
  | head a L => simp [ListExtraction.append, ListExtraction.braid]
  | @tail a L L' y e ih =>
    have key : ∀ {A Y X X' R X₁ R' : C} (u : X ⟶ Y ⊗ X') (c : X' ⟶ R ⊗ R')
        (d : X ⟶ X₁ ⊗ R') (v : X₁ ⟶ Y ⊗ R), u ≫ Y ◁ c ≫ (α_ Y R R').inv = d ≫ v ▷ R' →
        (A ◁ u ≫ (braidingFront A Y X').hom) ≫ Y ◁ (A ◁ c ≫ (α_ A R R').inv) ≫
            (α_ Y (A ⊗ R) R').inv =
          (A ◁ d ≫ (α_ A X₁ R').inv) ≫ (A ◁ v ≫ (braidingFront A Y R).hom) ▷ R' := by
      intro A Y X X' R X₁ R' u c d v h
      calc _ = A ◁ u ≫ ((braidingFront A Y X').hom ≫ Y ◁ A ◁ c) ⊗≫ 𝟙 _ := by monoidal
        _ = A ◁ (u ≫ Y ◁ c ≫ (α_ Y R R').inv) ≫ A ◁ (α_ Y R R').hom ≫
            (braidingFront A Y (R ⊗ R')).hom ⊗≫ 𝟙 _ := by
          rw [← braidingFront_naturality_right]
          monoidal
        _ = _ := by
          rw [h]
          simp only [braidingFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          monoidal
    exact key _ _ _ _ ih

/-- The braid of two rearrangements side by side is the product of theirs. -/
theorem ListRearrangement.braid_append {L M L₂ M₂ : List α} (r : ListRearrangement L M)
    (s : ListRearrangement L₂ M₂) :
    ((r.append s).braid f).hom ≫ (tensorListAppendIso f M M₂).hom =
      (tensorListAppendIso f L L₂).hom ≫ ((r.braid f).hom ⊗ₘ (s.braid f).hom) := by
  induction r with
  | nil =>
    exact (leftUnitor_inv_naturality _).trans (congrArg (_ ≫ ·) (id_tensorHom _ _).symm)
  | @cons L L' M y e r ih =>
    have key : ∀ {X X₁ X' R Y₁ Q P P₂ Q₂ : C} {Y : C} (a : X ⟶ Y ⊗ X') (b : X' ⟶ R)
        (c : R ⟶ Q ⊗ Q₂) (d : X ⟶ X₁ ⊗ P₂) (v : X₁ ⟶ Y ⊗ P) (x : X' ⟶ P ⊗ P₂) (p : P ⟶ Q)
        (q : P₂ ⟶ Q₂), b ≫ c = x ≫ (p ⊗ₘ q) → a ≫ Y ◁ x ≫ (α_ Y P P₂).inv = d ≫ v ▷ P₂ →
        Y₁ = Y ⊗ Q → (a ≫ Y ◁ b) ≫ Y ◁ c ≫ (α_ Y Q Q₂).inv = d ≫ ((v ≫ Y ◁ p) ⊗ₘ q) := by
      intro X X₁ X' R Y₁ Q P P₂ Q₂ Y a b c d v x p q h h' _
      rw [Category.assoc, ← whiskerLeft_comp_assoc, h]
      calc _ = (a ≫ Y ◁ x ≫ (α_ Y P P₂).inv) ≫ (Y ◁ p ⊗ₘ q) := by
            rw [whiskerLeft_comp_assoc, Category.assoc, Category.assoc, ← id_tensorHom Y (p ⊗ₘ q),
              associator_inv_naturality, id_tensorHom Y p]
        _ = _ := by
            rw [h', Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    exact key _ _ _ _ _ _ _ _ ih (e.braid_append L₂) rfl

/-- A composite exchange at the front: a product in the first place. -/
theorem braidingFront_tensor_left (A A' Y Z : C) :
    (braidingFront (A ⊗ A') Y Z).hom = (α_ A A' (Y ⊗ Z)).hom ≫
      A ◁ (braidingFront A' Y Z).hom ≫ (braidingFront A Y (A' ⊗ Z)).hom ≫
        Y ◁ (α_ A A' Z).inv := by
  simp only [braidingFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    braiding_tensor_left_hom]
  monoidal

/-- A composite exchange at the front: a product in the second place. -/
theorem braidingFront_tensor_right (A Y Y' Z : C) :
    (braidingFront A (Y ⊗ Y') Z).hom = A ◁ (α_ Y Y' Z).hom ≫
      (braidingFront A Y (Y' ⊗ Z)).hom ≫ Y ◁ (braidingFront A Y' Z).hom ≫
        (α_ Y Y' (A ⊗ Z)).inv := by
  simp only [braidingFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    braiding_tensor_right_hom]
  monoidal

/-- Exchanging with the unit does nothing. -/
theorem braidingFront_unit_left (Y Z : C) :
    (braidingFront (𝟙_ C) Y Z).hom = (λ_ (Y ⊗ Z)).hom ≫ Y ◁ (λ_ Z).inv := by
  simp only [braidingFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    braiding_tensorUnit_left]
  monoidal

/-- Exchanging with the unit does nothing. -/
theorem braidingFront_unit_right (A Z : C) :
    (braidingFront A (𝟙_ C) Z).hom = A ◁ (λ_ Z).hom ≫ (λ_ (A ⊗ Z)).inv := by
  simp only [braidingFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    braiding_tensorUnit_right]
  monoidal

/-- The labels of `B`, taken out of a list one after the other. -/
inductive ListExtractions : List α → List α → List α → Type w
  | nil (L : List α) : ListExtractions L [] L
  | cons {L L' L'' B : List α} {y : α} :
      ListExtraction L y L' → ListExtractions L' B L'' → ListExtractions L (y :: B) L''

namespace ListExtractions

/-- A block at the front. -/
def ofAppend : ∀ B L : List α, ListExtractions (B ++ L) B L
  | [], L => nil L
  | a :: B, L => cons (ListExtraction.head a (B ++ L)) (ofAppend B L)

/-- A block behind one more label. -/
def tail (a : α) : ∀ {L B L' : List α},
    ListExtractions L B L' → ListExtractions (a :: L) B (a :: L')
  | _, _, _, nil L => nil (a :: L)
  | _, _, _, cons e es => cons (ListExtraction.tail a e) (es.tail a)

/-- A block behind a list. -/
def behind : ∀ (A : List α) {L B L' : List α},
    ListExtractions L B L' → ListExtractions (A ++ L) B (A ++ L')
  | [], _, _, _, es => es
  | a :: A, _, _, _, es => (behind A es).tail a

/-- A block is brought to the front, then the rest is rearranged. -/
def toRearrangement : ∀ {L B L' N : List α},
    ListExtractions L B L' → ListRearrangement L' N → ListRearrangement L (B ++ N)
  | _, _, _, _, nil _, r => r
  | _, _, _, _, cons e es, r => ListRearrangement.cons e (es.toRearrangement r)

variable (f) in
/-- A block is brought to the front by braiding. -/
def braid : ∀ {L B L' : List α},
    ListExtractions L B L' → (tensorList f L ≅ tensorList f B ⊗ tensorList f L')
  | _, _, _, nil L => (λ_ (tensorList f L)).symm
  | _, _, _, cons e es =>
    e.braid f ≪≫ whiskerLeftIso _ (es.braid) ≪≫ (α_ _ _ _).symm

/-- A block at the front is only rebracketed. -/
theorem braid_ofAppend : ∀ B L : List α,
    ((ofAppend B L).braid f).hom = (tensorListAppendIso f B L).hom
  | [], L => rfl
  | a :: B, L => by
    simp [ofAppend, ListExtractions.braid, ListExtraction.braid, braid_ofAppend B L]

/-- A label before a block braids with the whole block. -/
theorem braid_tail (a : α) {L B L' : List α} (es : ListExtractions L B L') :
    ((es.tail a).braid f).hom =
      f a ◁ (es.braid f).hom ≫ (braidingFront (f a) (tensorList f B) _).hom := by
  induction es with
  | nil L =>
    simp [ListExtractions.tail, ListExtractions.braid, braidingFront_unit_right]
  | @cons L L' L'' B y e es ih =>
    have key : ∀ {A Y Z X X' P : C} (u : X ⟶ Y ⊗ X') (v : X' ⟶ P ⊗ Z)
        (w : A ⊗ X' ⟶ P ⊗ A ⊗ Z), w = A ◁ v ≫ (braidingFront A P Z).hom →
        (A ◁ u ≫ (braidingFront A Y X').hom) ≫ Y ◁ w ≫ (α_ Y P (A ⊗ Z)).inv =
          A ◁ (u ≫ Y ◁ v ≫ (α_ Y P Z).inv) ≫ (braidingFront A (Y ⊗ P) Z).hom := by
      intro A Y Z X X' P u v w h
      simp only [h, braidingFront_tensor_right, whiskerLeft_comp, Category.assoc]
      rw [← braidingFront_naturality_right_assoc]
      simp only [← whiskerLeft_comp_assoc, Iso.inv_hom_id, Category.comp_id]
    exact key _ _ _ ih

/-- A list before a block braids with the whole block. -/
theorem braid_behind : ∀ (A : List α) {L B L' : List α} (es : ListExtractions L B L'),
    ((es.behind A).braid f).hom ≫ tensorList f B ◁ (tensorListAppendIso f A L').hom =
      (tensorListAppendIso f A L).hom ≫ tensorList f A ◁ (es.braid f).hom ≫
        (braidingFront (tensorList f A) (tensorList f B) _).hom
  | [], L, B, L', es => by
    simp [behind, braidingFront_unit_left]
  | a :: A, L, B, L', es => by
    have key : ∀ {X Y P P' Q Z W : C} (u : X ⟶ Y ⊗ P) (c : P ⟶ Q ⊗ P') (d : X ⟶ Q ⊗ Z)
        (v : Z ⟶ Y ⊗ P'), u ≫ Y ◁ c = d ≫ Q ◁ v ≫ (braidingFront Q Y P').hom →
        (W ◁ u ≫ (braidingFront W Y P).hom) ≫ Y ◁ (W ◁ c ≫ (α_ W Q P').inv) =
          (W ◁ d ≫ (α_ W Q Z).inv) ≫ (W ⊗ Q) ◁ v ≫ (braidingFront (W ⊗ Q) Y P').hom := by
      intro X Y P P' Q Z W u c d v h
      rw [braidingFront_tensor_left, whiskerLeft_comp, Category.assoc,
        ← braidingFront_naturality_right_assoc, ← whiskerLeft_comp_assoc, h]
      monoidal
    show ((es.behind A).tail a |>.braid f).hom ≫ _ = _
    rw [braid_tail]
    exact key _ _ _ _ (braid_behind A es)

/-- A block brought to the front, then the braid of the rest. -/
theorem braid_toRearrangement {L B L' N : List α} (es : ListExtractions L B L')
    (r : ListRearrangement L' N) :
    ((es.toRearrangement r).braid f).hom ≫ (tensorListAppendIso f B N).hom =
      (es.braid f).hom ≫ tensorList f B ◁ (r.braid f).hom := by
  induction es with
  | nil L => exact leftUnitor_inv_naturality _
  | @cons L L' L'' B y e es ih =>
    have key : ∀ {X Y X' R P Q R' : C} (a : X ⟶ Y ⊗ X') (b : X' ⟶ R) (c : R ⟶ P ⊗ R')
        (d : X' ⟶ P ⊗ Q) (v : Q ⟶ R'), b ≫ c = d ≫ P ◁ v →
        (a ≫ Y ◁ b) ≫ Y ◁ c ≫ (α_ Y P R').inv =
          (a ≫ Y ◁ d ≫ (α_ Y P Q).inv) ≫ (Y ⊗ P) ◁ v := by
      intro X Y X' R P Q R' a b c d v h
      rw [Category.assoc, ← whiskerLeft_comp_assoc, h]
      monoidal
    exact key _ _ _ _ _ (ih r)

end ListExtractions

/-- An extraction of a block, from that of its name. -/
theorem ListExtraction.exists_flatMap {β : Type*} (B : β → List α) {L L' : List β} {b : β}
    (e : ListExtraction L b L') :
    ∃ es : ListExtractions (L.flatMap B) (B b) (L'.flatMap B),
      (es.braid f).hom ≫ tensorList f (B b) ◁ (tensorListFlatMapIso f B L').hom =
        (tensorListFlatMapIso f B L).hom ≫ (e.braid fun b => tensorList f (B b)).hom := by
  induction e with
  | head a L =>
    refine ⟨ListExtractions.ofAppend (B a) (L.flatMap B), ?_⟩
    rw [ListExtractions.braid_ofAppend]
    exact (Category.comp_id _).symm
  | @tail a L L' y e ih =>
    obtain ⟨es, he⟩ := ih
    refine ⟨es.behind (B a), ?_⟩
    have key : ∀ {X Y P P' Q Z R R' : C} (u : X ⟶ Y ⊗ P) (c : P ⟶ Q ⊗ P') (d : X ⟶ Q ⊗ Z)
        (v : Z ⟶ Y ⊗ P') (i : P' ⟶ R') (j : Z ⟶ R) (w : R ⟶ Y ⊗ R'),
        u ≫ Y ◁ c = d ≫ Q ◁ v ≫ (braidingFront Q Y P').hom → v ≫ Y ◁ i = j ≫ w →
        u ≫ Y ◁ (c ≫ Q ◁ i) = (d ≫ Q ◁ j) ≫ Q ◁ w ≫ (braidingFront Q Y R').hom := by
      intro X Y P P' Q Z R R' u c d v i j w h h'
      rw [whiskerLeft_comp, reassoc_of% h, ← braidingFront_naturality_right,
        ← whiskerLeft_comp_assoc, h', whiskerLeft_comp_assoc, Category.assoc]
    exact key _ _ _ _ _ _ _ (es.braid_behind (B a)) he

/-- A rearrangement of blocks is one of their labels. -/
theorem ListRearrangement.exists_flatMap {β : Type*} (B : β → List α) {L M : List β}
    (r : ListRearrangement L M) :
    ∃ s : ListRearrangement (L.flatMap B) (M.flatMap B),
      (s.braid f).hom ≫ (tensorListFlatMapIso f B M).hom =
        (tensorListFlatMapIso f B L).hom ≫ (r.braid fun b => tensorList f (B b)).hom := by
  induction r with
  | nil => exact ⟨nil, rfl⟩
  | @cons L L' M b e r ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨es, he⟩ := e.exists_flatMap (f := f) B
    refine ⟨es.toRearrangement s, ?_⟩
    have key : ∀ {X Y P Q P' Q' K X₁ : C} (a : X ⟶ Q) (c : Q ⟶ Y ⊗ P') (es : X ⟶ Y ⊗ P)
        (v : P ⟶ P') (i : P' ⟶ Q') (j : P ⟶ K) (d : X ⟶ X₁) (t : X₁ ⟶ Y ⊗ K) (w : K ⟶ Q'),
        a ≫ c = es ≫ Y ◁ v → v ≫ i = j ≫ w → es ≫ Y ◁ j = d ≫ t →
        a ≫ c ≫ Y ◁ i = d ≫ t ≫ Y ◁ w := by
      intro X Y P Q P' Q' K X₁ a c es v i j d t w h h' h''
      rw [reassoc_of% h, ← whiskerLeft_comp, h', whiskerLeft_comp, reassoc_of% h'']
    exact key _ _ _ _ _ _ _ _ _ (es.braid_toRearrangement s) hs he

/-- An extraction of relabelled lists. -/
def ListExtraction.map {β : Type w} (g : β → α) : ∀ {L L' : List β} {y : β},
    ListExtraction L y L' → ListExtraction (L.map g) (g y) (L'.map g)
  | _, _, _, head a L => head (g a) (L.map g)
  | _, _, _, tail a e => tail (g a) (e.map g)

/-- A rearrangement of relabelled lists. -/
def ListRearrangement.map {β : Type w} (g : β → α) : ∀ {L M : List β},
    ListRearrangement L M → ListRearrangement (L.map g) (M.map g)
  | _, _, nil => nil
  | _, _, cons e r => cons (e.map g) (r.map g)

/-- Bringing to the front commutes with relabelling. -/
theorem ListExtraction.braid_map {β : Type w} (g : β → α) {L L' : List β} {y : β}
    (e : ListExtraction L y L') :
    ((e.map g).braid f).hom ≫ f (g y) ◁ (tensorListRelabelIso f g L').hom =
      (tensorListRelabelIso f g L).hom ≫ (e.braid fun b => f (g b)).hom := by
  induction e with
  | head a L => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | @tail a L L' y e ih =>
    have key : ∀ {A Y X X₁ P P' : C} (u : X ⟶ Y ⊗ P) (i : P ⟶ P') (j : X ⟶ X₁)
        (v : X₁ ⟶ Y ⊗ P'), u ≫ Y ◁ i = j ≫ v →
        (A ◁ u ≫ (braidingFront A Y P).hom) ≫ Y ◁ A ◁ i =
          A ◁ j ≫ A ◁ v ≫ (braidingFront A Y P').hom := by
      intro A Y X X₁ P P' u i j v h
      rw [Category.assoc, ← braidingFront_naturality_right, ← whiskerLeft_comp_assoc, h,
        whiskerLeft_comp_assoc]
    exact key _ _ _ _ ih

/-- The braid of a rearrangement commutes with relabelling. -/
theorem ListRearrangement.braid_map {β : Type w} (g : β → α) {L M : List β}
    (r : ListRearrangement L M) :
    ((r.map g).braid f).hom ≫ (tensorListRelabelIso f g M).hom =
      (tensorListRelabelIso f g L).hom ≫ (r.braid fun b => f (g b)).hom := by
  induction r with
  | nil => rfl
  | @cons L L' M b e r ih =>
    have key : ∀ {X Y X' R P P' X₁ : C} (a : X ⟶ Y ⊗ X') (c : X' ⟶ R) (i : R ⟶ P')
        (j : X' ⟶ P) (d : X ⟶ X₁) (t : X₁ ⟶ Y ⊗ P) (w : P ⟶ P'),
        c ≫ i = j ≫ w → a ≫ Y ◁ j = d ≫ t → (a ≫ Y ◁ c) ≫ Y ◁ i = d ≫ t ≫ Y ◁ w := by
      intro X Y X' R P P' X₁ a c i j d t w h h'
      rw [Category.assoc, ← whiskerLeft_comp, h, whiskerLeft_comp, reassoc_of% h']
    exact key _ _ _ _ _ _ _ ih (e.braid_map g)

variable {L M N : List α}

variable (f) in
/-- The positive braid from a list to a rearrangement of it: every pair that changes its order is
crossed once, by the braiding `β_` of the earlier label with the later one. The lists are
meant to be without repetition; otherwise equal labels are matched in an unspecified way. -/
def positiveBraid (h : L.Perm M) : tensorList f L ≅ tensorList f M :=
  (Classical.choice (ListRearrangement.nonempty h)).braid f

/-- For a list without repetition every rearrangement gives the positive braid. -/
theorem positiveBraid_eq (hL : L.Nodup) (h : L.Perm M) (r : ListRearrangement L M) :
    positiveBraid f h = r.braid f := by
  rw [positiveBraid, r.unique hL (Classical.choice (ListRearrangement.nonempty h))]

/-- The positive braid is natural in the objects. -/
theorem positiveBraid_naturality {g : α → C} (η : ∀ a, f a ⟶ g a) (h : L.Perm M) :
    tensorListMap η L ≫ (positiveBraid g h).hom = (positiveBraid f h).hom ≫ tensorListMap η M :=
  ListRearrangement.braid_naturality η _

variable (C) in
/-- The positive braid as an isomorphism of functors of the objects. -/
def positiveBraidNatIso (h : L.Perm M) : tensorListFunctor C L ≅ tensorListFunctor C M :=
  NatIso.ofComponents (fun f => positiveBraid f h) fun η => positiveBraid_naturality η h

/-- Keeping the order is the identity. -/
theorem positiveBraid_refl (hL : L.Nodup) (h : L.Perm L) : positiveBraid f h = Iso.refl _ := by
  rw [positiveBraid_eq hL h (ListRearrangement.refl L), ListRearrangement.braid_refl]

/-- Positive braids compose when no pair is crossed twice: a pair in one order in `L` and in the
other in `M` keeps that other order in `N`. -/
theorem positiveBraid_trans (hL : L.Nodup) (h : L.Perm M) (h' : M.Perm N)
    (hinv : ∀ a b, [a, b].Sublist L → [b, a].Sublist M → [b, a].Sublist N) :
    positiveBraid f h ≪≫ positiveBraid f h' = positiveBraid f (h.trans h') := by
  obtain ⟨r⟩ := ListRearrangement.nonempty h
  obtain ⟨s⟩ := ListRearrangement.nonempty h'
  obtain ⟨t, ht⟩ := s.exists_comp (f := f) r hL hinv
  rw [positiveBraid_eq hL _ r, positiveBraid_eq (h.nodup_iff.1 hL) _ s, positiveBraid_eq hL _ t]
  exact Iso.ext ht.symm

/-- Rearrangements side by side give braids side by side. -/
theorem positiveBraid_append {L' M' : List α} (hL : (L ++ L').Nodup) (h : L.Perm M)
    (h' : L'.Perm M') :
    (positiveBraid f (h.append h')).hom ≫ (tensorListAppendIso f M M').hom =
      (tensorListAppendIso f L L').hom ≫
        ((positiveBraid f h).hom ⊗ₘ (positiveBraid f h').hom) := by
  obtain ⟨r⟩ := ListRearrangement.nonempty h
  obtain ⟨s⟩ := ListRearrangement.nonempty h'
  rw [positiveBraid_eq hL _ (r.append s), positiveBraid_eq hL.of_append_left _ r,
    positiveBraid_eq hL.of_append_right _ s, r.braid_append s]

/-- Two neighbours change their order by the braiding of the first with the second. -/
theorem positiveBraid_swap (l : List α) (a b : α) (m : List α) (hL : (l ++ a :: b :: m).Nodup)
    (h : (l ++ a :: b :: m).Perm (l ++ b :: a :: m)) :
    (positiveBraid f h).hom ≫ (tensorListAppendIso f l (b :: a :: m)).hom =
      (tensorListAppendIso f l (a :: b :: m)).hom ≫
        tensorList f l ◁ (braidingFront (f a) (f b) (tensorList f m)).hom := by
  rw [positiveBraid_eq hL h ((ListRearrangement.refl l).append (.cons (.tail a (.head b m))
      (.cons (.head a m) (ListRearrangement.refl m)))), ListRearrangement.braid_append,
    ListRearrangement.braid_refl]
  simp [ListRearrangement.braid, ListExtraction.braid, ListRearrangement.braid_refl]

/-- One label is brought to the front by the braiding of all before it with it. -/
theorem positiveBraid_front (l : List α) (a : α) (m : List α) (hL : (l ++ a :: m).Nodup)
    (h : (l ++ a :: m).Perm (a :: (l ++ m))) :
    (positiveBraid f h).hom ≫ f a ◁ (tensorListAppendIso f l m).hom =
      (tensorListAppendIso f l (a :: m)).hom ≫
        (braidingFront (tensorList f l) (f a) (tensorList f m)).hom := by
  let es := (ListExtractions.ofAppend [a] m).behind l
  have hb := ListExtractions.braid_behind (f := f) l (ListExtractions.ofAppend [a] m)
  rw [positiveBraid_eq hL h (es.toRearrangement (ListRearrangement.refl (l ++ m)))]
  have hr := es.braid_toRearrangement (f := f) (ListRearrangement.refl (l ++ m))
  rw [ListExtractions.braid_ofAppend] at hb
  rw [ListRearrangement.braid_refl] at hr
  have key : ∀ {X Y P X' Q : C} (p : X ⟶ Y ⊗ P) (s : X ⟶ (Y ⊗ 𝟙_ C) ⊗ P) (c : P ⟶ Q ⊗ X')
      (d : X ⟶ Q ⊗ Y ⊗ X'),
      p ≫ Y ◁ (λ_ P).inv ≫ (α_ Y (𝟙_ C) P).inv = s ≫ (Y ⊗ 𝟙_ C) ◁ (Iso.refl P).hom →
      s ≫ (Y ⊗ 𝟙_ C) ◁ c = d ≫ Q ◁ (Y ◁ (λ_ X').inv ≫ (α_ Y (𝟙_ C) X').inv) ≫
        (braidingFront Q (Y ⊗ 𝟙_ C) X').hom →
      p ≫ Y ◁ c = d ≫ (braidingFront Q Y X').hom := by
    intro X Y P X' Q p s c d h₁ h₂
    have hs : s = p ≫ (ρ_ Y).inv ▷ P := by simpa using h₁.symm
    subst hs
    have hn : Q ◁ (ρ_ Y).inv ▷ X' ≫ (braidingFront Q (Y ⊗ 𝟙_ C) X').hom =
        (braidingFront Q Y X').hom ≫ (ρ_ Y).inv ▷ (Q ⊗ X') := by
      simpa only [id_tensorHom, tensorHom_id, id_whiskerRight, whiskerLeft_id, id_tensorHom_id]
        using braidingFront_naturality (𝟙 Q) (ρ_ Y).inv (𝟙 X')
    have hco : Y ◁ (λ_ X').inv ≫ (α_ Y (𝟙_ C) X').inv = (ρ_ Y).inv ▷ X' := by monoidal
    have h3 : p ≫ Y ◁ c ≫ (ρ_ Y).inv ▷ (Q ⊗ X') =
        d ≫ (braidingFront Q Y X').hom ≫ (ρ_ Y).inv ▷ (Q ⊗ X') := by
      rw [whisker_exchange, ← Category.assoc, h₂, hco, hn]
    simpa using h3 =≫ (ρ_ Y).hom ▷ (Q ⊗ X')
  exact key _ _ _ _ hr hb

/-- A common first label stays. -/
theorem positiveBraid_cons (a : α) (hL : (a :: L).Nodup) (h : L.Perm M) :
    (positiveBraid f (h.cons a)).hom = f a ◁ (positiveBraid f h).hom := by
  obtain ⟨r⟩ := ListRearrangement.nonempty h
  rw [positiveBraid_eq hL _ (.cons (.head a L) r), positiveBraid_eq (List.nodup_cons.1 hL).2 h r]
  exact Category.id_comp _

/-- The two first labels change their order by the braiding of the first with the second. -/
theorem positiveBraid_swap_front (a b : α) (m : List α) (hL : (a :: b :: m).Nodup)
    (h : (a :: b :: m).Perm (b :: a :: m)) :
    (positiveBraid f h).hom = (braidingFront (f a) (f b) (tensorList f m)).hom := by
  rw [positiveBraid_eq hL h (.cons (.tail a (.head b m)) (.cons (.head a m) (.refl m)))]
  simp [ListRearrangement.braid, ListExtraction.braid, ListRearrangement.braid_refl]

/-- Blocks of neighbours, empty ones included, may be braided as wholes. -/
theorem positiveBraid_flatMap {β : Type*} (B : β → List α) {L' M' : List β} (hL' : L'.Nodup)
    (hL : (L'.flatMap B).Nodup) (h' : L'.Perm M') (h : (L'.flatMap B).Perm (M'.flatMap B)) :
    (positiveBraid f h).hom ≫ (tensorListFlatMapIso f B M').hom =
      (tensorListFlatMapIso f B L').hom ≫
        (positiveBraid (fun b => tensorList f (B b)) h').hom := by
  obtain ⟨r⟩ := ListRearrangement.nonempty h'
  obtain ⟨s, hs⟩ := r.exists_flatMap (f := f) B
  rw [positiveBraid_eq hL h s, positiveBraid_eq hL' h' r, hs]

/-- Relabelling injectively commutes with positive braids. -/
theorem positiveBraid_map {β : Type w} (g : β → α) {L' M' : List β} (hL : (L'.map g).Nodup)
    (h' : L'.Perm M') :
    (positiveBraid f (h'.map g)).hom ≫ (tensorListRelabelIso f g M').hom =
      (tensorListRelabelIso f g L').hom ≫ (positiveBraid (fun b => f (g b)) h').hom := by
  obtain ⟨r⟩ := ListRearrangement.nonempty h'
  rw [positiveBraid_eq hL _ (r.map g), positiveBraid_eq (hL.of_map g) h' r, r.braid_map g]

end Canon
