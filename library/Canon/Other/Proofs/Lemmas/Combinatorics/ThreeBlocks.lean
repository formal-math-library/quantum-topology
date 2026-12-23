import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Non-crossing matchings between three blocks

A finite linear order is cut into three consecutive blocks. At most one matching without
crossings joins no two points of one block: the numbers of pairs between the blocks follow from
the sizes of the blocks, and pairs between two blocks are nested. A matching that does join two
points of one block joins two neighbours there.

## Main results

* `Canon.ThreeBlocks.eq_of_noncrossing`
* `Canon.ThreeBlocks.exists_neighbour`
* `Canon.ThreeBlocks.exists_excess`, `Canon.ThreeBlocks.apply_of_middle`
-/

open Finset

namespace Canon.ThreeBlocks

variable {α : Type*} [LinearOrder α]

/-- An involution without fixed points and without crossings. -/
structure IsMatching (f : α → α) : Prop where
  involutive : Function.Involutive f
  ne : ∀ x, f x ≠ x
  noncrossing : ∀ x y, x < y → y < f x → ¬f x < f y

lemma IsMatching.mem_Ioo {f : α → α} (h : IsMatching f) {x y : α} (h₁ : x < y) (h₂ : y < f x) :
    x < f y ∧ f y < f x := by
  refine ⟨?_, lt_of_le_of_ne (not_lt.1 (h.noncrossing x y h₁ h₂)) fun e =>
    h₁.ne' (h.involutive.injective e)⟩
  rcases lt_trichotomy (f y) x with e | e | e
  · exact absurd (show f (f y) < f x by rwa [h.involutive y])
      (h.noncrossing (f y) x e (by rwa [h.involutive y]))
  · exact absurd (show y = f x by rw [← e, h.involutive y]) h₂.ne
  · exact e

/-- A matching that joins two points of a set without gaps joins two neighbours there. -/
theorem exists_neighbour [Finite α] {f : α → α} (h : IsMatching f) {S : Set α} [S.OrdConnected]
    {x : α} (hx : x ∈ S) (hfx : f x ∈ S) :
    ∃ a ∈ S, f a ∈ S ∧ a < f a ∧ ∀ z, a < z → f a ≤ z := by
  have : Fintype α := Fintype.ofFinite α
  classical
  obtain ⟨a₀, ha₀, hlt₀, hf₀⟩ : ∃ a ∈ S, a < f a ∧ f a ∈ S := by
    rcases lt_or_gt_of_ne (h.ne x) with e | e
    · exact ⟨f x, hfx, by rwa [h.involutive x], by rwa [h.involutive x]⟩
    · exact ⟨x, hx, e, hfx⟩
  set T : Finset α := univ.filter fun a => a ∈ S ∧ a < f a ∧ f a ∈ S with hT
  obtain ⟨a, ha, hmax⟩ := T.exists_max_image id ⟨a₀, by simp [hT, ha₀, hlt₀, hf₀]⟩
  simp only [hT, mem_filter, mem_univ, true_and, id_eq] at ha hmax
  refine ⟨a, ha.1, ha.2.2, ha.2.1, fun z hz => le_of_not_gt fun hzf => ?_⟩
  have hin := h.mem_Ioo hz hzf
  have hS : ∀ w, a < w → w < f a → w ∈ S := fun w h₁ h₂ =>
    Set.OrdConnected.out ‹_› ha.1 ha.2.2 ⟨h₁.le, h₂.le⟩
  rcases lt_or_gt_of_ne (h.ne z) with e | e
  · exact absurd (hmax (f z) ⟨hS _ hin.1 hin.2, by rwa [h.involutive z],
      by rw [h.involutive z]; exact hS _ hz hzf⟩) (not_le.2 hin.1)
  · exact absurd (hmax z ⟨hS _ hz hzf, e, hS _ hin.1 hin.2⟩) (not_le.2 hz)

variable [Fintype α] (blk : α → Fin 3)

/-- The points of the first block joined to the second, and so on. -/
private def joined (f : α → α) (i j : Fin 3) : Finset α :=
  univ.filter fun x => blk x = i ∧ blk (f x) = j

private lemma card_joined_comm {f : α → α} (h : IsMatching f) (i j : Fin 3) :
    (joined blk f i j).card = (joined blk f j i).card := by
  refine card_bij' (fun x _ => f x) (fun x _ => f x) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => h.involutive x) fun x _ => h.involutive x
  all_goals
    simp only [joined, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.2, by rw [h.involutive x]; exact hx.1⟩

private lemma card_block {f : α → α} (hblk : ∀ x, blk (f x) ≠ blk x) {i j k : Fin 3}
    (hijk : ∀ l, l = i ∨ l = j ∨ l = k) (hjk : j ≠ k) :
    (univ.filter fun x => blk x = i).card =
      (joined blk f i j).card + (joined blk f i k).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [joined, mem_filter, mem_univ, true_and, mem_union]
    refine ⟨fun hx => ?_, fun hx => hx.elim And.left And.left⟩
    rcases hijk (blk (f x)) with e | e | e
    · exact absurd (e.trans hx.symm) (hblk x)
    · exact Or.inl ⟨hx, e⟩
    · exact Or.inr ⟨hx, e⟩
  · rw [disjoint_left]
    intro x hx hx'
    simp only [joined, mem_filter, mem_univ, true_and] at hx hx'
    exact hjk (hx.2.symm.trans hx'.2)

variable {blk}

/-- Between two neighbouring blocks a pair encloses as many points of one as of the other. -/
private lemma card_above_eq {f : α → α} (h : IsMatching f) (hm : Monotone blk)
    (hblk : ∀ x, blk (f x) ≠ blk x) {i j : Fin 3} (hij : (j : ℕ) = i + 1) {x : α} (hx : blk x = i)
    (hfx : blk (f x) = j) :
    (univ.filter fun z => blk z = i ∧ x < z).card =
      (univ.filter fun z => blk z = j ∧ z < f x).card := by
  have hxf : x < f x := lt_of_not_ge fun e => by
    have := Fin.le_iff_val_le_val.1 (hm e)
    rw [hx, hfx] at this
    omega
  have hmid : ∀ z, x < z → z < f x → blk z = i ∨ blk z = j := fun z h₁ h₂ => by
    have e₁ := Fin.le_iff_val_le_val.1 (hm h₁.le)
    have e₂ := Fin.le_iff_val_le_val.1 (hm h₂.le)
    rw [hx] at e₁
    rw [hfx] at e₂
    simp only [Fin.ext_iff]
    omega
  have hlt : ∀ {a b : α}, blk a = i → blk b = j → a < b := fun ha hb => lt_of_not_ge fun e => by
    have := Fin.le_iff_val_le_val.1 (hm e)
    rw [ha, hb] at this
    omega
  refine card_bij' (fun z _ => f z) (fun z _ => f z) (fun z hz => ?_) (fun z hz => ?_)
    (fun z _ => h.involutive z) fun z _ => h.involutive z
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    have hin := h.mem_Ioo hz.2 (hlt hz.1 hfx)
    exact ⟨(hmid _ hin.1 hin.2).resolve_left fun e => hblk z (e.trans hz.1.symm), hin.2⟩
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    have hin := h.mem_Ioo (hlt hx hz.1) hz.2
    exact ⟨(hmid _ hin.1 hin.2).resolve_right fun e => hblk z (e.trans hz.1.symm), hin.1⟩

/-- The rank in a block determines the point. -/
private lemma eq_of_card_below {j : Fin 3} {a b : α} (ha : blk a = j) (hb : blk b = j)
    (h : (univ.filter fun z => blk z = j ∧ z < a).card =
      (univ.filter fun z => blk z = j ∧ z < b).card) : a = b := by
  have aux : ∀ {a b : α}, blk a = j → a < b →
      (univ.filter fun z => blk z = j ∧ z < a).card <
        (univ.filter fun z => blk z = j ∧ z < b).card :=
    fun {a b} ha hab => card_lt_card ⟨fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨hz.1, hz.2.trans hab⟩, fun hsub => by
        have := hsub (show a ∈ univ.filter fun z => blk z = j ∧ z < b by simp [ha, hab])
        simp at this⟩
  rcases lt_trichotomy a b with e | e | e
  · exact absurd h (aux ha e).ne
  · exact e
  · exact absurd h (aux hb e).ne'

/-- The rank from above in a block determines the point. -/
private lemma eq_of_card_above {j : Fin 3} {a b : α} (ha : blk a = j) (hb : blk b = j)
    (h : (univ.filter fun z => blk z = j ∧ a < z).card =
      (univ.filter fun z => blk z = j ∧ b < z).card) : a = b :=
  eq_of_card_below (α := αᵒᵈ) (blk := blk) ha hb h

/-- A pair between the outer blocks has as many points of the one before it as of the other after
it. -/
private lemma card_outside_eq {f : α → α} (h : IsMatching f) (hm : Monotone blk)
    (hblk : ∀ x, blk (f x) ≠ blk x) {x : α} (hx : blk x = 0) (hfx : blk (f x) = 2) :
    (univ.filter fun z => blk z = 0 ∧ z < x).card =
      (univ.filter fun z => blk z = 2 ∧ f x < z).card := by
  have hxf : x < f x := lt_of_not_ge fun e => by
    have := hm e
    rw [hx, hfx] at this
    exact absurd this (by decide)
  have hout : ∀ z, z < x ∨ f x < z → f z < x ∨ f x < f z := fun z hz => by
    by_contra hc
    push Not at hc
    rcases hc.1.lt_or_eq with e | e
    · rcases hc.2.lt_or_eq with e' | e'
      · have := h.mem_Ioo e e'
        rw [h.involutive z] at this
        rcases hz with hz | hz
        · exact lt_asymm hz this.1
        · exact lt_asymm hz this.2
      · rw [h.involutive.injective e'] at hz
        rcases hz with hz | hz
        · exact lt_irrefl _ hz
        · exact lt_asymm hz hxf
    · rcases hz with hz | hz
      · rw [e, h.involutive z] at hxf
        exact lt_asymm hz (e ▸ hxf)
      · rw [e, h.involutive z] at hz
        exact lt_irrefl _ hz
  have hfirst : ∀ z, z < x → blk z = 0 := fun z hz =>
    le_antisymm ((hm hz.le).trans hx.le) (Fin.zero_le _)
  have hlast : ∀ z, f x < z → blk z = 2 := fun z hz =>
    le_antisymm (Fin.le_last _) (hfx.ge.trans (hm hz.le))
  refine card_bij' (fun z _ => f z) (fun z _ => f z) (fun z hz => ?_) (fun z hz => ?_)
    (fun z _ => h.involutive z) fun z _ => h.involutive z
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    have := (hout z (Or.inl hz.2)).resolve_left fun e => hblk z ((hfirst _ e).trans hz.1.symm)
    exact ⟨hlast _ this, this⟩
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    have := (hout z (Or.inr hz.2)).resolve_right fun e => hblk z ((hlast _ e).trans hz.1.symm)
    exact ⟨hfirst _ this, this⟩

/-- In the first block the pairs to the middle lie above those to the last. -/
private lemma blk_ne_of_blk_eq {f g : α → α} (hf : IsMatching f) (hg : IsMatching g)
    (hm : Monotone blk) (hbf : ∀ x, blk (f x) ≠ blk x) (hbg : ∀ x, blk (g x) ≠ blk x) {x : α}
    (hx : blk x = 0) (hfx : blk (f x) = 1) : blk (g x) ≠ 2 := by
  intro hgx
  have hlt : ∀ {a b : α}, blk a < blk b → a < b := fun e =>
    lt_of_not_ge fun e' => (hm e').not_gt e
  have h₁ : (univ.filter fun z => blk z = 0 ∧ x ≤ z) ⊆ joined blk f 0 1 := fun z hz => by
    simp only [joined, mem_filter, mem_univ, true_and] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rcases hz.2.lt_or_eq with e | e
    · have hin := hf.mem_Ioo e (hlt (by rw [hz.1, hfx]; decide))
      have := hm hin.2.le
      rw [hfx] at this
      have := Fin.le_iff_val_le_val.1 this
      have := Fin.val_ne_iff.2 ((hbf z).trans_eq hz.1)
      apply Fin.ext
      simp only [Fin.val_zero, Fin.val_one] at *
      omega
    · rw [← e, hfx]
  have h₂ : (univ.filter fun z => blk z = 0 ∧ z ≤ x) ⊆ joined blk g 0 2 := fun z hz => by
    simp only [joined, mem_filter, mem_univ, true_and] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rcases hz.2.lt_or_eq with e | e
    · by_contra hne
      have h1 : blk (g z) = 1 := by
        have := (hbg z).trans_eq hz.1
        revert hne this
        generalize blk (g z) = v
        revert v
        decide
      exact hg.noncrossing z x e (hlt (by rw [hx, h1]; decide))
        (hlt (by rw [h1, hgx]; decide))
    · rw [e, hgx]
  have c₁ := card_le_card h₁
  have c₂ := card_le_card h₂
  have hu : (univ.filter fun z => blk z = 0 ∧ x ≤ z).card +
      (univ.filter fun z => blk z = 0 ∧ z ≤ x).card =
        (univ.filter fun z => blk z = 0).card + 1 := by
    rw [← card_union_add_card_inter]
    congr 1
    · congr 1
      ext z
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun e => e.elim And.left And.left,
        fun e => (le_total x z).imp (⟨e, ·⟩) (⟨e, ·⟩)⟩
    · rw [card_eq_one]
      refine ⟨x, ?_⟩
      ext z
      simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun e => le_antisymm e.2.2 e.1.2, fun e => by simp [e, hx]⟩
  have f0 := card_block blk hbf (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have f1 := card_block blk hbf (i := 1) (j := 0) (k := 2) (by decide) (by decide)
  have f2 := card_block blk hbf (i := 2) (j := 0) (k := 1) (by decide) (by decide)
  have g0 := card_block blk hbg (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have g1 := card_block blk hbg (i := 1) (j := 0) (k := 2) (by decide) (by decide)
  have g2 := card_block blk hbg (i := 2) (j := 0) (k := 1) (by decide) (by decide)
  rw [card_joined_comm blk hf 1 0] at f1
  rw [card_joined_comm blk hf 2 0, card_joined_comm blk hf 2 1] at f2
  rw [card_joined_comm blk hg 1 0] at g1
  rw [card_joined_comm blk hg 2 0, card_joined_comm blk hg 2 1] at g2
  omega

/-- **Three blocks.** There is at most one non-crossing matching without a pair inside a block. -/
theorem eq_of_noncrossing {f g : α → α} (hf : IsMatching f) (hg : IsMatching g)
    (hm : Monotone blk) (hbf : ∀ x, blk (f x) ≠ blk x) (hbg : ∀ x, blk (g x) ≠ blk x) :
    f = g := by
  have hback : ∀ {y}, g (f y) = y → g y = f y := fun {y} e => by
    conv_lhs => rw [← e]
    rw [hg.involutive]
  have h01 : ∀ {x}, blk x = 0 → blk (f x) = 1 → f x = g x := fun {x} hx hfx => by
    have hgx : blk (g x) = 1 := by
      have h2 := blk_ne_of_blk_eq hf hg hm hbf hbg hx hfx
      have h0 := (hbg x).trans_eq hx
      revert h2 h0
      generalize blk (g x) = v
      revert v
      decide
    exact eq_of_card_below hfx hgx ((card_above_eq hf hm hbf (i := 0)
      (j := 1) rfl hx hfx).symm.trans
      (card_above_eq hg hm hbg (i := 0) (j := 1) rfl hx hgx))
  have h02 : ∀ {x}, blk x = 0 → blk (f x) = 2 → f x = g x := fun {x} hx hfx => by
    have hgx : blk (g x) = 2 := by
      have h1 : blk (g x) ≠ 1 := fun e => blk_ne_of_blk_eq hg hf hm hbg hbf hx e hfx
      have h0 := (hbg x).trans_eq hx
      revert h1 h0
      generalize blk (g x) = v
      revert v
      decide
    exact eq_of_card_above hfx hgx ((card_outside_eq hf hm hbf hx hfx).symm.trans
      (card_outside_eq hg hm hbg hx hgx))
  have h0 : ∀ {x}, blk x = 0 → f x = g x := fun {x} hx => by
    have h := (hbf x).trans_eq hx
    rcases (show blk (f x) = 1 ∨ blk (f x) = 2 by
      revert h; generalize blk (f x) = v; revert v; decide) with e | e
    · exact h01 hx e
    · exact h02 hx e
  have hto0 : ∀ {x}, blk (f x) = 0 → f x = g x := fun {x} e => by
    refine (hback ?_).symm
    rw [← h0 e, hf.involutive]
  have h12 : ∀ {x}, blk x = 1 → blk (f x) = 2 → f x = g x := fun {x} hx hfx => by
    have hgx : blk (g x) = 2 := by
      have h1 : blk (g x) ≠ 0 := fun e => by
        have h := h0 e
        rw [hg.involutive] at h
        rw [← hf.involutive (g x), h, hfx] at e
        exact absurd e (by decide)
      have h0' := (hbg x).trans_eq hx
      revert h1 h0'
      generalize blk (g x) = v
      revert v
      decide
    exact eq_of_card_below hfx hgx ((card_above_eq hf hm hbf (i := 1)
      (j := 2) rfl hx hfx).symm.trans
      (card_above_eq hg hm hbg (i := 1) (j := 2) rfl hx hgx))
  funext x
  have h := hbf x
  rcases (show blk (f x) = 0 ∨ blk x = 0 ∨ (blk x = 1 ∧ blk (f x) = 2) ∨
      (blk x = 2 ∧ blk (f x) = 1) by
    revert h; generalize blk (f x) = v, blk x = u; revert u v; decide) with e | e | e | e
  · exact hto0 e
  · exact h0 e
  · exact h12 e.1 e.2
  · refine (hback ?_).symm
    rw [← h12 e.2 (by rw [hf.involutive]; exact e.1), hf.involutive]


/-- The points of an initial interval of `Fin n` with a lower bound. -/
private lemma card_filter_interval {n l u : ℕ} (hu : u ≤ n) :
    (univ.filter fun z : Fin n => l ≤ (z : ℕ) ∧ (z : ℕ) < u).card = u - l := by
  rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  exact ⟨fun ⟨z, hz, e⟩ => e ▸ hz, fun h => ⟨⟨m, h.2.trans_le hu⟩, h, rfl⟩⟩

section Sizes

variable {a b c : ℕ} {f : Fin (a + b + c) → Fin (a + b + c)} {blk : Fin (a + b + c) → Fin 3}
  (h : IsMatching f) (hblk : ∀ k, blk (f k) ≠ blk k)
  (h0 : ∀ k, blk k = 0 ↔ (k : ℕ) < a) (h2 : ∀ k, blk k = 2 ↔ a + b ≤ (k : ℕ))

include h0 h2

private lemma blk_eq_one_iff (k : Fin (a + b + c)) :
    blk k = 1 ↔ a ≤ (k : ℕ) ∧ (k : ℕ) < a + b := by
  have e0 := h0 k
  have e2 := h2 k
  revert e0 e2
  generalize blk k = u
  revert u
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
    and_true]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

private lemma monotone_blk : Monotone blk := fun k k' hk => by
  have hk' : (k : ℕ) ≤ k' := hk
  have e := And.intro (And.intro (h0 k) (h2 k)) (And.intro (h0 k') (h2 k'))
  revert e
  generalize blk k = u, blk k' = u'
  revert u u'
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
    and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp <;> omega

include h hblk

private lemma card_joined_sizes :
    (joined blk f 0 1).card + (joined blk f 0 2).card = a ∧
      (joined blk f 0 1).card + (joined blk f 1 2).card = b ∧
        (joined blk f 0 2).card + (joined blk f 1 2).card = c := by
  have e0 : (univ.filter fun k => blk k = 0).card = a := by
    simp only [h0]
    simpa using card_filter_interval (n := a + b + c) (l := 0) (u := a) (by omega)
  have e1 : (univ.filter fun k => blk k = 1).card = b := by
    simp only [blk_eq_one_iff h0 h2]
    simpa using card_filter_interval (n := a + b + c) (l := a) (u := a + b) (by omega)
  have e2 : (univ.filter fun k => blk k = 2).card = c := by
    simp only [h2]
    simpa using card_filter_interval (n := a + b + c) (l := a + b) (u := a + b + c) le_rfl
  have f0 := card_block blk hblk (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have f1 := card_block blk hblk (i := 1) (j := 0) (k := 2) (by decide) (by decide)
  have f2 := card_block blk hblk (i := 2) (j := 0) (k := 1) (by decide) (by decide)
  rw [card_joined_comm blk h 1 0] at f1
  rw [card_joined_comm blk h 2 0, card_joined_comm blk h 2 1] at f2
  exact ⟨f0.symm.trans e0, f1.symm.trans e1, f2.symm.trans e2⟩

/-- The excess of two blocks over the third is even and at most twice the smaller of them. -/
theorem exists_excess : ∃ i, c + 2 * i = a + b ∧ i ≤ a ∧ i ≤ b := by
  obtain ⟨hA, hB, hC⟩ := card_joined_sizes h hblk h0 h2
  exact ⟨(joined blk f 0 1).card, by omega, by omega, by omega⟩

private lemma first_joined_iff {i : ℕ} (hi : c + 2 * i = a + b) {k : Fin (a + b + c)}
    (hk : (k : ℕ) < a) : (blk (f k) = 1 ↔ a ≤ k + i) ∧
      (blk (f k) = 1 → (f k : ℕ) + k + 1 = 2 * a) := by
  obtain ⟨hA, hB, hC⟩ := card_joined_sizes h hblk h0 h2
  have hm := monotone_blk h0 h2
  have hab : (univ.filter fun z => blk z = 0 ∧ k < z).card = a - (k + 1) := by
    rw [← card_filter_interval (n := a + b + c) (l := k + 1) (u := a) (by omega)]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, h0, Fin.lt_def]
    omega
  have hup : ∀ {x z}, blk x = 0 → blk (f x) = 1 → blk z = 0 → x < z → blk (f z) = 1 :=
    fun {x z} hx hfx hz hxz => by
      have hzf : z < f x := Fin.lt_def.2 (by
        have := (blk_eq_one_iff h0 h2 _).1 hfx
        have := (h0 z).1 hz
        omega)
      have hin := (h.mem_Ioo hxz hzf).2
      have hne : ¬(f z : ℕ) < a := fun e => hblk z (((h0 _).2 e).trans hz.symm)
      have := (blk_eq_one_iff h0 h2 _).1 hfx
      have := Fin.lt_def.1 hin
      exact (blk_eq_one_iff h0 h2 _).2 ⟨by omega, by omega⟩
  have hk0 := (h0 k).2 hk
  refine ⟨⟨fun hfk => ?_, fun hki => ?_⟩, fun hfk => ?_⟩
  · have hs : (univ.filter fun z : Fin (a + b + c) => (k : ℕ) ≤ z ∧ (z : ℕ) < a) ⊆
        joined blk f 0 1 := fun z hz => by
      simp only [joined, mem_filter, mem_univ, true_and] at hz ⊢
      refine ⟨(h0 z).2 hz.2, ?_⟩
      rcases hz.1.lt_or_eq with e | e
      · exact hup hk0 hfk ((h0 z).2 hz.2) (Fin.lt_def.2 e)
      · exact (Fin.ext e : k = z) ▸ hfk
    have := card_le_card hs
    rw [card_filter_interval (by omega)] at this
    omega
  · by_contra hfk
    have hs : joined blk f 0 1 ⊆ univ.filter fun z => blk z = 0 ∧ k < z := fun z hz => by
      simp only [joined, mem_filter, mem_univ, true_and] at hz ⊢
      refine ⟨hz.1, lt_of_not_ge fun e => hfk ?_⟩
      rcases e.lt_or_eq with e | e
      · exact hup hz.1 hz.2 hk0 e
      · exact e ▸ hz.2
    have := card_le_card hs
    omega
  · have e := card_above_eq h hm hblk (i := 0) (j := 1) rfl hk0 hfk
    have hfk' := (blk_eq_one_iff h0 h2 _).1 hfk
    have hbel : (univ.filter fun z => blk z = 1 ∧ z < f k).card = (f k : ℕ) - a := by
      rw [← card_filter_interval (n := a + b + c) (l := a) (u := f k) (by omega)]
      congr 1
      ext z
      simp only [mem_filter, mem_univ, true_and, blk_eq_one_iff h0 h2, Fin.lt_def]
      omega
    omega

/-- **The middle.** The pairs between the first two blocks join the last points of the first to
the first points of the second, nested; the number of them is half the excess of these blocks
over the third. -/
theorem apply_of_middle {i : ℕ} (hi : c + 2 * i = a + b) (k : Fin (a + b + c)) :
    ((k : ℕ) < a + b ∧ (f k : ℕ) < a + b ↔ a ≤ k + i ∧ (k : ℕ) < a + i) ∧
      (a ≤ k + i → (k : ℕ) < a + i → (f k : ℕ) + k + 1 = 2 * a) := by
  obtain ⟨hA, hB, hC⟩ := card_joined_sizes h hblk h0 h2
  have h01 := fun z => blk_eq_one_iff h0 h2 z
  rcases lt_or_ge (k : ℕ) a with hk | hk
  · obtain ⟨hiff, heq⟩ := first_joined_iff h hblk h0 h2 hi hk
    have hne : ¬(f k : ℕ) < a := fun e => hblk k (((h0 _).2 e).trans ((h0 k).2 hk).symm)
    rw [h01] at hiff
    refine ⟨⟨fun e => ⟨hiff.1 ⟨by omega, e.2⟩, by omega⟩, fun e => ⟨by omega, (hiff.2 e.1).2⟩⟩,
      fun e _ => heq ((h01 _).2 (hiff.2 e))⟩
  have hback : (f k : ℕ) < a → (k : ℕ) < a + b → a ≤ k + i ∧ (k : ℕ) < a + i ∧
      (f k : ℕ) + k + 1 = 2 * a := fun e e' => by
    obtain ⟨hiff, heq⟩ := first_joined_iff h hblk h0 h2 hi e
    rw [h.involutive k] at hiff heq
    have := hiff.1 ((h01 k).2 ⟨hk, e'⟩)
    have := heq ((h01 k).2 ⟨hk, e'⟩)
    omega
  have hfwd : a ≤ k + i → (k : ℕ) < a + i → (f k : ℕ) + k + 1 = 2 * a := fun _ e => by
    let j : Fin (a + b + c) := ⟨2 * a - 1 - k, by omega⟩
    have hj : (j : ℕ) < a := by show 2 * a - 1 - (k : ℕ) < a; omega
    have hjv : (j : ℕ) = 2 * a - 1 - k := rfl
    obtain ⟨hiff, heq⟩ := first_joined_iff h hblk h0 h2 hi hj
    have := heq (hiff.2 (by omega))
    have hfj : f j = k := Fin.ext (by omega)
    rw [← hfj, h.involutive j]
    omega
  refine ⟨⟨fun e => ?_, fun e => ⟨by omega, by have := hfwd e.1 e.2; omega⟩⟩, hfwd⟩
  have hne : blk (f k) ≠ 1 := fun e' => hblk k (e'.trans ((h01 k).2 ⟨hk, e.1⟩).symm)
  rw [Ne, h01] at hne
  obtain ⟨h1, h2', -⟩ := hback (by omega) e.1
  exact ⟨h1, h2'⟩

end Sizes

end Canon.ThreeBlocks
