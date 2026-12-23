/-
Noncrossing matchings of finitely many labelled points of a line.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Noncrossing matchings between different groups

Finitely many points of a line carry labels, the groups.  A matching pairs them without fixed
points so that no pair has both ends in one group; it is noncrossing when no two of its pairs
interlace, that is, when the product `(c - a) (c - b) ((d - a) (d - b))` is positive for two
pairs `{a, b}`, `{c, d}` of it.  In a disc around which the cables of at most three half-edges
arrive, this is the combinatorics of joining the strands without crossings and turnbacks.

## Main results

* `Skein.exists_noncrossing_matching`: a matching exists when every group has at most half of
  the points and their number is even.
* `Skein.noncrossing_matching_unique`: it is unique when there are at most three groups, each
  consecutive.
-/

open Finset

namespace Skein

variable {ι H : Type*} {key : ι → ℝ} {grp : ι → H}

/-- Among finitely many points with an even number of elements, each group having at most half
of them, there are two neighbours of different groups whose removal keeps this condition. -/
theorem exists_adjacent_pair [DecidableEq ι] [DecidableEq H] (hkey : Function.Injective key)
    {s : Finset ι} (hs : s.Nonempty) (hev : Even s.card)
    (hbal : ∀ h, 2 * (s.filter fun x => grp x = h).card ≤ s.card) :
    ∃ p ∈ s, ∃ q ∈ s, key p < key q ∧ grp p ≠ grp q ∧
      (∀ x ∈ s, ¬ (key p < key x ∧ key x < key q)) ∧
      ∀ h, 2 * ((s \ {p, q}).filter fun x => grp x = h).card ≤ (s \ {p, q}).card := by
  obtain ⟨x₀, hx₀⟩ := hs
  -- a group which is as large as possible
  obtain ⟨x₁, hx₁, hmax⟩ := s.exists_max_image
    (fun x => (s.filter fun y => grp y = grp x).card) ⟨x₀, hx₀⟩
  obtain ⟨y, hy, hyne⟩ : ∃ y ∈ s, grp y ≠ grp x₁ := by
    by_contra hne
    push Not at hne
    have h1 := hbal (grp x₁)
    rw [filter_true_of_mem hne] at h1
    have := card_pos.2 ⟨x₁, hx₁⟩
    omega
  -- two neighbours, exactly one of which is in this group
  obtain ⟨p, hp, q, hq, hpq, hadj, hgr⟩ : ∃ p ∈ s, ∃ q ∈ s, key p < key q ∧
      (∀ x ∈ s, ¬ (key p < key x ∧ key x < key q)) ∧ ¬ (grp p = grp x₁ ↔ grp q = grp x₁) := by
    by_contra hne
    push Not at hne
    obtain ⟨m, hm, hmin⟩ := s.exists_min_image key ⟨x₀, hx₀⟩
    have hall : ∀ x ∈ s, (grp x = grp x₁ ↔ grp m = grp x₁) := by
      intro x hx
      induction h : (s.filter fun z => key z < key x).card using Nat.strong_induction_on
        generalizing x with
      | _ k ih =>
        rcases (s.filter fun z => key z < key x).eq_empty_or_nonempty with h0 | h0
        · have : key x ≤ key m := not_lt.1 fun hlt =>
            (filter_eq_empty_iff.1 h0) hm hlt
          rw [hkey (le_antisymm this (hmin x hx))]
        · obtain ⟨z, hz, hzmax⟩ := (s.filter fun z => key z < key x).exists_max_image key h0
          rw [mem_filter] at hz
          have hlt : (s.filter fun w => key w < key z).card < k := by
            rw [← h]
            refine card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
            · rw [mem_filter] at hw ⊢
              exact ⟨hw.1, hw.2.trans hz.2⟩
            · exact lt_irrefl _ (mem_filter.1 (hsub (mem_filter.2 hz))).2
          have h2 := hne z hz.1 x hx hz.2 fun w hw hzw => not_lt.1 fun hwx =>
            not_lt.2 (hzmax w (mem_filter.2 ⟨hw, hwx⟩)) hzw
          exact (Iff.trans h2.symm (ih _ hlt z hz.1 rfl))
    exact hyne ((hall y hy).2 ((hall x₁ hx₁).1 rfl))
  have hgne : grp p ≠ grp q := fun he => hgr (by rw [he])
  refine ⟨p, hp, q, hq, hpq, hgne, hadj, fun h => ?_⟩
  have hne : p ≠ q := fun he => hgne (congrArg grp he)
  have hsub : ({p, q} : Finset ι) ⊆ s := by
    simp [insert_subset_iff, hp, hq]
  have hcard : (s \ {p, q}).card = s.card - 2 := by
    rw [card_sdiff_of_subset hsub, card_pair hne]
  have hfil : ((s \ {p, q}).filter fun x => grp x = h).card +
      (if grp p = h then 1 else 0) + (if grp q = h then 1 else 0) =
      (s.filter fun x => grp x = h).card := by
    rw [← card_filter_add_card_filter_not (p := fun x => x ∈ ({p, q} : Finset ι))
      (s := s.filter fun x => grp x = h), filter_filter, filter_filter]
    have e1 : s.filter (fun x => grp x = h ∧ x ∈ ({p, q} : Finset ι)) =
        ({p, q} : Finset ι).filter fun x => grp x = h := by
      ext x
      simp only [mem_filter]
      exact ⟨fun hx => ⟨hx.2.2, hx.2.1⟩, fun hx => ⟨hsub hx.1, hx.2, hx.1⟩⟩
    have e2 : s.filter (fun x => grp x = h ∧ x ∉ ({p, q} : Finset ι)) =
        (s \ {p, q}).filter fun x => grp x = h := by
      ext x
      simp only [mem_filter, mem_sdiff]
      tauto
    rw [e1, e2, filter_insert, filter_singleton]
    split_ifs <;> simp [hne] <;> omega
  have h1 := hbal h
  have h2 : (s.filter fun x => grp x = h).card + (s.filter fun x => grp x = grp x₁).card ≤ s.card ∨
      h = grp x₁ := by
    rcases eq_or_ne h (grp x₁) with rfl | hh
    · exact Or.inr rfl
    · refine Or.inl ?_
      rw [← card_union_of_disjoint (disjoint_filter.2 fun x _ hx hx' => hh (hx.symm.trans hx'))]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  obtain ⟨m, hm⟩ := hev
  have h3 : (s.filter fun x => grp x = h).card ≤ (s.filter fun x => grp x = grp x₁).card := by
    rcases (s.filter fun x => grp x = h).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · simp [h0]
    · rw [mem_filter] at hx
      exact hx.2 ▸ hmax x hx.1
  have h4 : (s.filter fun x => grp x = h).card = m →
      (s.filter fun x => grp x = grp x₁).card = m ∧ (grp p = h ∨ grp q = h) := by
    intro h4
    have := hbal (grp x₁)
    refine ⟨by omega, ?_⟩
    by_contra hnot
    push Not at hnot
    rcases h2 with h2 | rfl
    · have h5 : insert p (insert q (s.filter fun x => grp x = h)) ⊆ s :=
        insert_subset hp (insert_subset hq (filter_subset _ _))
      have h6 := card_le_card h5
      rw [card_insert_of_notMem (by simp [hne, hnot.1]),
        card_insert_of_notMem (by simp [hnot.2])] at h6
      -- the two largest groups fill the set
      have h7 : (s.filter fun x => grp x = h) ∪ (s.filter fun x => grp x = grp x₁) = s := by
        refine eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
        rw [card_union_of_disjoint (disjoint_filter.2 fun x _ hx hx' => ?_)]
        · omega
        · exact (show h ≠ grp x₁ from fun he => by
            subst he
            exact hgr ⟨fun h' => absurd h' hnot.1, fun h' => absurd h' hnot.2⟩)
            (hx.symm.trans hx')
      have hp' : grp p = grp x₁ := by
        have := h7.symm ▸ hp
        simpa [hp, hnot.1] using this
      have hq' : grp q = grp x₁ := by
        have := h7.symm ▸ hq
        simpa [hq, hnot.2] using this
      exact hgne (hp'.trans hq'.symm)
    · exact hgr ⟨fun h' => absurd h' hnot.1, fun h' => absurd h' hnot.2⟩
  rw [hcard]
  by_cases hc : (s.filter fun x => grp x = h).card = m
  · rcases (h4 hc).2 with hh | hh <;> simp only [hh, if_true] at hfil <;>
      split_ifs at hfil <;> omega
  · split_ifs at hfil <;> omega

/-- A noncrossing matching between different groups exists when the number of points is even
and every group has at most half of them. -/
theorem exists_noncrossing_matching [DecidableEq ι] [DecidableEq H]
    (hkey : Function.Injective key) (s : Finset ι) (hev : Even s.card)
    (hbal : ∀ h, 2 * (s.filter fun x => grp x = h).card ≤ s.card) :
    ∃ f : ι → ι, (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ grp (f x) ≠ grp x) ∧
      ∀ a ∈ s, ∀ c ∈ s, c ≠ a → c ≠ f a →
        0 < (key c - key a) * (key c - key (f a)) *
          ((key (f c) - key a) * (key (f c) - key (f a))) := by
  induction h : s.card using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp⟩
    obtain ⟨p, hp, q, hq, hpq, hg, hadj, hbal'⟩ := exists_adjacent_pair hkey hne hev hbal
    have hne' : p ≠ q := fun he => hg (congrArg grp he)
    have hsub : ({p, q} : Finset ι) ⊆ s := by
      simp [insert_subset_iff, hp, hq]
    have hcard : (s \ {p, q}).card + 2 = s.card := by
      rw [← card_pair hne', card_sdiff_add_card_eq_card hsub]
    obtain ⟨m, hm⟩ := hev
    obtain ⟨f, hf, hfc⟩ := ih _ (by omega) (s \ {p, q}) ⟨m - 1, by omega⟩ hbal' rfl
    refine ⟨fun x => if x = p then q else if x = q then p else f x, fun x hx => ?_,
      fun a ha c hc hca hcfa => ?_⟩
    · rcases eq_or_ne x p with rfl | hxp
      · simp [hq, hne'.symm, hg.symm]
      rcases eq_or_ne x q with rfl | hxq
      · simp [hp, hne'.symm, hg]
      have hx' : x ∈ s \ {p, q} := by simp [hx, hxp, hxq]
      obtain ⟨h1, h2, h3⟩ := hf x hx'
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at h1
      simp [hxp, hxq, h1.1, h1.2.1, h1.2.2, h2, h3]
    · -- a new point is on the same side of both ends of every old pair
      have hside : ∀ x ∈ s, x ≠ p → x ≠ q → 0 < (key x - key p) * (key x - key q) := by
        intro x hx hxp hxq
        rcases lt_or_gt_of_ne (hkey.ne hxp) with h1 | h1
        · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · rcases lt_or_gt_of_ne (hkey.ne hxq) with h2 | h2
          · exact absurd ⟨h1, h2⟩ (hadj x hx)
          · exact mul_pos (by linarith) (by linarith)
      have hold : ∀ x ∈ s, x ≠ p → x ≠ q → f x ∈ s ∧ f x ≠ p ∧ f x ≠ q ∧
          0 < (key x - key p) * (key x - key q) *
            ((key (f x) - key p) * (key (f x) - key q)) := by
        intro x hx hxp hxq
        have h1 := (hf x (by simp [hx, hxp, hxq])).1
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at h1
        exact ⟨h1.1, h1.2.1, h1.2.2,
          mul_pos (hside x hx hxp hxq) (hside _ h1.1 h1.2.1 h1.2.2)⟩
      by_cases hap : a = p ∨ a = q
      · have hcp : c ≠ p ∧ c ≠ q := by
          rcases hap with rfl | rfl <;> simp_all
        have h1 := (hold c hc hcp.1 hcp.2).2.2.2
        rcases hap with rfl | rfl
        · simpa [hcp.1, hcp.2] using h1
        · simp only [hne'.symm, if_false, if_true, hcp.1, hcp.2]
          linarith
      push Not at hap
      simp only [hap.1, hap.2, if_false] at hcfa ⊢
      by_cases hcp : c = p ∨ c = q
      · have h1 := (hold a ha hap.1 hap.2).2.2.2
        rcases hcp with rfl | rfl
        · simp only [if_true]
          nlinarith [h1]
        · simp only [hne'.symm, if_false, if_true]
          nlinarith [h1]
      push Not at hcp
      simp only [hcp.1, hcp.2, if_false]
      exact hfc a (by simp [ha, hap.1, hap.2]) c (by simp [hc, hcp.1, hcp.2]) hca hcfa

/-- In a noncrossing matching between consecutive groups a group has its closing points before
its opening ones. -/
theorem lt_partner_of_lt (hcon : ∀ a b c, key a < key b → key b < key c → grp a = grp c →
      grp b = grp a) {f : ι → ι} (hf : ∀ x, f (f x) = x) (hg : ∀ x, grp (f x) ≠ grp x)
    (hnc : ∀ a c, c ≠ a → c ≠ f a →
      0 < (key c - key a) * (key c - key (f a)) * ((key (f c) - key a) * (key (f c) - key (f a))))
    (hkey : Function.Injective key) {x y : ι} (hx : key x < key (f x)) (hxy : key x < key y)
    (hgxy : grp x = grp y) : key y < key (f y) := by
  by_contra hy
  have hyne : f y ≠ y := fun he => hg y (congrArg grp he)
  have hy' : key (f y) < key y := lt_of_le_of_ne (not_lt.1 hy) (hkey.ne hyne)
  have hxne : y ≠ f x := fun he => hg x (by rw [← he, hgxy])
  -- neither partner lies between the two points
  have h1 : key y < key (f x) := by
    rcases lt_trichotomy (key (f x)) (key y) with h | h | h
    · exact absurd (hcon x (f x) y hx h hgxy) (hg x)
    · exact absurd (hkey h).symm hxne
    · exact h
  have h2 : key (f y) < key x := by
    rcases lt_trichotomy (key x) (key (f y)) with h | h | h
    · exact absurd ((hcon x (f y) y h hy' hgxy).trans hgxy) (hg y)
    · exact absurd (by rw [hkey h, hf]) hxne
    · exact h
  have h3 := hnc x y (fun he => by rw [he] at hxy; exact lt_irrefl _ hxy) hxne
  have h4 : (key y - key x) * (key y - key (f x)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have h5 : 0 < (key (f y) - key x) * (key (f y) - key (f x)) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  nlinarith

variable [Fintype ι]

/-- **Uniqueness.**  At most three groups of consecutive points have at most one noncrossing
matching between different groups. -/
theorem noncrossing_matching_unique [DecidableEq ι] (hkey : Function.Injective key)
    (hcon : ∀ a b c, key a < key b → key b < key c → grp a = grp c → grp b = grp a)
    (hthree : ∀ a b c d : ι, grp a = grp b ∨ grp a = grp c ∨ grp a = grp d ∨ grp b = grp c ∨
      grp b = grp d ∨ grp c = grp d)
    {f f' : ι → ι} (hf : ∀ x, f (f x) = x) (hg : ∀ x, grp (f x) ≠ grp x)
    (hnc : ∀ a c, c ≠ a → c ≠ f a →
      0 < (key c - key a) * (key c - key (f a)) * ((key (f c) - key a) * (key (f c) - key (f a))))
    (hf' : ∀ x, f' (f' x) = x) (hg' : ∀ x, grp (f' x) ≠ grp x)
    (hnc' : ∀ a c, c ≠ a → c ≠ f' a →
      0 < (key c - key a) * (key c - key (f' a)) *
        ((key (f' c) - key a) * (key (f' c) - key (f' a)))) : f = f' := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact funext fun x => (hι.false x).elim
  obtain ⟨a₀, -, ha₀⟩ := (univ : Finset ι).exists_min_image key univ_nonempty
  obtain ⟨a₁, -, ha₁⟩ := (univ : Finset ι).exists_max_image key univ_nonempty
  have hne01 : grp a₀ ≠ grp a₁ := by
    intro h01
    refine hg a₀ ?_
    rcases eq_or_ne (f a₀) a₁ with h | h
    · rw [h, h01]
    · exact hcon a₀ (f a₀) a₁
        (lt_of_le_of_ne (ha₀ _ (mem_univ _))
          (hkey.ne fun he => hg a₀ (congrArg grp he.symm)))
        (lt_of_le_of_ne (ha₁ _ (mem_univ _)) (hkey.ne h)) h01
  -- the first group opens and the last one closes
  have hfirst : ∀ {g : ι → ι}, (∀ x, grp (g x) ≠ grp x) → ∀ x, grp x = grp a₀ →
      key x < key (g x) := by
    intro g hgg x hx
    by_contra hlt
    have h1 : key (g x) < key x :=
      lt_of_le_of_ne (not_lt.1 hlt) (hkey.ne fun he => hgg x (congrArg grp he))
    refine hgg x ?_
    rcases eq_or_ne (g x) a₀ with h | h
    · rw [h, hx]
    · rw [hcon a₀ (g x) x (lt_of_le_of_ne (ha₀ _ (mem_univ _)) (hkey.ne h.symm)) h1 hx.symm, hx]
  have hlast : ∀ {g : ι → ι}, (∀ x, grp (g x) ≠ grp x) → ∀ x, grp x = grp a₁ →
      ¬ key x < key (g x) := by
    intro g hgg x hx hlt
    refine hgg x ?_
    rcases eq_or_ne (g x) a₁ with h | h
    · rw [h, hx]
    · exact hcon x (g x) a₁ hlt (lt_of_le_of_ne (ha₁ _ (mem_univ _)) (hkey.ne h)) hx
  let op : (ι → ι) → Finset ι := fun g => univ.filter fun x => key x < key (g x)
  have hmem : ∀ g x, x ∈ op g ↔ key x < key (g x) := fun g x => by simp [op]
  have hhalf : ∀ {g : ι → ι}, (∀ x, g (g x) = x) → (∀ x, grp (g x) ≠ grp x) →
      2 * (op g).card = Fintype.card ι := by
    intro g hgi hgg
    have h1 : ((op g)ᶜ).card = (op g).card := by
      refine card_nbij' g g (fun x hx => ?_) (fun x hx => ?_) (fun x _ => hgi x) fun x _ => hgi x
      · simp only [coe_compl, Set.mem_compl_iff, mem_coe, hmem, not_lt] at hx
        simp only [mem_coe, hmem, hgi]
        exact lt_of_le_of_ne hx (hkey.ne fun he => hgg x (congrArg grp he))
      · simp only [mem_coe, hmem] at hx
        simp only [coe_compl, Set.mem_compl_iff, mem_coe, hmem, hgi, not_lt]
        exact hx.le
    have h2 := card_compl (op g)
    have h3 := card_le_univ (op g)
    omega
  -- the opening points agree
  have hop : op f = op f' := by
    have hsame : ∀ x y, grp x ≠ grp a₀ → grp x ≠ grp a₁ → grp y ≠ grp a₀ → grp y ≠ grp a₁ →
        grp x = grp y := fun x y h1 h2 h3 h4 => by
      rcases hthree a₀ a₁ x y with h | h | h | h | h | h
      · exact absurd h hne01
      · exact absurd h.symm h1
      · exact absurd h.symm h3
      · exact absurd h.symm h2
      · exact absurd h.symm h4
      · exact h
    have hnest : op f ⊆ op f' ∨ op f' ⊆ op f := by
      by_contra hno
      push Not at hno
      obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 hno.1
      obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 hno.2
      rw [hmem] at hx hx' hy hy'
      have hgxy : grp x = grp y := hsame x y (fun h => hx' (hfirst hg' x h))
        (fun h => hlast hg x h hx) (fun h => hy' (hfirst hg y h)) fun h => hlast hg' y h hy
      rcases lt_trichotomy (key x) (key y) with h | h | h
      · exact hy' (lt_partner_of_lt hcon hf hg hnc hkey hx h hgxy)
      · exact hy' (hkey h ▸ hx)
      · exact hx' (lt_partner_of_lt hcon hf' hg' hnc' hkey hy h hgxy.symm)
    have hc1 := hhalf hf hg
    have hc2 := hhalf hf' hg'
    rcases hnest with h | h
    · exact eq_of_subset_of_card_le h (by omega)
    · exact (eq_of_subset_of_card_le h (by omega)).symm
  -- the pairs agree, from the first closing point onwards
  have hiff : ∀ x, key x < key (f x) ↔ key x < key (f' x) := fun x => by
    rw [← hmem, ← hmem, hop]
  have key_step : ∀ g g' : ι → ι, (∀ x, g (g x) = x) → (∀ x, g' (g' x) = x) →
      (∀ x, grp (g x) ≠ grp x) → (∀ x, grp (g' x) ≠ grp x) →
      (∀ a c, c ≠ a → c ≠ g a → 0 < (key c - key a) * (key c - key (g a)) *
        ((key (g c) - key a) * (key (g c) - key (g a)))) →
      (∀ x, key x < key (g x) ↔ key x < key (g' x)) → ∀ c, key (g c) < key c →
      (∀ z, key z < key c → key (g z) < key z → g z = g' z) → ¬ key (g c) < key (g' c) := by
    intro g g' hgi hgi' hgg hgg' hncg hiffg c hc hih hlt
    set o := g' c with ho
    have hoc : key o < key c := by
      have h1 : ¬ key c < key (g' c) := fun h => absurd ((hiffg c).2 h) (not_lt.2 hc.le)
      exact lt_of_le_of_ne (not_lt.1 h1) (hkey.ne fun he => hgg' c (congrArg grp he))
    have hgo : key o < key (g o) := (hiffg o).2 (by rw [ho, hgi']; exact hoc)
    have hone : o ≠ c := fun he => hoc.ne (congrArg key he)
    have h1 := hncg c o hone fun he => hlt.ne (congrArg key he).symm
    have h2 : (key o - key c) * (key o - key (g c)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have h3 : key (g o) < key c := by
      rcases lt_trichotomy (key (g o)) (key c) with h | h | h
      · exact h
      · have h4 : g c = o := by rw [← hkey h, hgi]
        exact absurd (congrArg key h4) hlt.ne
      · have h4 : 0 < (key (g o) - key c) * (key (g o) - key (g c)) :=
          mul_pos (by linarith) (by linarith)
        nlinarith
    have h4 := hih (g o) h3 (by rw [hgi]; exact hgo)
    rw [hgi] at h4
    have h5 : g' o = g o := by
      conv_lhs => rw [h4, hgi']
    have h6 : g' o = c := by rw [ho, hgi']
    rw [← h5, h6] at h3
    exact lt_irrefl _ h3
  have hcl : ∀ c, key (f c) < key c → f c = f' c := by
    intro c hc
    induction h : (univ.filter fun z => key z < key c).card using Nat.strong_induction_on
      generalizing c with
    | _ k ih =>
      have hih : ∀ z, key z < key c → key (f z) < key z → f z = f' z := fun z hz hz' =>
        ih _ (h ▸ card_lt_card ⟨fun w hw => by
            simp only [mem_filter, mem_univ, true_and] at hw ⊢
            exact hw.trans hz, fun hsub => by
            simpa using (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ z, hz⟩))).2⟩) z hz' rfl
      have hc' : key (f' c) < key c := lt_of_le_of_ne
        (not_lt.1 fun h => absurd ((hiff c).2 h) (not_lt.2 hc.le))
        (hkey.ne fun he => hg' c (congrArg grp he))
      have hih' : ∀ z, key z < key c → key (f' z) < key z → f' z = f z := fun z hz hz' =>
        (hih z hz (lt_of_le_of_ne (not_lt.1 fun h => absurd ((hiff z).1 h) (not_lt.2 hz'.le))
          (hkey.ne fun he => hg z (congrArg grp he)))).symm
      exact hkey (le_antisymm
        (not_lt.1 (key_step f' f hf' hf hg' hg hnc' (fun x => (hiff x).symm) c hc' hih'))
        (not_lt.1 (key_step f f' hf hf' hg hg' hnc hiff c hc hih)))
  funext x
  rcases lt_or_gt_of_ne (hkey.ne fun he => hg x (congrArg grp he) : key (f x) ≠ key x) with h | h
  · exact hcl x h
  · have h' := hcl (f x) (by rwa [hf])
    rw [hf] at h'
    conv_rhs => rw [h', hf']

end Skein
