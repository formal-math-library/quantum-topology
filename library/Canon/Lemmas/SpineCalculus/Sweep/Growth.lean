/-
Growing a connected set one point at a time with a connected complement.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto

/-!
# Growing connected sets with connected complements

In a finite graph that stays connected when any one point is deleted, a connected set with
connected complement that misses the point `t` gains a neighbour other than `t` without losing
either property. So from any point `s` one reaches everything but `t`, one point at a time.

## Main results

* `SpineCalculus.exists_growth_step`: the next point.
* `SpineCalculus.growth_induction`: induction along such a growth.
-/

open Finset

namespace SpineCalculus

variable {α : Type*} [DecidableEq α] {r : α → α → Prop}

/-- The finite set `S` is connected for the relation `r`: each proper non-empty part of it is
related to the rest. -/
def IsLinkedSet (r : α → α → Prop) (S : Finset α) : Prop :=
  ∀ C ⊆ S, C.Nonempty → (S \ C).Nonempty → ∃ a ∈ C, ∃ b ∈ S \ C, r a b

/-- A single point is connected. -/
theorem isLinkedSet_singleton (a : α) : IsLinkedSet r {a} := fun C hC ⟨x, hx⟩ ⟨y, hy⟩ => by
  rw [mem_sdiff, mem_singleton] at hy
  exact absurd hx fun hx => hy.2 (by rw [hy.1, ← mem_singleton.1 (hC hx)]; exact hx)

/-- A connected set with a point related to it is connected. -/
theorem IsLinkedSet.insert [Std.Symm r] {S : Finset α} (hS : IsLinkedSet r S) {x a : α}
    (ha : a ∈ S) (hax : r a x) : IsLinkedSet r (insert x S) := by
  intro C hC hne hne'
  by_cases hx : x ∈ C
  · by_cases hC' : (S ∩ C).Nonempty
    · by_cases hS' : (S \ (S ∩ C)).Nonempty
      · obtain ⟨u, hu, w, hw, huw⟩ := hS _ inter_subset_left hC' hS'
        simp only [mem_inter, mem_sdiff, mem_insert] at *
        exact ⟨u, hu.2, w, ⟨.inr hw.1, fun h => hw.2 ⟨hw.1, h⟩⟩, huw⟩
      · obtain ⟨w, hw⟩ := hne'
        simp only [mem_sdiff, mem_insert] at hw
        rcases hw with ⟨rfl | hwS, hwC⟩
        · exact absurd hx hwC
        · exact absurd ⟨w, mem_sdiff.2 ⟨hwS, fun h => hwC (mem_inter.1 h).2⟩⟩ hS'
    · refine ⟨x, hx, a, mem_sdiff.2 ⟨mem_insert_of_mem ha, fun h => hC' ⟨a, mem_inter.2 ⟨ha, h⟩⟩⟩,
        Std.Symm.symm _ _ hax⟩
  · have hCS : C ⊆ S := fun c hc => (mem_insert.1 (hC hc)).resolve_left fun h => hx (h ▸ hc)
    by_cases hS' : (S \ C).Nonempty
    · obtain ⟨u, hu, w, hw, huw⟩ := hS C hCS hne hS'
      exact ⟨u, hu, w, mem_sdiff.2 ⟨mem_insert_of_mem (mem_sdiff.1 hw).1, (mem_sdiff.1 hw).2⟩, huw⟩
    · have haC : a ∈ C := by_contra fun h => hS' ⟨a, mem_sdiff.2 ⟨ha, h⟩⟩
      exact ⟨a, haC, x, mem_sdiff.2 ⟨mem_insert_self _ _, hx⟩, hax⟩

variable [Fintype α]

open Classical in
/-- If every set `univ.erase x` is connected, a non-empty set with connected complement that
contains `t` and more has a neighbour, other than `t`, whose removal keeps the complement
connected. -/
theorem exists_growth_step [Std.Symm r] (h2 : ∀ x : α, IsLinkedSet r (univ.erase x))
    {X : Finset α} {t : α} (hX : X.Nonempty) (ht : t ∉ X) (hne : (Xᶜ.erase t).Nonempty)
    (hY : IsLinkedSet r Xᶜ) :
    ∃ x, x ∉ X ∧ x ≠ t ∧ (∃ p ∈ X, r p x) ∧ IsLinkedSet r (Xᶜ.erase x) := by
  set N := (Xᶜ.erase t).filter fun x => ∃ p ∈ X, r p x with hN
  have hNne : N.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := h2 t X
      (fun p hp => mem_erase.2 ⟨fun h => ht (h ▸ hp), mem_univ p⟩) hX
      (hne.mono fun y hy => by
        simp only [mem_erase, mem_compl, mem_sdiff, mem_univ, and_true] at *
        exact hy)
    simp only [mem_sdiff, mem_erase, mem_univ, and_true] at hb
    exact ⟨b, mem_filter.2 ⟨mem_erase.2 ⟨hb.1, mem_compl.2 hb.2⟩, a, ha, hab⟩⟩
  set fam := (N ×ˢ (Xᶜ).powerset).filter fun q =>
    q.2 ⊆ Xᶜ.erase q.1 ∧ t ∈ q.2 ∧ IsLinkedSet r q.2 with hfam
  have hfne : fam.Nonempty := by
    obtain ⟨x, hx⟩ := hNne
    have hxt := (mem_erase.1 (mem_filter.1 hx).1).1
    refine ⟨(x, {t}), ?_⟩
    simp [hfam, hx, ht, hxt.symm, isLinkedSet_singleton]
  obtain ⟨⟨x, K⟩, hq, hmax⟩ := fam.exists_max_image (fun q => q.2.card) hfne
  simp only [hfam, mem_filter, mem_product, mem_powerset] at hq
  obtain ⟨⟨hxN, hKY⟩, hKx, htK, hKlink⟩ := hq
  obtain ⟨hxY, p, hp, hpx⟩ := mem_filter.1 hxN
  rw [mem_erase, mem_compl] at hxY
  refine ⟨x, hxY.2, hxY.1, ⟨p, hp, hpx⟩, ?_⟩
  suffices hK : K = Xᶜ.erase x from hK ▸ hKlink
  by_contra hK
  -- A point outside `K` related to `K` would enlarge it.
  have hout : ∀ a ∈ K, ∀ b ∈ Xᶜ.erase x, b ∉ K → ¬r a b := fun a ha b hb hbK hab => by
    have := hmax (x, insert b K) (by
      simp only [hfam, mem_filter, mem_product, mem_powerset]
      exact ⟨⟨hxN, insert_subset (mem_of_mem_erase hb) hKY⟩, insert_subset hb hKx,
        mem_insert_of_mem htK, hKlink.insert ha hab⟩)
    simp [hbK] at this
    omega
  obtain ⟨c, hc⟩ : (Xᶜ.erase x \ K).Nonempty :=
    sdiff_nonempty.2 fun h => hK (subset_antisymm hKx h)
  obtain ⟨y, hy, b, hb, hyb⟩ := h2 x (Xᶜ.erase x \ K)
    (fun a ha => mem_erase.2 ⟨(mem_erase.1 (mem_sdiff.1 ha).1).1, mem_univ a⟩) ⟨c, hc⟩
    ⟨t, mem_sdiff.2 ⟨mem_erase.2 ⟨hxY.1.symm, mem_univ t⟩, fun h => (mem_sdiff.1 h).2 htK⟩⟩
  obtain ⟨hy, hyK⟩ := mem_sdiff.1 hy
  rw [mem_sdiff, mem_erase, mem_sdiff] at hb
  have hbX : b ∈ X := by
    by_contra hbX
    refine hout b (by_contra fun hbK => hb.2 ⟨mem_erase.2 ⟨hb.1.1, mem_compl.2 hbX⟩, hbK⟩) y hy hyK
      (Std.Symm.symm _ _ hyb)
  obtain ⟨a, ha, w, hw, haw⟩ := hY K hKY ⟨t, htK⟩
    ⟨x, mem_sdiff.2 ⟨mem_compl.2 hxY.2, fun h => notMem_erase x _ (hKx h)⟩⟩
  obtain ⟨hw, hwK⟩ := mem_sdiff.1 hw
  obtain rfl : w = x := by_contra fun hwx => hout a ha w (mem_erase.2 ⟨hwx, hw⟩) hwK haw
  have hyt : y ≠ t := fun h => hyK (h ▸ htK)
  have hyN : y ∈ N :=
    mem_filter.2 ⟨mem_erase.2 ⟨hyt, mem_of_mem_erase hy⟩, b, hbX, Std.Symm.symm _ _ hyb⟩
  have := hmax (y, insert w K) (by
    simp only [hfam, mem_filter, mem_product, mem_powerset]
    exact ⟨⟨hyN, insert_subset hw hKY⟩,
      insert_subset (mem_erase.2 ⟨((mem_erase.1 hy).1).symm, hw⟩)
        fun k hk => mem_erase.2 ⟨fun h => hyK (h ▸ hk), hKY hk⟩,
      mem_insert_of_mem htK, hKlink.insert ha haw⟩)
  simp [hwK] at this
  omega

/-- Induction along a growth from `s` to everything but `t` through connected sets with connected
complements. -/
theorem growth_induction [Std.Symm r] (h2 : ∀ x : α, IsLinkedSet r (univ.erase x)) {s t : α}
    (hst : s ≠ t) {Q : Finset α → Prop} (base : Q {s})
    (step : ∀ X x, s ∈ X → t ∉ X → x ∉ X → x ≠ t → (∃ p ∈ X, r p x) → IsLinkedSet r X →
      IsLinkedSet r Xᶜ → IsLinkedSet r (insert x X) → IsLinkedSet r (insert x X)ᶜ →
        Q X → Q (insert x X)) : Q (univ.erase t) := by
  suffices h : ∀ X : Finset α, s ∈ X → t ∉ X → IsLinkedSet r X → IsLinkedSet r Xᶜ →
      Q X → Q (univ.erase t) from
    h {s} (mem_singleton_self s) (by simpa using hst.symm) (isLinkedSet_singleton s)
      (by rw [compl_singleton]; exact h2 s) base
  intro X
  induction hn : Xᶜ.card using Nat.strong_induction_on generalizing X with
  | h n ih =>
    intro hs ht hX hY hQ
    rcases (Xᶜ.erase t).eq_empty_or_nonempty with he | hne
    · have : X = univ.erase t := by
        ext a
        by_cases ha : a = t
        · simp [ha, ht]
        · have : a ∈ X := by_contra fun h =>
            absurd (mem_erase.2 ⟨ha, mem_compl.2 h⟩) (by simp [he])
          simp [ha, this]
      exact this ▸ hQ
    · obtain ⟨x, hx, hxt, ⟨p, hp, hpx⟩, hY'⟩ := exists_growth_step h2 ⟨s, hs⟩ ht hne hY
      rw [← compl_insert] at hY'
      refine ih _ ?_ _ rfl (mem_insert_of_mem hs) (by simp [ht, hxt.symm]) (hX.insert hp hpx) hY'
        (step X x hs ht hx hxt ⟨p, hp, hpx⟩ hX hY (hX.insert hp hpx) hY' hQ)
      rw [← hn, compl_insert]
      exact card_erase_lt_of_mem (mem_compl.2 hx)

end SpineCalculus
