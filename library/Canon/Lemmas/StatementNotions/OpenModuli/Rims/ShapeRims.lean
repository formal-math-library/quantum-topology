/-
The rims of a surface in terms of the list from which it is glued.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Relations
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Shape

/-!
# Rims and shapes

A surface that is glued as a list of discs and edges says has the same rims as the list.

## Main result

* `StatementNotions.OpenModuli.SurfaceFamily.HasShape.hasRims_iff`
-/

open ChainFactorization FurtherNotions.CircleCap Set Function Topology Manifold MulAction
open scoped ContDiff Pointwise

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Lists

variable {L : Type u} {α β : OpenClosedBoundary L} {l : CellList α β} {a b : ℕ}

/-- Edges keep the boundary circles. -/
theorem _root_.ChainFactorization.CellList.Joins.mem_rim_iff (h : l.Joins a b) (hl : l.IsNodal)
    (s : ℕ) : a ∈ rim l.next l.opposite s ↔ l.next b ∈ rim l.next l.opposite s := by
  rw [← h.opposite_eq hl, next_mem_rim_iff]

/-- The opposite slots of slots. -/
theorem opposite_mem_slots_iff (hl : l.IsNodal) : l.opposite a ∈ l.slots ↔ a ∈ l.slots :=
  ⟨fun h => opposite_opposite hl a ▸ hl.opposite_mem_slots h, hl.opposite_mem_slots⟩

/-- The corners on the boundary circle of a slot are those of slots. -/
theorem mem_slots_of_mem_rim (hl : l.IsNodal) (hb : b ∈ l.slots)
    (h : a ∈ rim l.next l.opposite b) : a ∈ l.slots :=
  (mem_iff_of_sameCycle (f := l.next * l.opposite) (S := {a | a ∈ l.slots})
    (mem_stabilizer_set.2 fun _ => hl.next_mem_slots_iff.trans (opposite_mem_slots_iff hl)) h).1 hb

end Lists

namespace SurfaceFamily.HasShape

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
  {l : CellList α β} {q : ℕ → Set ((𝓡∂ 2).boundary X.carrier)} {J : Set (Fin β.numOpen)}
  (h : X.HasShape l q) (hl : l.IsNodal)

include h hl

/-- The boundary circle of an open boundary that follows itself. -/
theorem mem_rim_iff {k : Fin α.numOpen ⊕ Fin β.numOpen} {s : ℕ} (hs : l.HasEnd k s)
    (hk : X.next k = k) {a : ℕ} {x : (𝓡∂ 2).boundary X.carrier} (hx : x ∈ q a) :
    a ∈ rim l.next l.opposite s ↔ ConnectedComponents.mk x = X.side k k.isLeft := by
  have hk' : X.side k k.isRight = X.side k k.isLeft := next_eq_iff.1 hk
  refine ⟨fun ha => ?_, fun hx' => ?_⟩
  · let S : Set ℕ := {a | ∀ x ∈ q a, ConnectedComponents.mk x = X.side k k.isLeft}
    suffices hS : l.next * l.opposite ∈ stabilizer (Equiv.Perm ℕ) S from
      (mem_iff_of_sameCycle hS ha).1 (fun y hy => (h.mk_eq_side hs y hy).trans hk') x hx
    refine mem_stabilizer_set.2 fun a => ?_
    show (∀ y ∈ q (l.next (l.opposite a)), _) ↔ ∀ y ∈ q a, _
    by_cases ha : a ∈ l.slots
    · obtain ⟨x, hx⟩ := h.nonempty a ha
      obtain ⟨y, hy⟩ := h.nonempty _ (hl.next_mem_slots (hl.opposite_mem_slots ha))
      obtain h' | hj := opposite_cases hl a
      · obtain ⟨e, he⟩ := hl.exists_hasEnd_of_opposite X.numClosed_in ha h'
        rw [h'] at hy ⊢
        have h1 : X.side e e.isLeft = X.side k k.isLeft ↔ e = k := by
          rw [← hk', eq_comm]
          exact next_eq_iff.symm.trans (by rw [hk, eq_comm])
        have h2 : X.side e e.isRight = X.side k k.isLeft ↔ e = k :=
          next_eq_iff.symm.trans ⟨fun h => X.next.injective (h.trans hk.symm), fun h => h ▸ hk⟩
        exact ⟨fun h3 z hz => (h.mk_eq_side he z hz).trans (h2.2 (h1.1
            ((h.mk_next_eq_side he y hy).symm.trans (h3 y hy)))),
          fun h3 z hz => (h.mk_next_eq_side he z hz).trans (h1.2 (h2.1
            ((h.mk_eq_side he x hx).symm.trans (h3 x hx))))⟩
      · exact ⟨fun h1 x hx => (h.mk_eq_mk hj x hx y hy).trans (h1 y hy),
          fun h1 y hy => (h.mk_eq_mk hj x hx y hy).symm.trans (h1 x hx)⟩
    · refine iff_of_true (fun y hy => (ha ?_).elim) fun y hy => (ha (h.mem_slots hy)).elim
      rw [← opposite_mem_slots_iff hl, ← hl.next_mem_slots_iff]
      exact h.mem_slots hy
  · obtain ⟨y, hy⟩ := h.nonempty s (hs.mem_slots hl)
    exact h.mem_of_mk_eq (fun a b hab => hab.mem_rim_iff hl s) hy hx
      ((h.mk_eq_side hs y hy).trans (hk'.trans hx'.symm)) self_mem_rim

/-- **An open boundary follows itself** if and only if it is alone on its circle. -/
theorem next_eq_self_iff {k : Fin α.numOpen ⊕ Fin β.numOpen} {s : ℕ} (hs : l.HasEnd k s) :
    X.next k = k ↔ ∀ a ∈ rim l.next l.opposite s, l.opposite a = a → a = s := by
  refine ⟨fun hk a ha ha' => ?_, fun h' => ?_⟩
  · obtain ⟨e, he⟩ := hl.exists_hasEnd_of_opposite X.numClosed_in
      (mem_slots_of_mem_rim hl (hs.mem_slots hl) ha) ha'
    obtain ⟨x, hx⟩ := h.nonempty a (he.mem_slots hl)
    have h1 := (h.mem_rim_iff hl hs hk hx).1 ha
    rw [h.mk_eq_side he x hx] at h1
    obtain rfl : e = k := X.next.injective ((next_eq_iff.2 h1).trans hk.symm)
    exact hl.hasEnd_unique he hs
  · obtain ⟨a, ha⟩ := hl.exists_hasEnd (X.next.symm k)
    obtain ⟨x, hx⟩ := h.nonempty a (ha.mem_slots hl)
    obtain ⟨y, hy⟩ := h.nonempty _ (hl.next_mem_slots (hs.mem_slots hl))
    have h1 : a ∈ rim l.next l.opposite s := by
      refine h.mem_of_mk_eq (fun a b hab => hab.mem_rim_iff hl s) hy hx ?_
        (next_self_mem_rim (hs.opposite_eq_self hl))
      rw [h.mk_eq_side ha x hx, h.mk_next_eq_side hs y hy, ← side_next, Equiv.apply_symm_apply]
    obtain rfl := h' a h1 (ha.opposite_eq_self hl)
    rw [← Equiv.eq_symm_apply]
    exact hs.eq ha hl

/-- **A surface has the same rims** as its list. -/
theorem hasRims_iff : X.HasRims J ↔ FurtherNotions.CircleCap.HasRims l J := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X.carrier
  refine ⟨fun H => IsRims.mk' ?_ ?_, fun H => ?_⟩
  · rintro s ⟨k, hk, hs⟩
    exact (h.next_eq_self_iff hl (k := .inr k) hs).1 (H.next_eq k hk)
  · rintro S ⟨a, ha⟩ hσ hτ
    by_cases hS : ∃ a ∈ S, a ∈ l.slots
    · obtain ⟨a, ha, ha'⟩ := hS
      obtain ⟨x, hx⟩ := h.nonempty a ha'
      obtain ⟨U, hU, h1, h2⟩ := h.exists_isClopen (mem_stabilizer_set.1 hσ) fun a b hab => by
        rw [← hab.opposite_eq hl]
        exact (mem_stabilizer_set.1 hτ a).symm
      obtain ⟨y, hy, h3⟩ := H.exists_boundary x
      have hyU : y.1 ∈ U := hU.connectedComponent_subset ((h1 a x hx).2 ha) hy
      obtain ⟨b, z, hz, hzy⟩ := h2 y hyU
      refine ⟨b, (h1 b z hz).1
        (((hU.preimage continuous_subtype_val).mem_iff_of_mk_eq hzy).2 hyU), ?_⟩
      rintro s ⟨k, hk, hs⟩ hb
      exact h3 k hk (hzy.symm.trans ((h.mem_rim_iff hl (k := .inr k) hs (H.next_eq k hk) hz).1 hb))
    · push Not at hS
      refine ⟨a, ha, ?_⟩
      rintro s ⟨k, hk, hs⟩ h'
      exact hS a ha (mem_slots_of_mem_rim hl (hl.end_mem_slots hs (List.mem_singleton_self s)) h')
  · have hn : ∀ k ∈ J, X.next (.inr k) = .inr k := fun k hk => by
      obtain ⟨s, hs⟩ := hl.exists_hasEnd (.inr k)
      exact (h.next_eq_self_iff hl hs).2 (H.eq_of_opposite s ⟨k, hk, hs⟩)
    refine ⟨hn, fun x => ?_⟩
    obtain ⟨x', hx⟩ : ∃ x' : (𝓡∂ 2).boundary X.carrier, x'.1 ∈ connectedComponent x :=
      let ⟨x', hx, hx'⟩ := X.nonempty_freeBoundary x
      ⟨⟨x', hx'⟩, hx⟩
    by_cases hy : ∀ k ∈ J, ConnectedComponents.mk x' ≠ X.side (.inr k) false
    · exact ⟨x', hx, hy⟩
    push Not at hy
    obtain ⟨k, hk, e⟩ := hy
    obtain ⟨s, hs⟩ := hl.exists_hasEnd (.inr k)
    obtain ⟨z, hz⟩ := h.nonempty s (hs.mem_slots hl)
    have hC : IsClopen (connectedComponent x) := isClopen_connectedComponent
    have hzC : z.1 ∈ connectedComponent x :=
      ((hC.preimage continuous_subtype_val).mem_iff_of_mk_eq ((h.mk_eq_side hs z hz).trans
        ((next_eq_iff.1 (hn k hk)).trans e.symm))).2 hx
    let S : Set ℕ := {a | ∃ w ∈ q a, w.1 ∈ connectedComponent x}
    have hσ : l.next ∈ stabilizer (Equiv.Perm ℕ) S := mem_stabilizer_set.2 fun a => by
      constructor
      · rintro ⟨w, hw, hwC⟩
        obtain ⟨v, hv⟩ := h.nonempty a (hl.next_mem_slots_iff.1 (h.mem_slots hw))
        refine ⟨v, hv, ?_⟩
        rw [connectedComponent_eq hwC, ← connectedComponent_eq (h.mem_connectedComponent hv hw)]
        exact _root_.mem_connectedComponent
      · rintro ⟨w, hw, hwC⟩
        obtain ⟨v, hv⟩ := h.nonempty _ (hl.next_mem_slots (h.mem_slots hw))
        exact ⟨v, hv, connectedComponent_eq hwC ▸ h.mem_connectedComponent hw hv⟩
    have hj : ∀ {a b}, l.Joins a b → a ∈ S → b ∈ S := fun {a b} hab ⟨w, hw, hwC⟩ => by
      have hb : b ∈ l.slots := hab.opposite_eq hl ▸ hl.opposite_mem_slots (h.mem_slots hw)
      obtain ⟨v, hv⟩ := h.nonempty _ (hl.next_mem_slots hb)
      exact (mem_stabilizer_set.1 hσ b).1 ⟨v, hv, ((hC.preimage
        continuous_subtype_val).mem_iff_of_mk_eq (h.mk_eq_mk hab w hw v hv)).1 hwC⟩
    have hτ : l.opposite ∈ stabilizer (Equiv.Perm ℕ) S := mem_stabilizer_set.2 fun a => by
      obtain h1 | h1 := opposite_cases hl a
      · exact (congrArg (· ∈ S) h1).to_iff
      · exact ⟨hj h1.symm, hj h1⟩
    obtain ⟨a, ⟨w, hw, hwC⟩, h1⟩ := H.exists_notMem (S := S) ⟨s, z, hz, hzC⟩ hσ hτ
    refine ⟨w, hwC, fun k hk e => ?_⟩
    obtain ⟨s, hs⟩ := hl.exists_hasEnd (.inr k)
    exact h1 s ⟨k, hk, hs⟩ ((h.mem_rim_iff hl hs (hn k hk) hw).2 e)

end SurfaceFamily.HasShape

end StatementNotions.OpenModuli
