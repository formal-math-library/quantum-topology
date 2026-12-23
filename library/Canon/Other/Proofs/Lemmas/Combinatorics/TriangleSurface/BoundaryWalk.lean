import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryDegree
import Mathlib.Logic.Equiv.Defs

/-!
# Going along the boundary of a surface

Each vertex of the boundary has two boundary edges, so from a vertex and an edge at it one goes
to the far end of the edge and on to the other edge there. Edges that form a path are run through
in this way from one end to the other.

## Main definitions

* `Canon.TriangleSurface.BoundaryDart`: a boundary edge at one of its ends.
* `Canon.TriangleSurface.boundaryTurn`: the other edge at the same end.
* `Canon.TriangleSurface.boundaryNext`: the next edge at its first end.

## Main results

* `Canon.TriangleSurface.exists_walk`: paths of boundary edges are run through.
* `Canon.TriangleSurface.iterate_reverse`: such a way can be gone back.
-/

noncomputable section

namespace Canon.TriangleSurface

open Finset Function

variable {α : Type} [DecidableEq α] {T B : Finset (Finset α)}

/-- A boundary edge with one of its ends. -/
abbrev BoundaryDart (T : Finset (Finset α)) : Type :=
  {z : α × Finset α // z.2 ∈ boundary T ∧ z.1 ∈ z.2}

/-- The far end of an edge at one end. -/
private theorem exists_far (z : BoundaryDart T) :
    ∃ w, w ≠ z.1.1 ∧ w ∈ z.1.2 ∧ z.1.2 = {z.1.1, w} := by
  obtain ⟨w, hw⟩ := card_eq_one.1 (show (z.1.2.erase z.1.1).card = 1 by
    rw [card_erase_of_mem z.2.2, (mem_edges.1 (boundary_subset_edges z.2.1)).1])
  have hwm : w ∈ z.1.2.erase z.1.1 := hw ▸ mem_singleton_self w
  exact ⟨w, (mem_erase.1 hwm).1, (mem_erase.1 hwm).2, by rw [← insert_erase z.2.2, hw]⟩

/-- The other boundary edge at the end of a dart. -/
private theorem exists_other (hT : IsSurface T) (z : BoundaryDart T) :
    ∃ f, f ≠ z.1.2 ∧ (f ∈ boundary T ∧ z.1.1 ∈ f) ∧
      ∀ g ∈ boundary T, z.1.1 ∈ g → g = z.1.2 ∨ g = f := by
  have he : z.1.2 ∈ (boundary T).filter (z.1.1 ∈ ·) := mem_filter.2 z.2
  have hv : z.1.1 ∈ vertices (boundary T) := mem_vertices.2 ⟨z.1.2, z.2⟩
  obtain ⟨f, hf⟩ := card_eq_one.1 (show (((boundary T).filter (z.1.1 ∈ ·)).erase z.1.2).card = 1 by
    rw [card_erase_of_mem he, hT.card_boundary_eq_two hv])
  have hfm : f ∈ ((boundary T).filter (z.1.1 ∈ ·)).erase z.1.2 := hf ▸ mem_singleton_self f
  refine ⟨f, (mem_erase.1 hfm).1, mem_filter.1 (mem_erase.1 hfm).2, fun g hg hvg => ?_⟩
  refine (eq_or_ne g z.1.2).imp id fun hne => mem_singleton.1 (hf ▸ mem_erase.2 ⟨hne, ?_⟩)
  exact mem_filter.2 ⟨hg, hvg⟩

/-- The same edge at its far end. -/
private def flipEnd (z : BoundaryDart T) : BoundaryDart T :=
  ⟨((exists_far z).choose, z.1.2), z.2.1, (exists_far z).choose_spec.2.1⟩

/-- The other edge at the same end. -/
private def turnEdge (hT : IsSurface T) (z : BoundaryDart T) : BoundaryDart T :=
  ⟨(z.1.1, (exists_other hT z).choose), (exists_other hT z).choose_spec.2.1⟩

private theorem flipEnd_involutive : Involutive (flipEnd (T := T)) := fun z => by
  obtain ⟨h1, -, h3⟩ := (exists_far z).choose_spec
  obtain ⟨g1, g2, -⟩ := (exists_far (flipEnd z)).choose_spec
  refine Subtype.ext (Prod.ext ?_ rfl)
  have h : (exists_far (flipEnd z)).choose ∈ ({z.1.1, (exists_far z).choose} : Finset α) :=
    h3.le g2
  rw [Finset.mem_insert, Finset.mem_singleton] at h
  exact h.resolve_right g1

private theorem turnEdge_involutive (hT : IsSurface T) : Involutive (turnEdge hT) := fun z => by
  obtain ⟨h1, -, h3⟩ := (exists_other hT z).choose_spec
  obtain ⟨g1, g2, -⟩ := (exists_other hT (turnEdge hT z)).choose_spec
  exact Subtype.ext (Prod.ext rfl ((h3 _ g2.1 g2.2).resolve_right g1))

/-- The other edge at the same end, as a permutation. -/
def boundaryTurn (hT : IsSurface T) : Equiv.Perm (BoundaryDart T) :=
  (turnEdge_involutive hT).toPerm _

/-- One step along the boundary: to the far end and on to the other edge there. -/
def boundaryNext (hT : IsSurface T) : Equiv.Perm (BoundaryDart T) :=
  ((flipEnd_involutive (T := T)).toPerm _).trans (boundaryTurn hT)

/-- Turning keeps the end. -/
theorem boundaryTurn_fst (hT : IsSurface T) (z : BoundaryDart T) :
    (boundaryTurn hT z).1.1 = z.1.1 :=
  rfl

/-- The other edge at an end is turned to. -/
theorem boundaryTurn_eq (hT : IsSurface T) {z z' : BoundaryDart T} (hv : z'.1.1 = z.1.1)
    (hne : z'.1.2 ≠ z.1.2) : boundaryTurn hT z = z' := by
  obtain ⟨-, -, h3⟩ := (exists_other hT z).choose_spec
  exact Subtype.ext (Prod.ext hv.symm
    ((h3 _ z'.2.1 (hv ▸ z'.2.2)).resolve_left hne).symm)

/-- The next dart after an edge. -/
theorem boundaryNext_eq (hT : IsSurface T) {z z' : BoundaryDart T} (hne : z'.1.2 ≠ z.1.2)
    (hv : z'.1.1 ≠ z.1.1) (hmem : z'.1.1 ∈ z.1.2) : boundaryNext hT z = z' := by
  refine boundaryTurn_eq hT ?_ hne
  obtain ⟨-, -, h3⟩ := (exists_far z).choose_spec
  have h : z'.1.1 ∈ ({z.1.1, (exists_far z).choose} : Finset α) := h3.le hmem
  rw [Finset.mem_insert, Finset.mem_singleton] at h
  exact h.resolve_left hv

/-- Turning undoes a step taken backwards. -/
theorem boundaryNext_turn_next (hT : IsSurface T) (z : BoundaryDart T) :
    boundaryNext hT (boundaryTurn hT (boundaryNext hT z)) = boundaryTurn hT z := by
  simp only [boundaryNext, boundaryTurn, Equiv.trans_apply, Involutive.coe_toPerm,
    turnEdge_involutive hT _, flipEnd_involutive _]

/-- A way that ends in turning is a way back. -/
theorem iterate_reverse (hT : IsSurface T) {a b : BoundaryDart T} {n : ℕ}
    (h : (boundaryNext hT)^[n] a = boundaryTurn hT b) :
    ∀ j ≤ n, (boundaryNext hT)^[j] b = boundaryTurn hT ((boundaryNext hT)^[n - j] a) := by
  intro j hj
  induction j with
  | zero =>
    rw [Nat.sub_zero, h, iterate_zero, id_eq]
    exact ((turnEdge_involutive hT) b).symm
  | succ j ih =>
    rw [iterate_succ_apply', ih (by omega), show n - j = n - (j + 1) + 1 by omega,
      iterate_succ_apply', boundaryNext_turn_next]

/-- **Running through a path.** Boundary edges in a set with one of them at each of two ends and
at most two at each point are run through from one end to the other, meeting its inner points
only. -/
theorem exists_walk (hT : IsSurface T) (hB : B ⊆ boundary T)
    (hle : ∀ u, (B.filter (u ∈ ·)).card ≤ 2) {a b : α} (hab : a ≠ b)
    (hends : ∀ u, (B.filter (u ∈ ·)).card = 1 → u = a ∨ u = b)
    (hb : (B.filter (b ∈ ·)).card = 1) (hlink : Relation.ReflTransGen (EdgeLinked B) a b)
    {za zb : BoundaryDart T} (ha₁ : za.1.1 = a) (ha₂ : za.1.2 ∈ B)
    (hdega : (B.filter (a ∈ ·)).card = 1) (hb₁ : zb.1.1 = b) (hb₂ : zb.1.2 ∈ B) :
    ∃ n, 0 < n ∧ (boundaryNext hT)^[n] za = boundaryTurn hT zb ∧
      ∀ j, 0 < j → j < n →
        ((boundaryNext hT)^[j] za).1.1 ∈ vertices B ∧ ((boundaryNext hT)^[j] za).1.1 ≠ a ∧
          ((boundaryNext hT)^[j] za).1.1 ≠ b := by
  obtain ⟨k, hk⟩ : ∃ k, B.card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing B a za with
  | _ k ih =>
  obtain ⟨w, hwa, -, hew⟩ := exists_far za
  rw [ha₁] at hew hwa
  set e := za.1.2
  have hwe : w ∈ e := hew ▸ by simp
  have hae : a ∈ e := ha₁ ▸ za.2.2
  obtain ⟨e₀, he₀⟩ := card_eq_one.1 hdega
  have heq : e₀ = e := (mem_singleton.1 (he₀ ▸ mem_filter.2 ⟨ha₂, hae⟩)).symm
  subst heq
  by_cases hwb : w = b
  · subst hwb
    obtain ⟨f, hf⟩ := card_eq_one.1 hb
    have hzb : zb.1.2 = e :=
      (mem_singleton.1 (hf ▸ mem_filter.2 ⟨hb₂, hb₁ ▸ zb.2.2⟩)).trans
        (mem_singleton.1 (hf ▸ mem_filter.2 ⟨ha₂, hwe⟩)).symm
    refine ⟨1, one_pos, ?_, fun j hj hj' => absurd hj (by omega)⟩
    let z' : BoundaryDart T := ⟨(w, e), za.2.1, hwe⟩
    have hne := (boundaryTurn hT z').2
    rw [Function.iterate_one]
    have hzb' : zb = z' := Subtype.ext (Prod.ext hb₁ hzb)
    rw [hzb']
    refine boundaryNext_eq hT ?_ (by rw [boundaryTurn_fst]; exact ha₁ ▸ hwa)
      (by rw [boundaryTurn_fst]; exact hwe)
    exact (exists_other hT z').choose_spec.1
  have hw2 : (B.filter (w ∈ ·)).card = 2 := by
    refine le_antisymm (hle w) (Nat.succ_le_of_lt ((Nat.one_le_iff_ne_zero.2 ?_).lt_of_ne' ?_))
    · exact (card_pos.2 ⟨e, mem_filter.2 ⟨ha₂, hwe⟩⟩).ne'
    · exact fun h => (hends w h).elim hwa hwb
  obtain ⟨f, hf⟩ := card_eq_one.1 (show ((B.filter (w ∈ ·)).erase e).card = 1 by
    rw [card_erase_of_mem (mem_filter.2 ⟨ha₂, hwe⟩), hw2])
  have hfm : f ∈ (B.filter (w ∈ ·)).erase e := hf ▸ mem_singleton_self f
  obtain ⟨hfe, hfB, hwf⟩ : f ≠ e ∧ f ∈ B ∧ w ∈ f :=
    ⟨(mem_erase.1 hfm).1, mem_filter.1 (mem_erase.1 hfm).2⟩
  have haf : a ∉ f := fun haf => hfe (mem_singleton.1 (he₀ ▸ mem_filter.2 ⟨hfB, haf⟩))
  set B' := B.erase e
  have hdeg : ∀ u, u ∉ e → B'.filter (u ∈ ·) = B.filter (u ∈ ·) := fun u hu => by
    rw [filter_erase]; exact erase_eq_of_notMem fun h => hu (mem_filter.1 h).2
  have hw1 : (B'.filter (w ∈ ·)).card = 1 := by
    rw [filter_erase, hf, card_singleton]
  have hbe : b ∉ e := fun hbe => by
    rw [hew, Finset.mem_insert, Finset.mem_singleton] at hbe
    exact hbe.elim (Ne.symm hab) (Ne.symm hwb)
  have hreach : ∀ u, Relation.ReflTransGen (EdgeLinked B) a u →
      u = a ∨ Relation.ReflTransGen (EdgeLinked B') w u := fun u hu => by
    induction hu with
    | refl => exact .inl rfl
    | @tail x y _ hxy ih' =>
      obtain ⟨g, hg, hxg, hyg⟩ := hxy
      rcases eq_or_ne g e with hge | hge
      · rw [hge, hew, Finset.mem_insert, Finset.mem_singleton] at hyg
        rcases hyg with h | h
        exacts [.inl h, .inr (h.symm ▸ .refl)]
      refine .inr ((ih'.resolve_left fun hx => hge ?_).tail ⟨g, mem_erase.2 ⟨hge, hg⟩, hxg, hyg⟩)
      exact mem_singleton.1 (he₀ ▸ mem_filter.2 ⟨hg, hx ▸ hxg⟩)
  obtain ⟨n, hn, hnext, hmid⟩ := ih B'.card (hk ▸ card_erase_lt_of_mem ha₂)
    (fun g hg => hB (mem_of_mem_erase hg))
    (fun u => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hle u))
    (a := w) hwb
    (fun u hu => by
      rcases eq_or_ne u w with rfl | huw
      · exact .inl rfl
      rcases eq_or_ne u a with rfl | hua
      · rw [filter_erase, he₀] at hu
        simp at hu
      refine (hends u ?_).elim (absurd · hua) .inr
      rwa [← hdeg u fun hue => ?_]
      rw [hew, Finset.mem_insert, Finset.mem_singleton] at hue
      exact hue.elim hua huw)
    (by rw [hdeg b hbe, hb]) ((hreach b hlink).resolve_left (Ne.symm hab))
    (za := ⟨(w, f), hB hfB, hwf⟩) rfl (mem_erase.2 ⟨hfe, hfB⟩) hw1
    (mem_erase.2 ⟨fun h => hbe (h ▸ hb₁ ▸ zb.2.2), hb₂⟩) rfl
  have hstep : boundaryNext hT za = ⟨(w, f), hB hfB, hwf⟩ :=
    boundaryNext_eq hT hfe (ha₁ ▸ hwa) hwe
  refine ⟨n + 1, n.succ_pos, by rw [iterate_succ_apply, hstep, hnext], fun j hj hjn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [iterate_succ_apply, hstep]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact ⟨mem_vertices.2 ⟨f, hfB, hwf⟩, hwa, hwb⟩
  obtain ⟨h1, h2, h3⟩ := hmid j hj0 (by omega)
  refine ⟨?_, fun h => ?_, h3⟩
  · obtain ⟨g, hg, hxg⟩ := mem_vertices.1 h1
    exact mem_vertices.2 ⟨g, mem_of_mem_erase hg, hxg⟩
  · obtain ⟨g, hg, hxg⟩ := mem_vertices.1 h1
    exact (mem_erase.1 hg).1 (mem_singleton.1 (he₀ ▸ mem_filter.2 ⟨mem_of_mem_erase hg, h ▸ hxg⟩))

end Canon.TriangleSurface
