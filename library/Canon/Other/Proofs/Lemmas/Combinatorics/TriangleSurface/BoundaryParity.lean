import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# The parity of a cycle relative to the boundary of a disc

In a disc a set of interior edges that is even at the interior vertices gives a parity on the
boundary edges: it changes at a boundary vertex with the number of those edges there, and it
agrees on boundary edges whose ends are joined away from them.

## Main results

* `Canon.TriangleSurface.IsDisc.exists_parity`: the parity on the triangles.
* `Canon.TriangleSurface.IsDisc.exists_boundary_parity`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T Z : Finset (Finset α)}

/-- Two vertices of a triangle neither of which lies on the edges of `Z`. -/
def JoinedAway (T Z : Finset (Finset α)) : α → α → Prop :=
  fun v w => v ∉ vertices Z ∧ w ∉ vertices Z ∧ ∃ t ∈ T, v ∈ t ∧ w ∈ t

/-- **The parity of a relative cycle in a disc.** The triangles have a parity that changes
across the edges of the cycle alone; at a boundary vertex its values at the two boundary edges
differ by the number of edges of the cycle there. -/
theorem IsDisc.exists_parity (hT : IsDisc T) (hZ : Z ⊆ interior T)
    (heven : ∀ v ∈ interiorVertices T, Even (Z.filter (v ∈ ·)).card) :
    ∃ R : Finset α → ZMod 2,
      (∀ e ∈ interior T, ∀ s ∈ T, ∀ t ∈ T, e ⊆ s → e ⊆ t → s ≠ t →
        R s + R t = if e ∈ Z then 1 else 0) ∧
      ∀ v e f, e ∈ boundary T → f ∈ boundary T → e ≠ f → v ∈ e → v ∈ f →
        ∀ s ∈ T, ∀ t ∈ T, e ⊆ s → f ⊆ t → R s + R t = (Z.filter (v ∈ ·)).card := by
  classical
  let z : Finset α → ZMod 2 := fun e => if e ∈ Z then 1 else 0
  have hz : ∀ v, edgeSum (interior T) z v = (Z.filter (v ∈ ·)).card := fun v => by
    rw [edgeSum, sum_boole]
    congr 2
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZ h.1, h.2⟩, h.1⟩⟩
  have h0 := exists_coboundary_eq hT.card_eq hT.degree_le hT.connected
    (by rw [if_pos hT.boundary_nonempty]; exact hT.eulerChar_eq)
  obtain ⟨R, hR⟩ := h0.1 z fun v hv => by
    rw [hz v, ZMod.natCast_eq_zero_iff_even]; exact heven v hv
  refine ⟨R, fun e he s hs t ht hes het hne => ?_,
    fun v e f he hf hef hve hvf s hs t ht hes hft => ?_⟩
  · have hsub : ({s, t} : Finset (Finset α)) ⊆ T.filter (e ⊆ ·) := by
      simp [insert_subset_iff, hs, ht, hes, het]
    have heq := eq_of_subset_of_card_le hsub
      ((hT.degree_le e (mem_sdiff.1 he).1).trans (card_pair hne).ge)
    have := hR e he
    rwa [coboundary, ← heq, sum_pair hne] at this
  · have h := edgeSum_coboundary hT.card_eq R v
    have hpair : (boundary T).filter (v ∈ ·) = {e, f} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, he, hf, hve, hvf])
      (by rw [card_pair hef, h0.2 v (mem_vertices.2 ⟨e, he, hve⟩)])).symm
    have edge : ∀ d ∈ boundary T, ∀ u ∈ T, d ⊆ u → coboundary T R d = R u := by
      intro d hd u hu hdu
      obtain ⟨w, hw⟩ := card_eq_one.1 ((mem_filter.1 hd).2 : (T.filter (d ⊆ ·)).card = 1)
      have := mem_singleton.1 (hw ▸ mem_filter.2 ⟨hu, hdu⟩ : u ∈ ({w} : Finset (Finset α)))
      rw [coboundary, hw, sum_singleton, this]
    rw [edgeSum, show edges T = interior T ∪ boundary T from
      (sdiff_union_of_subset boundary_subset_edges).symm, filter_union,
      sum_union (disjoint_filter_filter (t := boundary T) (by exact sdiff_disjoint)),
      hpair, sum_pair hef, sum_congr rfl fun d hd => hR d (mem_filter.1 hd).1,
      edge e he s hs hes, edge f hf t ht hft] at h
    have h' := hz v
    rw [edgeSum] at h'
    rw [h', CharTwo.add_eq_zero] at h
    exact h.symm

/-- **The boundary parity of a relative cycle in a disc.** -/
theorem IsDisc.exists_boundary_parity (hT : IsDisc T) (hZ : Z ⊆ interior T)
    (heven : ∀ v ∈ interiorVertices T, Even (Z.filter (v ∈ ·)).card) :
    ∃ ρ : Finset α → ZMod 2,
      (∀ v e f, e ∈ boundary T → f ∈ boundary T → e ≠ f → v ∈ e → v ∈ f →
        ρ e + ρ f = (Z.filter (v ∈ ·)).card) ∧
      ∀ v w e f, e ∈ boundary T → f ∈ boundary T → v ∈ e → w ∈ f → v ∉ vertices Z →
        Relation.ReflTransGen (JoinedAway T Z) v w → ρ e = ρ f := by
  classical
  obtain ⟨R, hR, hjump⟩ := hT.exists_parity hZ heven
  -- the value at a boundary edge is that of its triangle
  have edge : ∀ d ∈ boundary T, ∃ t ∈ T, d ⊆ t ∧ coboundary T R d = R t := by
    intro d hd
    obtain ⟨t, ht⟩ := card_eq_one.1 ((mem_filter.1 hd).2 : (T.filter (d ⊆ ·)).card = 1)
    have hmem := mem_filter.1 (ht ▸ mem_singleton_self t : t ∈ T.filter (d ⊆ ·))
    exact ⟨t, hmem.1, hmem.2, by rw [coboundary, ht, sum_singleton]⟩
  refine ⟨coboundary T R, fun v e f he hf hef hve hvf => ?_,
    fun v w e f he hf hve hwf hv hvw => ?_⟩
  · obtain ⟨s, hs, hes, hse⟩ := edge e he
    obtain ⟨t, ht, hft, htf⟩ := edge f hf
    rw [hse, htf]
    exact hjump v e f he hf hef hve hvf s hs t ht hes hft
  · -- round a vertex away from the cycle the values agree
    have star : ∀ u, u ∉ vertices Z → ∀ s ∈ T, u ∈ s → ∀ t ∈ T, u ∈ t → R s = R t := by
      intro u hu s hs hus t ht hut
      have hj := hT.star_connected u s hs hus t ht hut
      clear ht hut
      induction hj with
      | refl => rfl
      | @tail a b _ hab ih =>
        obtain ⟨ha, hb, d, hd, hud, hda, hdb⟩ := hab
        refine ih.trans ?_
        rcases eq_or_ne a b with rfl | hne
        · rfl
        have hint : d ∈ interior T := mem_sdiff.2 ⟨hd, fun hbd =>
          hne (card_le_one.1 (mem_filter.1 hbd).2.le a (mem_filter.2 ⟨ha, hda⟩) b
            (mem_filter.2 ⟨hb, hdb⟩))⟩
        have := hR d hint a ha b hb hda hdb hne
        rw [if_neg fun hdZ => hu (mem_vertices.2 ⟨d, hdZ, hud⟩)] at this
        exact CharTwo.add_eq_zero.1 this
    obtain ⟨s, hs, hes, hse⟩ := edge e he
    obtain ⟨t, ht, hft, htf⟩ := edge f hf
    rw [hse, htf]
    suffices H : w ∉ vertices Z ∧ ∀ u ∈ T, w ∈ u → R s = R u from H.2 t ht (hft hwf)
    clear hwf hft
    induction hvw with
    | refl => exact ⟨hv, fun u hu hvu => star v hv s hs (hes hve) u hu hvu⟩
    | @tail a b _ hab ih =>
      obtain ⟨ha, hb, d, hd, had, hbd⟩ := hab
      exact ⟨hb, fun u hu hbu => (ih.2 d hd had).trans (star b hb d hd hbd u hu hbu)⟩

end Canon.TriangleSurface
