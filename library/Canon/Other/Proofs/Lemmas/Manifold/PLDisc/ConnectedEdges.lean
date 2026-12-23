import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.SegmentChain
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A connected set in the space of some edges

A function of edges of embedded triangles that agrees at the common ends is constant along a
connected set in their space.

## Main results

* `Canon.PLDisc.IsEmbedded.eq_of_preconnected`
* `Canon.PLDisc.IsEmbedded.linked_of_preconnected`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {D B : Finset (Finset E)} {e f : Finset E} {K : Set E}

/-- A common point of two different edges is a common end. -/
theorem IsEmbedded.mem_of_mem_two_edges (hD : IsEmbedded D id) (he : e ∈ edges D)
    (hf : f ∈ edges D) (hne : e ≠ f) {z : E} (hze : z ∈ convexHull ℝ (e : Set E))
    (hzf : z ∈ convexHull ℝ (f : Set E)) : z ∈ e := by
  obtain ⟨g, hge, hg, hzg⟩ := exists_mem_openFace hze
  rcases eq_or_ne g e with rfl | hgne
  · obtain ⟨w, hw, hw₁, rfl⟩ := hzg
    exact absurd (hD.edge_eq_of_mem_openFace he hf hw hw₁ hzf) hne
  have h1 : g.card ≤ 1 := by
    have := card_lt_card (hge.ssubset_of_ne hgne)
    have := (mem_edges.1 he).1
    omega
  obtain ⟨v, rfl⟩ := card_eq_one.1 (le_antisymm h1 hg.card_pos)
  rw [openFace_singleton, Set.mem_singleton_iff] at hzg
  exact hzg ▸ hge (mem_singleton_self v)

/-- **Constancy along a connected set.** A function of edges that agrees at common ends in the set
agrees on the edges at its points. -/
theorem IsEmbedded.eq_of_preconnected {β : Type*} (hD : IsEmbedded D id) (hB : B ⊆ edges D)
    (hK : IsPreconnected K) (hsub : K ⊆ ⋃ e ∈ B, convexHull ℝ (e : Set E)) (ρ : Finset E → β)
    (hρ : ∀ e ∈ B, ∀ f ∈ B, ∀ z ∈ K, z ∈ e → z ∈ f → ρ e = ρ f) (he : e ∈ B) (hf : f ∈ B)
    {v w : E} (hv : v ∈ K) (hw : w ∈ K) (hve : v ∈ convexHull ℝ (e : Set E))
    (hwf : w ∈ convexHull ℝ (f : Set E)) : ρ e = ρ f := by
  classical
  by_contra hne
  have hclosed : ∀ X : Finset (Finset E), IsClosed (⋃ d ∈ X, convexHull ℝ (d : Set E)) := fun X =>
    X.finite_toSet.isClosed_biUnion fun d _ => d.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨z, hzK, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hK _ _
    (hclosed (B.filter (ρ · = ρ e))) (hclosed (B.filter fun d => ¬ ρ d = ρ e))
    (fun z hz => by
      obtain ⟨d, hd, hzd⟩ := Set.mem_iUnion₂.1 (hsub hz)
      by_cases h : ρ d = ρ e
      · exact .inl (Set.mem_iUnion₂.2 ⟨d, mem_filter.2 ⟨hd, h⟩, hzd⟩)
      · exact .inr (Set.mem_iUnion₂.2 ⟨d, mem_filter.2 ⟨hd, h⟩, hzd⟩))
    ⟨v, hv, Set.mem_iUnion₂.2 ⟨e, mem_filter.2 ⟨he, rfl⟩, hve⟩⟩
    ⟨w, hw, Set.mem_iUnion₂.2 ⟨f, mem_filter.2 ⟨hf, fun h => hne h.symm⟩, hwf⟩⟩
  obtain ⟨d, hd, hzd⟩ := Set.mem_iUnion₂.1 hz₁
  obtain ⟨d', hd', hzd'⟩ := Set.mem_iUnion₂.1 hz₂
  obtain ⟨hdB, hdρ⟩ := mem_filter.1 hd
  obtain ⟨hdB', hdρ'⟩ := mem_filter.1 hd'
  have hdd : d ≠ d' := fun h => hdρ' (h ▸ hdρ)
  exact hdρ' ((hρ d hdB d' hdB' z hzK (hD.mem_of_mem_two_edges (hB hdB) (hB hdB') hdd hzd hzd')
    (hD.mem_of_mem_two_edges (hB hdB') (hB hdB) hdd.symm hzd' hzd)).symm.trans hdρ)

/-- Edges that cover a connected set link the ends of those at its points. -/
theorem IsEmbedded.linked_of_preconnected (hD : IsEmbedded D id) (hB : B ⊆ edges D)
    (hK : IsPreconnected K) (hsub : K ⊆ ⋃ e ∈ B, convexHull ℝ (e : Set E)) (he : e ∈ B)
    (hf : f ∈ B) {v w : E} (hv : v ∈ K) (hw : w ∈ K) (hve : v ∈ convexHull ℝ (e : Set E))
    (hwf : w ∈ convexHull ℝ (f : Set E)) {a b : E} (ha : a ∈ e) (hb : b ∈ f) :
    Relation.ReflTransGen (EdgeLinked B) a b := by
  have h := hD.eq_of_preconnected hB hK hsub
    (fun d => ∃ x ∈ d, Relation.ReflTransGen (EdgeLinked B) a x)
    (fun d hd d' hd' z _ hzd hzd' => propext
      ⟨fun ⟨x, hx, h⟩ => ⟨z, hzd', h.tail ⟨d, hd, hx, hzd⟩⟩,
        fun ⟨x, hx, h⟩ => ⟨z, hzd, h.tail ⟨d', hd', hx, hzd'⟩⟩⟩) he hf hv hw hve hwf
  obtain ⟨x, hx, hax⟩ : ∃ x ∈ f, Relation.ReflTransGen (EdgeLinked B) a x :=
    cast h ⟨a, ha, .refl⟩
  exact hax.tail ⟨f, hf, hx, hb⟩

end Canon.PLDisc
