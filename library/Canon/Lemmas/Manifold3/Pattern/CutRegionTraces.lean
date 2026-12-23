/-
The new faces of a cut region that are off the traces.
-/
import Canon.Lemmas.Combinatorics.FinePattern.IdealChoice
import Canon.Lemmas.Manifold3.Pattern.CutRegionModel

/-!
# New faces off the traces

The traces of later surfaces meet the boundary of a region only where they continue into one parent
face, so a new face next to two kept faces is off the traces.  As a triangle has at most one
chosen edge, the corners of a chosen edge span no marked edge if some choice in each triangle
does so.

## Main results

* `Manifold3.Pattern.CutRegion.exists_face_off_traces`: between two kept faces.
* `Manifold3.Pattern.CutRegion.not_isMarkedEdge_of_chosen`: below a chosen edge.

This file contains auxiliary lemmas only.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- **A new face next to two kept faces is off the traces.** -/
theorem exists_face_off_traces
    (hΔ : ∀ i y, ({S.region.bd y, S.region.bd (S.region.next y)} : Finset S.region.Vert) ∉
      S.region.traceEdges i) {k k' : σ.Kept} {n : S.New} (hne : k ≠ k')
    (h : S.newFaces.childAdj.Adj (.inl k) (.inr n))
    (h' : S.newFaces.childAdj.Adj (.inl k') (.inr n)) :
    ∃ q, n.1 = .inr q ∧ ∀ i, q ∉ S.region.fineRegion.traceSet i := by
  obtain ⟨hv, q, hq, ht⟩ := S.newFaces.childAdj_inl_inr.1 h
  obtain ⟨hv', q', hq', ht'⟩ := S.newFaces.childAdj_inl_inr.1 h'
  obtain rfl : q = q' := Sum.inr_injective (hq.symm.trans hq')
  refine ⟨q, hq, fun i hi => hne ?_⟩
  obtain ⟨y, -, hy, e⟩ := S.region.touches_of_mem_trace (v := S.label) (hΔ i) hi ht
  obtain ⟨y', -, hy', e'⟩ := S.region.touches_of_mem_trace (v := S.label) (hΔ i) hi ht'
  obtain rfl : y = y' := congrArg (fun x => x.1.1.1)
    (fineBoundary_injective S.region.fineRegion.isBoundary (hy.symm.trans hy'))
  exact Subtype.ext (Prod.ext (hv.trans hv'.symm) (Sum.inl_injective (e.trans e'.symm)))

/-- **The corners of a chosen edge span no marked edge**, if each finest triangle has a chosen
edge off the marked ones. -/
theorem not_isMarkedEdge_of_chosen
    (hfree : ∀ t ∈ S.region.fineRegion.faces, t.card = 3 →
      ∃ (p q : S.region.Face) (a c : S.region.fineRegion.Vert), s(p, q) ∈ S.ideal ∧
        p.1 = .inner t a ∧ q.1 = .inner t c ∧ a ≠ c ∧ ¬ S.region.IsMarkedEdge {a, c})
    {a a' : S.region.Face} {t : Finset S.region.fineRegion.Vert}
    {x x' : S.region.fineRegion.Vert} (hE : s(a, a') ∈ S.ideal) (ha : a.1 = .inner t x)
    (ha' : a'.1 = .inner t x') (hxx : x ≠ x') : ¬ S.region.IsMarkedEdge {x, x'} := by
  have hav : Node.IsValid S.region.fineRegion.faces (.inner t x) := ha ▸ a.2
  have hav' : Node.IsValid S.region.fineRegion.faces (.inner t x') := ha' ▸ a'.2
  obtain ⟨ht, h3, hxt⟩ := hav
  obtain ⟨p, q', c, d, hE', hp, hq', hcd, hun⟩ := hfree t ht h3
  suffices e : ({x, x'} : Finset S.region.fineRegion.Vert) = {c, d} by rwa [e]
  have hc : c ∈ t := (hp ▸ p.2 : Node.IsValid S.region.fineRegion.faces (.inner t c)).2.2
  have hd : d ∈ t := (hq' ▸ q'.2 : Node.IsValid S.region.fineRegion.faces (.inner t d)).2.2
  have common : c = x ∨ c = x' ∨ d = x ∨ d = x' := by
    by_contra! hn
    have hsub : ({x, x', c, d} : Finset S.region.fineRegion.Vert) ⊆ t := by
      simp [Finset.insert_subset_iff, hxt, hav'.2.2, hc, hd]
    have := Finset.card_le_card hsub
    rw [h3, Finset.card_eq_four.2 ⟨x, x', c, d, hxx, hn.1.symm, hn.2.2.1.symm, hn.2.1.symm,
      hn.2.2.2.symm, hcd, rfl⟩] at this
    omega
  have eq : ∀ {u v : S.region.Face} {z}, u.1 = .inner t z → v.1 = .inner t z → u = v :=
    fun hu hv => Subtype.ext (hu.trans hv.symm)
  have val : ∀ {u v : S.region.Face} {z z'}, u = v → u.1 = .inner t z → v.1 = .inner t z' →
      z = z' := fun e hu hv => (Node.inner.inj (hu.symm.trans (e ▸ hv))).2
  rcases common with rfl | rfl | rfl | rfl
  · rw [val (S.sparse.2 _ _ _ hE ((eq hp ha) ▸ hE')) ha' hq']
  · rw [val (S.sparse.2 _ _ _ (Sym2.eq_swap ▸ hE) ((eq hp ha') ▸ hE')) ha hq', Finset.pair_comm]
  · rw [val (S.sparse.2 _ _ _ hE ((eq hq' ha) ▸ (Sym2.eq_swap ▸ hE'))) ha' hp, Finset.pair_comm]
  · rw [val (S.sparse.2 _ _ _ (Sym2.eq_swap ▸ hE) ((eq hq' ha') ▸ (Sym2.eq_swap ▸ hE'))) ha hp]

end CutRegion

end Manifold3.Pattern

end
