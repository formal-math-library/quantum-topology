/-
The word of a sweep whose events lie on a link is a numbered diagram of the link.
-/
import Canon.Trisection.Proofs.Evaluation.SweepNumbered

/-!
# Numbered diagrams from sweeps

A sweep knows only the order of the events along the curves and the way in which they are met from
below.  When its events are points of a link, which leads from one to the next, and its crossings
are the double points of the projection, the word of the sweep is a diagram of the link with the
framing of the plane, and its strands are labelled by the numbers of the components.  The places at
which the events are drawn for the sweep do not matter.

## Main results

* `Canon.BeadCalculus.Sweep.Steps.isNumberedDiagram`: the word is a numbered diagram.
-/

namespace Canon.BeadCalculus.Sweep

open Finset SlicedTangle

variable {M : Link} {N : Fin M.numComponents → ℕ} {C : Type} [Fintype C] [DecidableEq C]
  {P : Picture N C} {w : List (Slice (Fin M.numComponents) (NoCoupon (Fin M.numComponents)))}
  {mid pt : Ev N → EuclideanSpace ℝ (Fin 3)}

/-- **The word of a sweep is a numbered diagram.**  Let `mid e` be a point of the link `M` on the
edge after the event `e` and `pt e` the point of the event.  If the link leads from `mid e` through
the next event to the next edge, and the crossings of the picture are the double points of the
projection, then the word is a numbered diagram of `M` with the framing of the plane. -/
theorem Steps.isNumberedDiagram (h : Steps P w [] univ univ)
    (himm : ∀ i t, deriv (M.shadow i) t ≠ 0) (hN : ∀ i, 0 < N i)
    (hmid : ∀ e, M.IsSimplePoint (mid e)) (hinj : Function.Injective mid)
    (hlead0 : ∀ e, P.kind (succEv e) = none → M.Leads (mid e) (mid (succEv e)))
    (hlead1 : ∀ e, P.kind (succEv e) ≠ none →
      M.Leads (mid e) (pt (succEv e)) ∧ M.Leads (pt (succEv e)) (mid (succEv e)))
    (hpt : ∀ e, ∃ u, M.curve e.1 u = pt e)
    (hX : ∀ p q c, P.kind p = some (c, P.leftOver c) → P.kind q = some (c, !P.leftOver c) →
      groundPoint (pt p) = groundPoint (pt q) ∧
      (if P.leftOver c then pt q 2 < pt p 2 else pt p 2 < pt q 2) ∧
      M.TurnsLeft (P.up p) (P.up q) (pt p) (pt q))
    (hsep : ∀ p q c c' o o', P.kind p = some (c, o) → P.kind q = some (c', o') →
      groundPoint (pt p) = groundPoint (pt q) → c = c')
    (hcover : ∀ i u, M.IsDoublePoint (i, u) → ∃ e, P.kind e ≠ none ∧ M.curve i u = pt e) :
    IsNumberedDiagram (F := M.blackboard himm) ⟨w, h.isPath⟩ := by
  obtain ⟨ps, hT, hlab, hnd, hfrom, hto⟩ :=
    HandleCalculus.exists_traced_labels h hmid hinj hlead0 hlead1 hX
  obtain ⟨hgen, strand, hV, hpts⟩ := Traced.exists_isProjectionVia
    (⟨w, h.isPath⟩ : SlicedTangle (Fin M.numComponents) (NoCoupon (Fin M.numComponents)) [] [])
    hT himm
    (by
      rw [List.map_map]
      refine (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)).2 fun x hx y hy hxy => ?_
      have := hsep _ _ _ _ _ _ (hfrom x hx).2 (hfrom y hy).2 hxy
      exact List.inj_on_of_nodup_map hnd hx hy this)
    (fun i u hd => by
      obtain ⟨e, hk, he⟩ := hcover i u hd
      obtain ⟨x, hx, hx'⟩ := hto e (mem_univ _) hk
      refine ⟨_, List.mem_map_of_mem hx, ?_⟩
      rcases hx' with rfl | rfl
      · exact .inl he
      · exact .inr he)
    (.inr (h.numComponents_eq hN))
  refine ⟨M, hgen, strand, Equiv.refl _, hV, SpatialFramedLink.isIsotopicVia_refl _, fun c => ?_,
    fun i => ?_⟩
  · have hlen := length_crossingLabels
      (⟨w, h.isPath⟩ : SlicedTangle (Fin M.numComponents) (NoCoupon (Fin M.numComponents)) [] [])
    simp only [SlicedTangle.crossingLabels, hlab, List.length_map] at hlen
    have hc : c.1 < ps.length := lt_of_lt_of_eq c.2 hlen.symm
    have hval : ∀ b, (strand (c, b)).1 = if b then (ps[c.1]).1.1.1 else (ps[c.1]).1.2.1 := by
      intro b
      have hp := hpts c b
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc] at hp
      obtain ⟨u, hu⟩ := hpt (ps[c.1]).1.1
      obtain ⟨u', hu'⟩ := hpt (ps[c.1]).1.2
      cases b
      · exact (M.eq_imp _ _ _ _ (hp.trans hu'.symm)).1
      · exact (M.eq_imp _ _ _ _ (hp.trans hu.symm)).1
    show (w.filterMap Slice.crossingLabels)[c.1]? =
      some ((strand (c, true)).1, (strand (c, false)).1)
    rw [hlab, List.getElem?_map, List.getElem?_eq_getElem hc, hval true, hval false]
    rfl
  · obtain ⟨x, hx, a, ha, ha'⟩ := h.exists_colour (p := ⟨i, ⟨0, hN i⟩⟩) (mem_univ _)
    exact ⟨x, hx, a, ha, ha'⟩

end Canon.BeadCalculus.Sweep
