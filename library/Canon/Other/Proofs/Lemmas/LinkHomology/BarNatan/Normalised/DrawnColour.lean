import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary
import Canon.Other.Proofs.Lemmas.Knot.WindingParity.EndColour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.OrientedColour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.GeometricColour

/-!
# The winding colour of a drawn diagram

Colour each slot and free circle of a drawn diagram by the parity of the total winding of the
shadow just to the left of the oriented link there. This is the canonical colouring at the
oriented resolution, and it is read from the colours of ends and circles, so changes of drawing
keep it.

## Main definitions

* `Canon.LinkHomology.windingColour`.

## Main results

* `Canon.LinkHomology.isCanonicalColour_windingColour`;
* `Canon.LinkHomology.isKeptByRedrawing_windingColour`.
-/

noncomputable section

open Set Sum

namespace Canon

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L)

/-- Two strands at a crossing are no one parameter. -/
private lemma not_sameParam_strand (c : Fin D.numCrossings) (b : Bool) :
    ¬SameParam (V.strand (c, b)) (V.strand (c, !b)) := fun h => by
  have := V.injective (L.eq_of_sameParam_of_mem (V.strand_mem _) (V.strand_mem _) h)
  simp at this

/-- Drawings of one link with other parameters have the same ends at a common crossing. -/
lemma slotEnd_eq_of_crossingPoint_eq {D' : LinkDiagram} {L' : Link} (V' : D'.Drawing L')
    {e : Fin L.numComponents ≃ Fin L'.numComponents} {g : Fin L.numComponents → CircleReparam}
    (H : ∀ i u, L.curve i u = L'.curve (e i) ((g i).toFun u)) {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} (hP : V'.crossingPoint c' = V.crossingPoint c)
    (hpos : D'.isPositive c' = D.isPositive c) (s : Fin 4) : V'.slotEnd c' s = V.slotEnd c s := by
  have key : ∀ b, ∃ b', L'.curve (V'.strand (c', b')).1 (V'.strand (c', b')).2 =
      L.curve (V.strand (c, b)).1 (V.strand (c, b)).2 := fun b => by
    obtain ⟨b', hb, n, hn⟩ := V'.exists_strand_of_shadow_eq
      (i := e (V.strand (c, b)).1) (s := (g _).toFun (V.strand (c, b)).2)
      (by simpa only [Link.shadow, H] using (V.shadow_strand c b).trans hP.symm)
    exact ⟨b', by rw [H (V.strand (c, b)).1, hn, ← hb, L'.curve_add_int]⟩
  obtain ⟨b₁, h₁⟩ := key true
  obtain ⟨b₀, h₀⟩ := key false
  have hz := V.higher c
  rw [← h₁, ← h₀] at hz
  have hb : b₁ = true ∧ b₀ = false := by
    cases b₁ <;> cases b₀ <;> simp only [lt_irrefl, and_true] at hz ⊢
    exact absurd (V'.higher c') hz.not_gt
  rw [hb.1] at h₁
  rw [hb.2] at h₀
  refine Prod.ext ?_ ?_
  · have hu : isUpper (c', s) = isUpper (c, s) := rfl
    simp only [slotEnd, hu]
    cases isUpper (c, s)
    exacts [h₀, h₁]
  · simp [slotEnd, LinkDiagram.isOutgoing, hpos]

end LinkDiagram.Drawing

namespace LinkHomology

open VirtualTangleDiagram (ofLinkDiagram)

/-- The parity of the winding just to the left of the oriented link at each slot and free
circle. -/
def windingColour (X : DrawnDiagram) : PointColouring X.diagram :=
  Sum.elim (fun x => X.link.endColour (X.drawing.slotEnd x.1 x.2))
    fun k => X.link.circleColour (X.drawing.circleSet k)

/-- The colours of ends and circles are kept between crossings. -/
theorem isEndColouring_endColour (X : DrawnDiagram) :
    X.link.IsEndColouring X.link.endColour X.link.circleColour where
  gap _ _ _ hδ h := Link.endColour_eq_of_gap X.drawing.generic hδ h
  through _ _ h := Link.endColour_through X.drawing.generic h
  circle _ s b h := Link.endColour_eq_circleColour X.drawing.generic h s b

/-- An edge has one colour. -/
theorem windingColour_edge (X : DrawnDiagram) (x : Fin X.diagram.numCrossings × Fin 4) :
    windingColour X (inl (X.diagram.edge x)) = windingColour X (inl x) := by
  have key : ∀ c b, windingColour X (inl (X.diagram.edge (c, X.diagram.outSlot c b))) =
      windingColour X (inl (c, X.diagram.outSlot c b)) := fun c b => by
    obtain ⟨c', b', he, hcomp, δ, hδ, -, ⟨m, hm⟩, hgap⟩ := X.drawing.next c b
    rw [he]
    have h := Link.endColour_eq_of_gap X.drawing.generic hδ hgap
    rw [hm, X.link.curve_add_int] at h
    conv at h => rhs; rw [← hcomp]
    show X.link.endColour _ = X.link.endColour _
    simp only [LinkDiagram.Drawing.slotEnd, LinkDiagram.isUpper_inSlot,
      LinkDiagram.isUpper_outSlot, LinkDiagram.isOutgoing_inSlot, LinkDiagram.isOutgoing_outSlot]
    exact h.symm
  cases hx : X.diagram.isOutgoing x
  · have hy : X.diagram.isOutgoing (X.diagram.edge x) = true := by
      rw [X.diagram.isOutgoing_edge, hx]; rfl
    obtain ⟨a, b, ha⟩ : ∃ a b, X.diagram.edge x = (a, X.diagram.outSlot a b) :=
      ⟨_, _, LinkDiagram.eq_outSlot_of_isOutgoing hy⟩
    have h := key a b
    rw [← ha, X.diagram.edge_edge] at h
    exact h.symm
  · rw [LinkDiagram.eq_outSlot_of_isOutgoing hx]
    exact key _ _

/-- At a crossing the end after a strand and the end before the other have one colour, and the
two ends of each strand differ. -/
private lemma exists_colour_crossing (X : DrawnDiagram) (c : Fin X.diagram.numCrossings) :
    ∃ v, ∀ b fl, X.link.endColour
      (X.link.curve (X.drawing.strand (c, b)).1 (X.drawing.strand (c, b)).2, fl) =
        ((b == fl) ^^ v) := by
  have hne : ¬SameParam ((X.drawing.strand (c, true)).1, (X.drawing.strand (c, true)).2)
      ((X.drawing.strand (c, false)).1, (X.drawing.strand (c, false)).2) :=
    X.drawing.not_sameParam_strand c true
  obtain ⟨v, h₁, h₂, h₃, h₄⟩ :=
    Link.exists_endColour_crossing X.drawing.generic hne (X.drawing.meets c)
  refine ⟨v, ?_⟩
  rintro (_ | _) (_ | _)
  exacts [h₄.trans (by simp), h₂.trans (by simp), h₁.trans (by simp), h₃.trans (by simp)]

/-- **The winding colour is canonical at the oriented resolution.** -/
theorem isCanonicalColour_windingColour (X : DrawnDiagram) :
    IsCanonicalColour X.diagram (ofLinkDiagram X.diagram).orientedLayer.1 (windingColour X) where
  edge := windingColour_edge X
  smoothPartner := by
    rintro ⟨c, s⟩
    obtain ⟨v, hv⟩ := exists_colour_crossing X c
    have key : ∀ (q : Prop) [Decidable q], (q ↔ X.diagram.isPositive c = false) →
        windingColour X (inl (c, if q then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s)) =
          windingColour X (inl (c, s)) := fun q _ hq => by
      simp only [windingColour, LinkDiagram.Drawing.slotEnd, Sum.elim_inl, LinkDiagram.isUpper,
        LinkDiagram.isOutgoing, hv]
      cases hp : X.diagram.isPositive c
      · rw [if_pos (hq.2 hp)]
        fin_cases s <;> simp
      · rw [if_neg fun h => Bool.false_ne_true ((hq.1 h).symm.trans hp)]
        fin_cases s <;> simp
    exact key (c ∈ Finset.univ.filter fun c => X.diagram.isPositive c = false)
      (Finset.mem_filter_univ c)
  ne c := by
    obtain ⟨v, hv⟩ := exists_colour_crossing X c
    simp [windingColour, LinkDiagram.Drawing.slotEnd, LinkDiagram.isUpper,
      LinkDiagram.isOutgoing, hv]

/-- **Changes of drawing keep the winding colour.** -/
theorem isKeptByRedrawing_windingColour : LinkCobordism.IsKeptByRedrawing windingColour := by
  intro X Y M hM p
  obtain ⟨e, g, H⟩ := hM.exists_reparam
  rcases p with ⟨c, s⟩ | k
  · show Y.link.endColour (Y.drawing.slotEnd (M.crossing c) s) =
      X.link.endColour (X.drawing.slotEnd c s)
    rw [X.drawing.slotEnd_eq_of_crossingPoint_eq Y.drawing H (hM.crossingPoint_eq c)
      (M.isPositive_eq c) s]
    exact (Link.endColour_reparam H Y.drawing.generic _ _ _).symm
  · show Y.link.circleColour (Y.drawing.circleSet (M.circle k)) =
      X.link.circleColour (X.drawing.circleSet k)
    obtain ⟨t, ht⟩ : X.link.curve (X.drawing.freeCircle k).1 0 ∈
        range (Y.link.curve (Y.drawing.freeCircle (M.circle k)).1) := by
      rw [show range (Y.link.curve (Y.drawing.freeCircle (M.circle k)).1) =
        range (X.link.curve (X.drawing.freeCircle k).1) from hM.circleSet_eq k]
      exact mem_range_self 0
    rw [LinkDiagram.Drawing.circleSet, LinkDiagram.Drawing.circleSet,
      ← Link.endColour_eq_circleColour Y.drawing.generic
        (Y.drawing.not_isDoublePoint_free _) t true,
      ← Link.endColour_eq_circleColour X.drawing.generic
        (X.drawing.not_isDoublePoint_free _) 0 true, ht]
    exact (Link.endColour_reparam H Y.drawing.generic _ _ _).symm

end LinkHomology

end Canon

end
