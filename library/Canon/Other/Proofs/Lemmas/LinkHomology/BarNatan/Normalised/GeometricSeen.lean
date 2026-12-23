import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CutSupport
import Canon.Other.Proofs.Lemmas.Knot.WindingParity.OutsideMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnColourMotion
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.HeldColour

/-!
# Colours of ends seen outside a disc

A drawn diagram cut along an outer picture is cut by places. So colourings read from colours of
ends are seen outside a disc when links that agree outside the open disc give one colour to the
ends whose strands stay outside. The winding colour is such a colouring.

## Main results

* `Canon.OuterPicture.Section.isCutBy`;
* `Canon.LinkCobordism.isSeenOutside_of_isEndColouring`;
* `Canon.LinkHomology.isSeenOutside_windingColour`.
-/

noncomputable section

open Set Function Sum Filter
open scoped Topology

namespace Canon

namespace OuterPicture.Section

variable {n : ℕ} {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ} {X : DrawnDiagram}

/-- A section of an outer picture is a cut by places. -/
theorem isCutBy (S : P.Section c r ρ X) :
    X.drawing.IsCutBy ⟨(0, 0), ρ, P.holes c r⟩ P.lists P.circle
      (fun i => (S.fits.parts S.filling i).point) (fun i => (S.fits.parts S.filling i).ends)
      (fun i => (S.fits.parts S.filling i).circle) S.cut.cut where
  isPiece := S.fits.isPiece
  isFilling i := (S.fits.parts S.filling i).isFilling
  crossingPoint_cut := S.cut.crossingPoint_cut
  circleSet_cut z := S.circle_cut ▸ S.cut.circle_cut z

end OuterPicture.Section

namespace LinkCobordism

open BarNatan LinkHomology VirtualTangleDiagram

/-- **Colours read from ends are seen outside discs** where links that agree outside a disc give
one colour to the ends whose strands stay outside. -/
theorem isSeenOutside_of_isEndColouring {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
    {S : ∀ X : DrawnDiagram, Finset (Fin X.diagram.numCrossings)}
    (hκ : ∀ X, IsColoured X.diagram (S X) (κ X)) (col : Link → PictureEnd → Bool)
    (circ : Link → Set (EuclideanSpace ℝ (Fin 3)) → Bool)
    (hcol : ∀ X : DrawnDiagram, X.link.IsEndColouring (col X.link) (circ X.link))
    (hslot : ∀ (X : DrawnDiagram) x s, κ X (inl (x, s)) = col X.link (X.drawing.slotEnd x s))
    (hcircle : ∀ (X : DrawnDiagram) q, κ X (inr q) = circ X.link (X.drawing.circleSet q))
    (hagree : ∀ {X X' : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ}, 0 < r →
      X.link.AgreesOn X'.link (openRoundDisc c r)ᶜ →
        ∀ i s fl, X.link.shadow i s ∉ openRoundDisc c r →
          (∀ᶠ a in 𝓝[>] (0 : ℝ),
            X.link.shadow i (if fl then s + a else s - a) ∉ roundDisc c r) →
          col X.link (X.link.curve i s, fl) = col X'.link (X.link.curve i s, fl)) :
    IsSeenOutside κ := by
  intro n P c r ρ X X' S₁ S₂ hag W s
  have h := S₁.fits
  have h' := S₂.fits
  have hend := hagree (h.isPiece.proper.hole_radius_pos 0 c r rfl) hag
  rw [(S₁.isCutBy.isSpotColour_cutColour (hcol X) (hslot X) (hcircle X)).colour_spotPoint
      S₁.isPlanar_tangle X.drawing.isPlanar_ofLinkDiagram (hκ X),
    (S₂.isCutBy.isSpotColour_cutColour (hcol X') (hslot X') (hcircle X')).colour_spotPoint
      S₂.isPlanar_tangle X'.drawing.isPlanar_ofLinkDiagram (hκ X')]
  -- an end off the closed disc runs outside on both sides
  have hfar : ∀ e : PictureEnd, (∃ i t, X.link.curve i t = e.1) →
      (((e.1 0, e.1 1) : ℝ × ℝ) ∉ roundDisc c r) → col X.link e = col X'.link e := by
    rintro ⟨_, b⟩ ⟨i, t, rfl⟩ ht
    refine hend i t b (fun hm => ht (le_of_lt (α := ℝ) hm)) ?_
    have hc : Continuous fun a : ℝ => X.link.shadow i (if b then t + a else t - a) := by
      have := (X.link.contDiff_shadow_infty i).continuous
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    exact (hc.continuousAt.eventually ((isClosed_le (by fun_prop)
      continuous_const).isOpen_compl.mem_nhds
      (show X.link.shadow i (if b then t + 0 else t - 0) ∉ roundDisc c r by
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero, sub_zero] <;>
          exact ht))).filter_mono nhdsWithin_le_nhds
  -- circles without crossings in both links
  have hcirc : ∀ C, (∃ i, C = range (X.link.curve i) ∧
        ∀ u, ¬ X.link.IsDoublePoint (i, u) ∧ X.link.shadow i u ∉ roundDisc c r) →
      (∃ j, C = range (X'.link.curve j) ∧ ∀ u, ¬ X'.link.IsDoublePoint (j, u)) →
      circ X.link C = circ X'.link C := by
    rintro _ ⟨i, rfl, hi⟩ ⟨j, hj, hj'⟩
    obtain ⟨t, ht⟩ : X.link.curve i 0 ∈ range (X'.link.curve j) := hj ▸ mem_range_self 0
    rw [← (hcol X).circle i 0 true fun u => (hi u).1, hfar _ ⟨i, 0, rfl⟩ (hi 0).2, ← ht,
      (hcol X').circle j t true hj', hj]
  have houter : ∀ j, Disjoint (P.place j).carrier (roundDisc c r) := h.place_disjoint
  have hlist : ∀ j, X.link.IsHoleList (P.place j) (P.ends j) := fun j => h.isPiece.isHoleList j.succ
  have hplace : ∀ j o, col X.link (P.ends j o) = col X'.link (P.ends j o) := fun j o =>
    hfar _ ((hlist j).exists_curve_eq o) (disjoint_left.1 (houter j) ((hlist j).shadow_mem o))
  rcases s with (⟨i, w, hi⟩ | (⟨i, o⟩ | o)) | f
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    have hf := h.isFilling j
    rcases w with (⟨x, t⟩ | o) | g
    · refine hfar (P.crossingEnds j x t) ?_
        (disjoint_left.1 (houter j) ((hf.shadow_mem_carrier (hlist j)).2.1 x t))
      rcases hf.refines with ⟨c', r', -, hp⟩ | ⟨hk, -⟩
      · exact (hp.isHoleList x).exists_curve_eq t
      · rw [hk.end_eq x t]
        exact (hlist j).exists_curve_eq _
    · exact hplace j o
    · show circ X.link (P.innerCircle j g) = circ X'.link (P.innerCircle j g)
      rcases hf.refines with ⟨c', r', hH, hp⟩ | ⟨-, h0⟩
      · rcases (h'.isFilling j).refines with ⟨c₂, r₂, -, hp'⟩ | ⟨-, h0⟩
        · obtain ⟨i, hi', hint⟩ := (hp.range_circle ▸ mem_range_self g :
            P.innerCircle j g ∈ _)
          obtain ⟨k, hk', hint'⟩ := (hp'.range_circle ▸ mem_range_self g :
            P.innerCircle j g ∈ _)
          refine hcirc _ ⟨i, hi', fun u => ⟨Link.not_isDoublePoint_of_forall fun l t ht =>
              (hp.simple i l u t (hint u) ht.symm).symm, disjoint_left.1 (houter j) ?_⟩⟩
            ⟨k, hk', fun u => Link.not_isDoublePoint_of_forall fun l t ht =>
              (hp'.simple k l u t (hint' u) ht.symm).symm⟩
          rw [hH]
          exact le_of_lt (α := ℝ) (hint u).1
        · exact (Fin.cast h0 g).elim0
      · exact (Fin.cast h0 g).elim0
  · show col X.link (P.lists i o) = col X'.link (P.lists i o)
    induction i using Fin.cases with
    | zero =>
      obtain ⟨i, u, hu, hout, hside⟩ := h.isRimList.exists_outward o
      have := hend i u (P.rim o).2 hout hside
      rwa [hu] at this
    | succ j => exact hplace j o
  · exact o.elim0
  · show circ X.link (P.circle f) = circ X'.link (P.circle f)
    obtain ⟨i, hi', hint⟩ := (h.isPiece.range_circle ▸ mem_range_self f : P.circle f ∈ _)
    obtain ⟨k, hk', hint'⟩ := (h'.isPiece.range_circle ▸ mem_range_self f : P.circle f ∈ _)
    exact hcirc _ ⟨i, hi', fun u => ⟨Link.not_isDoublePoint_of_forall fun l t ht =>
        (h.isPiece.simple i l u t (hint u) ht.symm).symm,
        fun ht => (hint u).2 (mem_iUnion.2 ⟨0, ht⟩)⟩⟩
      ⟨k, hk', fun u => Link.not_isDoublePoint_of_forall fun l t ht =>
        (h'.isPiece.simple k l u t (hint' u) ht.symm).symm⟩

end LinkCobordism

namespace LinkHomology

/-- **The winding colour is seen outside discs.** -/
theorem isSeenOutside_windingColour : LinkCobordism.IsSeenOutside windingColour :=
  LinkCobordism.isSeenOutside_of_isEndColouring
    (S := fun X => (VirtualTangleDiagram.ofLinkDiagram X.diagram).orientedLayer.1)
    (fun X => (isCanonicalColour_windingColour X).toIsColoured) Link.endColour Link.circleColour
    isEndColouring_endColour (fun _ _ _ => rfl) (fun _ _ => rfl)
    fun {X X' _ _} hr hag _ _ _ hout hside =>
      (hag.endColour_eq X.drawing.generic X'.drawing.generic hr.le hout hside).symm

end LinkHomology

end Canon

end
