/-
The vertices of a side of a fan, and a disc side of a fan carried back.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanSideDisc

/-!
# Vertices of a side of a fan

The vertices inside a colour of a fan and inside the colour carried back differ by the chosen
ends of each colour, as the gaps at their corners do, so a disc side stays one.

## Main results

* `PatternedComplex.IsFanEnds.isDiscSide_fanColour`: a disc side stays one.
* `PatternedComplex.IsFanEnds.fanColour_of_level_eq_zero`, `gapSetoid_zero_iff_of_level`: away
  from the fan the colours and segments stay.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function

namespace PatternedComplex

variable {C : PatternedComplex} {U : Finset (Fin C.size)}

namespace IsFanEnds

variable (h : IsFanEnds U) (Q : C.Pattern)
include h

variable {colT : Place (h.fan Q).count → Bool}

omit h in
/-- The vertices of a colour: those out of the fan and one for each chosen end with points. -/
theorem card_vertices_level (h : IsFanEnds U) {P : C.Pattern} {col : Place P.count → Bool}
    (hcol : P.IsColouring col) (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake) :
    P.innerVertices col +
        Nat.card {u // ((C.kind u = .lake ∧ u ∈ U) ∧ col ⟨u, 0⟩ = true) ∧ Q.count u = 0} =
      Nat.card (Quotient (C.vertexSetoid.comap (Subtype.val :
          {d // (C.kind d = .lake ∧ col ⟨d, 0⟩ = true) ∧ fanLevel U Q.count d = 0} → _))) +
        Nat.card {u // (C.kind u = .lake ∧ u ∈ U) ∧ col ⟨u, 0⟩ = true} := by
  rw [Pattern.innerVertices, card_quotient_comap_split C.vertexSetoid _
    (fun d => fanLevel U Q.count d = 0) (fun d => fanLevel U Q.count d ≠ 0) (fun _ _ => Iff.rfl)
    (fun d e _ _ hde hd => (h.fanLevel_congr Q hde).symm.trans hd),
    card_subtype_split (fun u => (C.kind u = .lake ∧ u ∈ U) ∧ col ⟨u, 0⟩ = true)
      fun u => Q.count u = 0]
  suffices Nat.card {u // ((C.kind u = .lake ∧ u ∈ U) ∧ col ⟨u, 0⟩ = true) ∧ Q.count u ≠ 0} =
      Nat.card (Quotient (C.vertexSetoid.comap (Subtype.val :
        {d // (C.kind d = .lake ∧ col ⟨d, 0⟩ = true) ∧ fanLevel U Q.count d ≠ 0} → _))) by
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl this.symm) rfl).trans ?_
    exact (Nat.add_assoc _ _ _).trans (congrArg _ (Nat.add_comm _ _))
  refine Nat.card_eq_of_bijective (fun u => Quotient.mk _ ⟨u.1, ⟨u.2.1.1.1, u.2.1.2⟩, by
    rw [(h.fanLevel_mem Q u.2.1.1.2).1]; exact u.2.2⟩) ⟨fun u w e => ?_, fun q => ?_⟩
  · have e' : C.vertexSetoid u.1 w.1 := (Quotient.exact e :)
    exact Subtype.ext ((h.fanLake_eq u.2.1.1.2 u.2.1.1.1 (Setoid.refl' _ _)).symm.trans
      (h.fanLake_eq w.2.1.1.2 w.2.1.1.1 e'))
  · induction q using Quotient.inductionOn with
    | _ d =>
      obtain ⟨d, ⟨hk, hcd⟩, hd⟩ := d
      obtain ⟨hu, huk, huv, hun⟩ := h.fanLake_spec Q hlake hd
      exact ⟨⟨fanLake U d, ⟨⟨huk, hu⟩,
        (apply_zero_congr hcol hsep hreg hk huk huv).trans hcd⟩, hun.trans_ne hd⟩,
        Quotient.sound (Setoid.symm' C.vertexSetoid huv)⟩

/-- Out of the fan a vertex keeps its colour. -/
theorem fanColour_zero_of_level (hc : (h.fan Q).IsColouring colT) {d : Fin C.size}
    (hd : C.kind d = .lake) (hl : fanLevel U Q.count d = 0) :
    h.fanColour Q colT ⟨d, 0⟩ = colT ⟨d, 0⟩ := by
  refine eq_of_toNat_mod_two ((h.toNat_fanColour_mod_two Q hc hd 0).trans ?_)
  rw [hl]
  rfl

/-- **The vertices of a side**: those out of the fan and the chosen ends of that colour. -/
theorem innerVertices_fan (hc : (h.fan Q).IsColouring colT) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices)
    (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake) :
    (h.fan Q).innerVertices colT +
        Nat.card {d // (C.kind d = .lake ∧ d ∈ U) ∧ h.fanColour Q colT ⟨d, 0⟩ = true} =
      Q.innerVertices (h.fanColour Q colT) +
        Nat.card {d // (C.kind d = .lake ∧ d ∈ U) ∧ colT ⟨d, 0⟩ = true} := by
  have eT := h.card_vertices_level Q hc hsep hreg hlake
  have eQ := h.card_vertices_level Q (h.isColouring_fanColour Q hc) hsep hreg hlake
  have hzero : Nat.card {u // ((C.kind u = .lake ∧ u ∈ U) ∧
      h.fanColour Q colT ⟨u, 0⟩ = true) ∧ Q.count u = 0} =
      Nat.card {u // ((C.kind u = .lake ∧ u ∈ U) ∧ colT ⟨u, 0⟩ = true) ∧ Q.count u = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun u => and_congr_left fun hu =>
      and_congr_right fun hk => by
        rw [h.fanColour_zero_of_level Q hc hk.1 ((h.fanLevel_mem Q hk.2).1.trans hu)])
  have hout : Nat.card (Quotient (C.vertexSetoid.comap (Subtype.val : {d //
      (C.kind d = .lake ∧ h.fanColour Q colT ⟨d, 0⟩ = true) ∧ fanLevel U Q.count d = 0} → _))) =
      Nat.card (Quotient (C.vertexSetoid.comap (Subtype.val : {d //
        (C.kind d = .lake ∧ colT ⟨d, 0⟩ = true) ∧ fanLevel U Q.count d = 0} → _))) :=
    Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun d => and_congr_left fun hd =>
      and_congr_right fun hk => by rw [h.fanColour_zero_of_level Q hc hk hd]) fun _ _ => Iff.rfl)
  omega

/-- **A disc side of a fan gives a disc side of the surface.** -/
theorem isDiscSide_fanColour (hc : (h.fan Q).IsColouring colT) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices) (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake)
    (hside : (h.fan Q).IsDiscSide colT) : Q.IsDiscSide (h.fanColour Q colT) := by
  rw [Pattern.isDiscSide_iff] at hside ⊢
  refine ⟨Pattern.sideJoined_of_map hc hside.1
    (fun y => ⟨h.unfanGap Q y.1, h.mem_side_unfanGap Q hc hsep hreg hlake y.2⟩)
    (fun y z e => Relation.EqvGen.rel _ _ (Or.inl ?_))
    (fun y => Relation.EqvGen.rel _ _ (Or.inr (h.faceSetoid_unfanGap_congr Q y.2.1
      (Relation.EqvGen.rel _ _ (Pattern.val_sidePerm hc y)))))
    fun x => ⟨⟨h.fanGap Q x.1, h.mem_side_fanGap Q hc x.2⟩,
      Relation.EqvGen.rel _ _ (Or.inr (h.faceSetoid_unfanGap_fanGap Q x.2.1))⟩, ?_⟩
  · have := h.gapSetoid_unfanGap_mateGap Q hsep hlake (y := y.1) y.2.1
    rwa [← e] at this
  · have := hside.2
    have := h.card_faces_fan Q hc hsep hreg hlake
    have := h.card_sideGaps_fan Q hc hsep hreg hlake
    have := h.innerVertices_fan Q hc hsep hreg hlake
    have := Pattern.two_mul_card_segments hc hsep
    have := Pattern.two_mul_card_segments (h.isColouring_fanColour Q hc) hsep
    simp only [Pattern.sideEuler] at *
    omega

/-- Away from the fan the colour of an edge without points stays. -/
theorem fanColour_of_level_eq_zero {d : Fin C.size} (hfree : ¬ IsFanLost U d)
    (hl : fanLevel U Q.count d = 0) (colT : Place (h.fan Q).count → Bool) :
    h.fanColour Q colT ⟨d, 0⟩ = colT ⟨d, 0⟩ :=
  h.fanColour_of_free Q hfree (by simp [hl])

/-- Away from the fan an edge without points has the same segments. -/
theorem gapSetoid_zero_iff_of_level {d e : Fin C.size} (hd : C.kind d ≠ .glued)
    (he : C.kind e ≠ .glued) (hfree : ¬ IsFanLost U d) (hl : fanLevel U Q.count d = 0)
    (hl' : fanLevel U Q.count (C.flip d) = 0) (h0 : Q.count d = 0) :
    (h.fan Q).gapSetoid ⟨d, 0⟩ ⟨e, 0⟩ ↔ Q.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩ := by
  rw [(h.fan Q).gapSetoid_iff_mateGap (x := ⟨d, 0⟩) hd he,
    Q.gapSetoid_iff_mateGap (x := ⟨d, 0⟩) hd he]
  have hz : (h.fan Q).count d = 0 := by
    show fanCount U Q.count d = 0
    rw [fanCount_of_free Q hfree]
    omega
  have hiff : ∀ {P : C.Pattern}, P.count d = 0 → ((⟨e, 0⟩ : Place P.count) = ⟨d, 0⟩ ∨
      (⟨e, 0⟩ : Place P.count) = P.mateGap ⟨d, 0⟩ ↔ e = d ∨ e = C.boundaryMate d) := fun {P} hP =>
    ⟨Or.imp (congrArg Sigma.fst) (congrArg Sigma.fst),
      Or.imp (fun ed => by rw [ed]) fun em => Place.ext_val em (by
        rw [Pattern.val_mateGap]
        simp [hP])⟩
  rw [hiff hz, hiff h0]

end IsFanEnds

end PatternedComplex

end NormalSurfaces.Knottedness
