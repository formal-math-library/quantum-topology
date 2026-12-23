import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Agrees
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingGeneric
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.GluedLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.TangleCut
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Closing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InsertionExists

/-!
# Filling a closing with another tangle diagram

A drawn link with the picture of a closing outside a disc and a tangle diagram over that disc
fills the closing with that diagram.

## Main results

* `Canon.DrawnTangle.Closing.nonempty_filled`: a drawn link with the picture of a closing and a
  tangle diagram over the disc fills it;
* `Canon.DrawnTangle.Closing.Filled.nonempty_of_agreesOn`: a drawn link that agrees with a
  filling outside the disc fills the closing;
* `Canon.DrawnTangle.Closing.Filled.exists_filled`: every tangle diagram with the same ends fills
  it.
-/

noncomputable section

open Set

namespace Canon.DrawnTangle.Closing

variable {b : ℕ} {O : Closing b} {W W' : DrawnTangle b}

/-- A drawn link with the picture of the closing outside the disc and the tangle diagram over it
is a filling. -/
theorem nonempty_filled {X : DrawnDiagram} (hW : W.IsOver X.link O.center O.radius)
    (hR : 0 < O.bigRadius)
    (hdisc : ∀ i s, X.link.shadow i s ∈ openRoundDisc O.bigCenter O.bigRadius)
    (hpiece : X.link.IsPiece ⟨O.bigCenter, O.bigRadius,
        Fin.cons (.disc O.center O.radius) fun x => .crossing (O.outside x)⟩
      (Fin.cases W.rim O.outsideEnds) X.asTangle.rim O.arcCircle O.arcs.arc)
    (houter : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc O.center O.radius →
      (x ∈ X.link.image ↔ x ∈ O.outerImage)) :
    Nonempty (O.Filled W X) := by
  have hbig : X.asTangle.IsOver X.link O.bigCenter O.bigRadius := X.isOver_asTangle hR hdisc
  obtain ⟨K, hK, hcircle⟩ := Link.IsTangleIn.exists_cut (T := W.pieces O.positive)
    (R := ⟨O.bigCenter, O.bigRadius,
      Fin.cons (.disc O.center O.radius) fun x => .crossing (O.outside x)⟩)
    (point := Fin.cases W.point fun x _ => O.outside x)
    (ends := Fin.cases W.ends fun x _ => O.outsideEnds x)
    (circle' := Fin.cases W.circle fun _ a => Fin.elim0 a)
    hbig.isTangleIn hpiece (W.isPlanar_pieces O.positive) fun i => by
      refine Fin.cases ?_ (fun x => ?_) i
      · exact hW.isTangleIn.isFilling
      · exact (show X.link.IsSlotList (O.outside x) (O.outsideEnds x) from
          hpiece.isHoleList x.succ).exists_isFilling
  exact ⟨⟨hW, hbig, hpiece, K, fun x => hK 0 x, fun i x => hK i.succ x, hcircle, hdisc, houter⟩⟩

namespace Filled

/-- A drawn link that agrees with a filling outside the disc fills the closing. -/
theorem nonempty_of_agreesOn {X Y : DrawnDiagram} (P : O.Filled W X)
    (hag : X.link.AgreesOn Y.link (openRoundDisc O.center O.radius)ᶜ)
    (hW' : W'.IsOver Y.link O.center O.radius) (hrim : W'.rim = W.rim) :
    Nonempty (O.Filled W' Y) := by
  refine nonempty_filled hW' P.isPiece.proper.radius_pos
    (hag.shadow_mem (P.isPiece.proper.subset 0) P.shadow_mem) ?_
    fun x hx => (hag.mem_iff x hx).trans (P.outer_iff x hx)
  rw [hrim, show Y.asTangle.rim = X.asTangle.rim from funext fun o => o.elim0]
  exact hag.isPiece P.isPiece fun Q _ hout => hout 0 O.center O.radius rfl

/-- A tangle diagram over the disc of a link that agrees near the rim with a filling of the closing
fills it too, in a link that agrees with the first over the disc and with the filling outside a
smaller one. -/
theorem exists_filled {X Y₀ : DrawnDiagram} (P : O.Filled W X)
    (hW' : W'.IsOver Y₀.link O.center O.radius) (hrim : W'.rim = W.rim) {a : ℝ}
    (ha : a ∈ Ioo 0 O.radius)
    (hann : X.link.AgreesOn Y₀.link
      (roundDisc O.center O.radius \ openRoundDisc O.center a)) :
    ∃ Y : DrawnDiagram, Nonempty (O.Filled W' Y) ∧
      Y₀.link.AgreesOn Y.link (roundDisc O.center O.radius) ∧
      X.link.AgreesOn Y.link (openRoundDisc O.center a)ᶜ := by
  set c := O.center
  set r := O.radius
  have har : a ^ 2 < r ^ 2 := pow_lt_pow_left₀ ha.2 ha.1.le two_ne_zero
  have hU : IsOpen (openRoundDisc c r) := isOpen_lt (by fun_prop) continuous_const
  have hV : IsOpen (roundDisc c a)ᶜ :=
    (isClosed_le (by fun_prop) continuous_const).isOpen_compl
  have hcover : openRoundDisc c r ∪ (roundDisc c a)ᶜ = univ := by
    refine eq_univ_of_forall fun Q => ?_
    by_cases hQ : Q ∈ roundDisc c a
    · exact .inl (show _ < r ^ 2 from lt_of_le_of_lt hQ har)
    · exact .inr hQ
  have hov : Y₀.link.AgreesOn X.link (openRoundDisc c r ∩ (roundDisc c a)ᶜ) :=
    hann.symm.mono fun Q hQ => ⟨le_of_lt (α := ℝ) hQ.1, fun h => hQ.2 (le_of_lt (α := ℝ) h)⟩
  obtain ⟨M, hMU, hMV⟩ := hov.exists_glue hU hV hcover
  have hgen : M.IsGeneric := Link.IsGeneric.of_agreesOn fun Q => by
    rcases (hcover ▸ mem_univ Q : Q ∈ openRoundDisc c r ∪ (roundDisc c a)ᶜ) with h | h
    exacts [⟨_, _, Y₀.drawing.generic, h, hMU⟩, ⟨_, _, X.drawing.generic, h, hMV⟩]
  have hin : Y₀.link.AgreesOn M (roundDisc c r) := by
    have hrimset : Y₀.link.AgreesOn M (roundDisc c r \ openRoundDisc c r) :=
      (hann.symm.mono fun Q hQ => ⟨hQ.1, fun h => hQ.2
        (lt_trans (show _ < a ^ 2 from h) har)⟩).trans
        (hMV.mono fun Q hQ h => hQ.2 (lt_of_le_of_lt (show _ ≤ a ^ 2 from h) har))
    exact (hMU.union hrimset).mono fun Q hQ => by
      by_cases h : Q ∈ openRoundDisc c r
      exacts [.inl h, .inr ⟨hQ, h⟩]
  have hout : X.link.AgreesOn M (openRoundDisc c a)ᶜ := by
    have hcirc : X.link.AgreesOn M (roundDisc c a \ openRoundDisc c a) :=
      (hann.mono fun Q hQ => ⟨(show _ ≤ r ^ 2 from le_trans hQ.1 har.le), hQ.2⟩).trans
        (hMU.mono fun Q hQ => show _ < r ^ 2 from lt_of_le_of_lt hQ.1 har)
    exact (hMV.union hcirc).mono fun Q hQ => by
      by_cases h : Q ∈ roundDisc c a
      exacts [.inr ⟨h, hQ⟩, .inl h]
  obtain ⟨D, hD⟩ := hgen.exists_isProjectionOf
  let Y : DrawnDiagram := ⟨M, D, hD.nonempty_drawing.some⟩
  have hover : W'.IsOver Y.link c r := hW'.of_agreesOn hin
  refine ⟨Y, P.nonempty_of_agreesOn ?_ hover hrim, hin, hout⟩
  exact hout.mono fun Q hQ h => hQ (lt_trans (show _ < a ^ 2 from h) har)

end Filled

end Canon.DrawnTangle.Closing

end
