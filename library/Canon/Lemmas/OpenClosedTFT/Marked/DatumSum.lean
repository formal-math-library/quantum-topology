/-
The datum of a disjoint union of cobordisms.
-/
import Canon.Bordism.OpenClosed.DisjointUnion
import Canon.Lemmas.OpenClosedTFT.Marked.DatumTransport
import Canon.Lemmas.OpenClosedTFT.Marked.Pieces

/-!
# The datum of a disjoint union of cobordisms

The marked surface of the disjoint union of two cobordisms, its pieces those of the two, has the
disjoint union of their data, the pieces sorted by source and target.

## Main results

* `OpenClosedTFT.MarkedSurface.HasDatum.ofBordism_sum`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {X Y X' Y' : CompactOrientedCurve} {W : OpenClosedBordism X Y}
  {W' : OpenClosedBordism X' Y'} {γ α γ₁ α₁ γ' α' γ₁' α₁' : Type}

/-- **The datum of a disjoint union of cobordisms.** -/
theorem HasDatum.ofBordism_sum [Finite α] [Finite α₁] [Finite α'] [Finite α₁']
    {P : CurvePieces X.orientation γ α} {Q : CurvePieces Y.orientation γ₁ α₁}
    {P' : CurvePieces X'.orientation γ' α'} {Q' : CurvePieces Y'.orientation γ₁' α₁'}
    {d : SurfaceDatum.{0, 0, 0} (γ ⊕ γ₁) (α ⊕ α₁)}
    {d' : SurfaceDatum.{0, 0, 0} (γ' ⊕ γ₁') (α' ⊕ α₁')}
    (h : (ofBordism W P Q.reverse).HasDatum d) (h' : (ofBordism W' P' Q'.reverse).HasDatum d') :
    (ofBordism (W.sum W') (P.sum P') (Q.sum Q').reverse).HasDatum
      ((d.disjointUnion d').relabel (Equiv.sumSumSumComm γ γ₁ γ' γ₁')
        (Equiv.sumSumSumComm α α₁ α' α₁')) := by
  refine h.sum h' (M'' := ofBordism (W.sum W') (P.sum P') (Q.sum Q').reverse) _ _
    (Homeomorph.refl _)
    (fun x => ((isLocalDiffeomorphAt_inl (I := Manifold.quarterPlane) (n := ∞)
      (M' := W'.carrier) x).isBoundaryPoint_iff (by simp)).symm)
    (fun x => ((isLocalDiffeomorphAt_inr (I := Manifold.quarterPlane) (n := ∞)
      (M := W.carrier) x).isBoundaryPoint_iff (by simp)).symm) ?_ ?_ ?_ ?_
  · rintro (c | c) <;> refine (range_comp _ _).symm.trans (congrArg range (funext fun z => ?_))
    · exact (congrArg Sum.inl (circleEnd_ofBordism_inl W P Q.reverse c z)).trans
        (circleEnd_ofBordism_inl (W.sum W') (P.sum P') (Q.sum Q').reverse (.inl c) z).symm
    · exact (congrArg Sum.inl (circleEnd_ofBordism_inr W P Q.reverse c z)).trans
        (circleEnd_ofBordism_inr (W.sum W') (P.sum P') (Q.sum Q').reverse (.inl c) z).symm
  · rintro (c | c) <;> refine (range_comp _ _).symm.trans (congrArg range (funext fun z => ?_))
    · exact (congrArg Sum.inr (circleEnd_ofBordism_inl W' P' Q'.reverse c z)).trans
        (circleEnd_ofBordism_inl (W.sum W') (P.sum P') (Q.sum Q').reverse (.inr c) z).symm
    · exact (congrArg Sum.inr (circleEnd_ofBordism_inr W' P' Q'.reverse c z)).trans
        (circleEnd_ofBordism_inr (W.sum W') (P.sum P') (Q.sum Q').reverse (.inr c) z).symm
  · rintro (a | a) s
    · exact (congrArg Sum.inl (intervalEnd_ofBordism_inl W P Q.reverse a s)).trans
        (intervalEnd_ofBordism_inl (W.sum W') (P.sum P') (Q.sum Q').reverse (.inl a) s).symm
    · exact (congrArg Sum.inl (intervalEnd_ofBordism_inr W P Q.reverse a s)).trans
        (intervalEnd_ofBordism_inr (W.sum W') (P.sum P') (Q.sum Q').reverse (.inl a) s).symm
  · rintro (a | a) s
    · exact (congrArg Sum.inr (intervalEnd_ofBordism_inl W' P' Q'.reverse a s)).trans
        (intervalEnd_ofBordism_inl (W.sum W') (P.sum P') (Q.sum Q').reverse (.inr a) s).symm
    · exact (congrArg Sum.inr (intervalEnd_ofBordism_inr W' P' Q'.reverse a s)).trans
        (intervalEnd_ofBordism_inr (W.sum W') (P.sum P') (Q.sum Q').reverse (.inr a) s).symm

end OpenClosedTFT.MarkedSurface
