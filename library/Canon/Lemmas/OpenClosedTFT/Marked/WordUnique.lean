/-
The datum of a morphism between words is unique.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.PieceMaps
import Canon.Lemmas.OpenClosedTFT.Marked.WordData

/-!
# The datum of a morphism between words is unique

Equivalent cobordisms have equivalent marked surfaces, so the datum of a morphism does not depend
on the representative and is unique up to isomorphism.

## Main results

* `OpenClosedTFT.MarkedSurface.ofBordism_equiv`: equivalent cobordisms, equivalent marked
  surfaces.
* `OpenClosedWord.HasData.nonempty_iso`: uniqueness of the datum.
* `OpenClosedWord.HasData.hasDatum`: every representative has the datum.
-/

open CategoryTheory OpenClosedTFT

noncomputable section

namespace OpenClosedTFT.MarkedSurface

/-- Equivalent cobordisms have equivalent marked surfaces. -/
theorem ofBordism_equiv {X Y : CompactOrientedCurve} {γ α δ β : Type}
    {W W' : OpenClosedBordism X Y} (P : CurvePieces X.orientation γ α)
    (Q : CurvePieces (-Y.orientation) δ β) (h : W.Equiv W') :
    (ofBordism W P Q).Equiv (ofBordism W' P Q) := by
  obtain ⟨ψ, ho, hi, hj⟩ := h
  refine ⟨ψ, ho, fun c z => ?_, fun a s => ?_⟩
  · rcases c with c | c
    · exact (congrArg ψ (circleEnd_ofBordism_inl W P Q c z)).trans
        ((hi _).trans (circleEnd_ofBordism_inl W' P Q c z).symm)
    · exact (congrArg ψ (circleEnd_ofBordism_inr W P Q c z)).trans
        ((hj _).trans (circleEnd_ofBordism_inr W' P Q c z).symm)
  · rcases a with a | a
    · exact (congrArg ψ (intervalEnd_ofBordism_inl W P Q a s)).trans
        ((hi _).trans (intervalEnd_ofBordism_inl W' P Q a s).symm)
    · exact (congrArg ψ (intervalEnd_ofBordism_inr W P Q a s)).trans
        ((hj _).trans (intervalEnd_ofBordism_inr W' P Q a s).symm)

end OpenClosedTFT.MarkedSurface

namespace OpenClosedWord

variable {l m : OpenClosedWord} {f : l ⟶ m}
  {d d' : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)}

/-- Every representative of a morphism has its datum. -/
theorem HasData.hasDatum (h : HasData f d) (W : OpenClosedBordism l.toCurve m.toCurve)
    (hW : forget.map f = OpenClosedBordism.Hom.mk W) : (wordSurface W).HasDatum d := by
  obtain ⟨V, hV, hd⟩ := h
  exact hd.of_equiv (MarkedSurface.ofBordism_equiv _ _
    (OpenClosedBordism.Hom.mk_eq_mk_iff.1 (hV.symm.trans hW)))

/-- The datum of a morphism is unique up to isomorphism. -/
theorem HasData.nonempty_iso (h : HasData f d) (h' : HasData f d') : Nonempty (d.Iso d') := by
  obtain ⟨V, hV, hd'⟩ := h'
  exact (h.hasDatum V hV).nonempty_iso hd'

end OpenClosedWord
