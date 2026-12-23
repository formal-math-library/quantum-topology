import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal

/-!
# Numbered diagrams of framed links

Every framed link in space has a diagram numbered by its components.

## Main result

* `Canon.SpatialFramedLink.exists_isNumberedDiagram`
-/

noncomputable section

namespace Canon.SpatialFramedLink

open SlicedTangle BraidGroup

/-- A diagram numbered by the components, from a braid with this link as its closure. -/
theorem exists_isNumberedDiagram (F : SpatialFramedLink) :
    ∃ d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [],
      d.IsNumberedDiagram := by
  obtain ⟨n, β, f, hf⟩ := BraidGroup.exists_isLabelledClosure F
  rcases n with _ | n
  · obtain ⟨w, -, L, hL, e, he⟩ := hf.isFramedClosure
    obtain rfl : w = [] := by
      rcases w with _ | ⟨⟨x, -⟩, -⟩
      · rfl
      · exact absurd x.2 (by omega)
    have hiso : (BraidWord.closureDiagram ([] : BraidWord 0)).IsIso
        (⟨[], rfl⟩ : SlicedTangle Unit (NoCoupon Unit) [] []).linkDiagram :=
      ⟨rfl, Equiv.refl _, fun x => x.elim0, fun x => x.1.elim0⟩
    obtain ⟨d, hd, -⟩ := SlicedTangle.exists_isNumberedDiagram (F := F)
      (d := (⟨[], rfl⟩ : SlicedTangle Unit (NoCoupon Unit) [] []))
      ⟨L, hL.of_isIso hiso, e, he⟩
    exact ⟨d, hd⟩
  · obtain ⟨w, -, hc, hd⟩ := hf.exists_isNumberedDiagram
    exact ⟨_, hd⟩

end Canon.SpatialFramedLink
