import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveRecolouring
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence

/-!
# Closed bottom tangles as closed braids

A numbered diagram of a framed link, with any colours for the components, is isotopic as a framed
diagram to every labelled closed braid that presents the link. For the closure of a bottom tangle
with framings this carries colour dependent invariants of the closure to braids.

## Main results

* `Canon.SlicedTangle.IsNumberedDiagram.exists_equivalent_closeUp`
* `Canon.BottomTangleDiagram.exists_equivalent_closeUp`
* `Canon.BraidGroup.exists_isLabelledClosure_succ`
-/

noncomputable section

namespace Canon

open BraidWord SlicedTangle

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A numbered diagram with colours `g` for the components is isotopic to a labelled closure of
the same framed link, read from the other side, coloured by `g` and closed up on its right. -/
theorem IsNumberedDiagram.exists_equivalent_closeUp {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) {m : ℕ} {β : BraidGroup (m + 1)}
    {l : Fin (m + 1) → Fin F.numComponents} (hl : β.IsLabelledClosure F l)
    (g : Fin F.numComponents → κ) :
    ∃ w : BraidWord (m + 1), BraidGroup.ofWord w = β ∧
      ∃ hc : topColours (g ∘ l ∘ Fin.rev)
          (w.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) = g ∘ l ∘ Fin.rev,
        Equivalent (d.colourStrands g : SlicedTangle κ Coupon [] [])
          (closeUp (cutClosure (Coupon := Coupon) (g ∘ l ∘ Fin.rev)
            (w.map (Prod.map Fin.rev _root_.id)) hc)) := by
  obtain ⟨w, hw, hc, hn⟩ := hl.exists_isNumberedDiagram
  refine ⟨w, hw, by rw [topColours_comp, hc], ?_⟩
  rw [← colourStrands_closeUp_cutClosure g (l ∘ Fin.rev) _ hc]
  exact (hd.equivalent hn).colourStrands g

end SlicedTangle

namespace BraidGroup

/-- A framed link with a component is the labelled closure of a braid with a strand. -/
theorem exists_isLabelledClosure_succ (F : SpatialFramedLink) (hF : 0 < F.numComponents) :
    ∃ (m : ℕ) (β : BraidGroup (m + 1)) (l : Fin (m + 1) → Fin F.numComponents),
      β.IsLabelledClosure F l := by
  obtain ⟨k, β, l, h⟩ := exists_isLabelledClosure F
  obtain ⟨p, -⟩ := h.surjective ⟨0, hF⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.pos.ne'
  exact ⟨m, β, l, h⟩

end BraidGroup

namespace BottomTangleDiagram

/-- The closure of a bottom tangle with framings, its components coloured along the arcs, is
isotopic with any colours to every labelled closed braid that presents the link drawn. -/
theorem exists_equivalent_closeUp {n : ℕ} (T : BottomTangleDiagram n) :
    ∃ v : List (Slice (Fin n) (NoCoupon (Fin n))), IsPath (pairEnds _root_.id) v [] ∧
      v.map (Slice.colourStrands fun _ => ()) = T.diagram.slices ∧
      ∀ {f : Fin n → ℤ} {F : SpatialFramedLink},
        (T.framedClosure f).linkDiagram.RepresentsFramed F →
        ∃ (σ : Fin n ≃ Fin F.numComponents)
          (d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []),
          d.IsNumberedDiagram ∧
            d.slices = colouredArcs σ f ++ v.map (Slice.colourStrands σ) ∧
            ∀ {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
              (g : Fin F.numComponents → κ) {m : ℕ} {β : BraidGroup (m + 1)}
              {l : Fin (m + 1) → Fin F.numComponents}, β.IsLabelledClosure F l →
              ∃ w : BraidWord (m + 1), BraidGroup.ofWord w = β ∧
                ∃ hc : topColours (g ∘ l ∘ Fin.rev)
                    (w.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) = g ∘ l ∘ Fin.rev,
                  Equivalent (d.colourStrands g : SlicedTangle κ Coupon [] [])
                    (closeUp (cutClosure (Coupon := Coupon) (g ∘ l ∘ Fin.rev)
                      (w.map (Prod.map Fin.rev _root_.id)) hc)) := by
  obtain ⟨v, hv, hrec, number⟩ := T.exists_isNumberedDiagram_framedClosure
  refine ⟨v, hv, hrec, fun {f F} hF => ?_⟩
  obtain ⟨σ, d, hd, hs⟩ := number hF
  exact ⟨σ, d, hd, hs, fun g _ _ _ hl => hd.exists_equivalent_closeUp hl g⟩

end BottomTangleDiagram

end Canon
