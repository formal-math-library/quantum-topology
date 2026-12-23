import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedSoundness

/-!
# A closed sliced diagram draws one framed link

Two framed links drawn by one closed sliced diagram with the blackboard framing are isotopic.
Both number the strands of the diagram, the numberings differ by a bijection of the components,
an isotopy follows this bijection, and the self-writhes are the framing numbers of both.

## Main results

* `Canon.LinkDiagram.RepresentsFramed.isIsotopic_of_sliced`
* `Canon.UnorientedDiagram.RepresentsFramed.isIsotopicUnoriented_of_sliced`
-/

noncomputable section

namespace Canon

open SlicedTangle

/-- Framed links drawn by one closed sliced diagram are isotopic. -/
theorem LinkDiagram.RepresentsFramed.isIsotopic_of_sliced
    {d : SlicedTangle Unit (NoCoupon Unit) [] []} {F G : SpatialFramedLink}
    (hF : d.linkDiagram.RepresentsFramed F) (hG : d.linkDiagram.RepresentsFramed G) :
    F.IsIsotopic G := by
  obtain ⟨d₁, h₁, hu⟩ := exists_isNumberedDiagram hF
  subst hu
  obtain ⟨σ, h₂⟩ := h₁.isComponentLabelled.exists_isNumberedDiagram
    (hG.of_isIso (linkDiagram_colourStrands_isIso (fun _ => ()) d₁).symm)
  obtain ⟨e, ψ, c, hc, he⟩ := h₁.isIsotopicMatching_of_plainIsotopic h₂ σ
    (PlainIsotopic.refl (d₁.colourStrands σ).isPath)
  refine (SpatialFramedLink.isIsotopicVia_of_framingNumber_eq e ψ c hc fun i => ?_).isIsotopic
  rw [show e i = σ i from he i, ← h₂.selfWrithe_eq (σ i), ← h₁.selfWrithe_eq i]
  exact selfWrithe_colourStrands σ.injective i d₁.slices

/-- Framed links drawn by one closed sliced diagram, whatever the directions of its strands, are
isotopic up to reversing components. -/
theorem UnorientedDiagram.RepresentsFramed.isIsotopicUnoriented_of_sliced
    {d : SlicedTangle Unit (NoCoupon Unit) [] []} {F G : SpatialFramedLink}
    (hF : d.linkDiagram.toUnorientedDiagram.RepresentsFramed F)
    (hG : d.linkDiagram.toUnorientedDiagram.RepresentsFramed G) :
    F.IsIsotopicUnoriented G := by
  obtain ⟨r, hr⟩ := exists_representsFramed_reverseComponents hF
  obtain ⟨r', hr'⟩ := exists_representsFramed_reverseComponents hG
  exact SpatialFramedLink.IsIsotopicUnoriented.trans ⟨r, SpatialFramedLink.isIsotopic_refl _⟩
    ((hr.isIsotopic_of_sliced hr').isIsotopicUnoriented.trans
      (SpatialFramedLink.IsIsotopicUnoriented.symm (F := G)
        ⟨r', SpatialFramedLink.isIsotopic_refl _⟩))

end Canon

end
