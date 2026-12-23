import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Knot.Virtual.StableEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CarterSurface
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Reversal
import Canon.Other.Proofs.Lemmas.Knot.Virtual.StableClasses
import Canon.Other.Proofs.Lemmas.Knot.Virtual.StableInvariance
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Uniqueness

/-!
# Virtual links as links in thickened surfaces, proved

Isotopic regular links have virtually equivalent diagrams and so do stably equivalent ones;
conversely virtually equivalent diagrams are realised by stably equivalent links. Irreducible
links have cellular projections, on which the moves between their diagrams become isotopies.
-/

namespace Canon

/-- Route: the source's stable Reidemeister classes of diagrams on surfaces are classes of links
by `SurfaceLink.exists_isIsotopic_isGaussDiagramOf` (general position) with
`SurfaceLink.IsIsotopic.isVirtuallyEquivalent` (events of a generic isotopy are the three moves)
and `LinkInThickenedSurface.IsStablyEquivalent.isVirtuallyEquivalent`. Surjectivity is
`GaussDiagram.exists_linkInThickenedSurface`. For injectivity, in place of abstract link diagrams,
every link destabilises to a cellular one
(`LinkInThickenedSurface.exists_isStablyEquivalent_isCellular`), fixed by its Gauss diagram
(`LinkInThickenedSurface.isIsomorphic_of_isCellular`), on which each move is an isotopy
(`GaussDiagram.IsGaussDiagramOf.exists_isotopic_of_firstMove`, `.exists_isotopic_of_secondMove`,
`.exists_isotopic_of_thirdMove`). -/
theorem virtualLinks_are_stable_classes_proved :
    (∀ L : LinkInThickenedSurface, ∃ (M : SurfaceLink L.surface) (G : GaussDiagram),
      L.link.IsIsotopic M ∧ G.IsGaussDiagramOf M) ∧
    ∃ Ψ : LinkInThickenedSurface → VirtualLink,
      (∀ (L : LinkInThickenedSurface) (M : SurfaceLink L.surface) (G : GaussDiagram),
        L.link.IsIsotopic M → G.IsGaussDiagramOf M → Ψ L = G.toVirtualLink) ∧
      (∀ L L' : LinkInThickenedSurface, Ψ L = Ψ L' ↔ L.IsStablyEquivalent L') ∧
      Function.Surjective Ψ := by
  refine ⟨fun L => L.link.exists_isIsotopic_isGaussDiagramOf, ?_⟩
  choose M G hM hG using fun L : LinkInThickenedSurface =>
    L.link.exists_isIsotopic_isGaussDiagramOf
  refine ⟨fun L => (G L).toVirtualLink,
    fun L M' G' hM' hG' => Quotient.sound
      (((hM L).symm.trans hM').isVirtuallyEquivalent (hG L) hG'),
    fun L L' => ⟨fun h => ?_, fun h => Quotient.sound
      (h.isVirtuallyEquivalent (hM L) (hM L') (hG L) (hG L'))⟩, fun v => ?_⟩
  · have e := LinkInThickenedSurface.isStablyEquivalent_of_isVirtuallyEquivalent
      (L := L.replaceLink _ (hM L)) (L' := L'.replaceLink _ (hM L')) (Quotient.exact h) (hG L)
      (hG L')
    exact .trans _ _ _ (L.isIsomorphic_replaceLink (hM L)).isStablyEquivalent
      (.trans _ _ _ e (L'.isIsomorphic_replaceLink (hM L')).symm.isStablyEquivalent)
  · obtain ⟨D, rfl⟩ := Quotient.exists_rep v
    obtain ⟨L, hL⟩ := D.exists_linkInThickenedSurface
    exact ⟨L, Quotient.sound ((hM L).symm.isVirtuallyEquivalent (hG L) hL)⟩

/-- Route: not by compressing two destabilisation annuli along each other, as the source does.
Existence is descent (`LinkInThickenedSurface.exists_isIrreducible`). For uniqueness the diagrams
of two irreducible links of one class are virtually equivalent
(`LinkInThickenedSurface.IsStablyEquivalent.isVirtuallyEquivalent`), so joined by moves of paired
points of no greater complexity (`PairedPoints.exists_path_complexity_le_max`); along these moves
the projection stays cellular, each move is an isotopy
(`LinkInThickenedSurface.exists_isIsotopic_of_adjacent`) and cellular links with one diagram are
isomorphic (`LinkInThickenedSurface.isIsomorphic_of_isCellular`). Unoriented links follow by
`LinkInThickenedSurface.IsIrreducible.reverseComponents`. -/
theorem kuperberg_irreducible_representative_proved :
    ((∀ L : LinkInThickenedSurface, ∃ L' : LinkInThickenedSurface,
        L.IsStablyEquivalentUnoriented L' ∧ L'.IsIrreducible) ∧
      ∀ L L' : LinkInThickenedSurface, L.IsIrreducible → L'.IsIrreducible →
        L.IsStablyEquivalentUnoriented L' → L.IsIsomorphicUnoriented L') ∧
    (∀ L : LinkInThickenedSurface, ∃ L' : LinkInThickenedSurface,
      L.IsStablyEquivalent L' ∧ L'.IsIrreducible) ∧
    ∀ L L' : LinkInThickenedSurface, L.IsIrreducible → L'.IsIrreducible →
      L.IsStablyEquivalent L' → L.IsIsomorphic L' := by
  refine ⟨⟨fun L => ?_, fun L L' hL hL' ⟨r, h⟩ => ⟨r,
      LinkInThickenedSurface.isIsomorphic_of_isIrreducible (hL.reverseComponents r) hL' h⟩⟩,
    LinkInThickenedSurface.exists_isIrreducible,
    fun _ _ hL hL' h => LinkInThickenedSurface.isIsomorphic_of_isIrreducible hL hL' h⟩
  obtain ⟨L', hL', hirr⟩ := L.exists_isIrreducible
  exact ⟨L', ⟨fun _ => false, hL'⟩, hirr⟩

end Canon
