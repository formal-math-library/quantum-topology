import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.Tangle.KinkCircle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsLinkIndependence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SplitKirby
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# A sliced diagram of a blow-up

A blow-up is drawn by any sliced diagram of the link with a kinked circle above it, the sign of
the kink being the framing of the new circle.

## Main result

* `Canon.SpatialFramedLink.IsUnitCircleAdded.exists_sliced_diagram`
-/

noncomputable section

namespace Canon.SpatialFramedLink

open SlicedTangle

variable {A B : SpatialFramedLink}

/-- A blow-up after some components of the link are reversed. -/
theorem IsUnitCircleAdded.exists_reverseComponents (h : A.IsUnitCircleAdded B)
    (r : Fin A.numComponents → Bool) :
    ∃ B', (A.reverseComponents r).IsUnitCircleAdded B' ∧ B.IsIsotopicUnoriented B' := by
  obtain ⟨e, hK, hf, hk⟩ := h
  let r' : Fin B.numComponents → Bool := fun i => (e.symm i).elim false r
  have hn : r' (e none) = false := by simp [r']
  have hs : ∀ k, r' (e (some k)) = r k := fun k => by simp [r']
  refine ⟨B.reverseComponents r', ⟨e, ?_, ?_, fun k => ⟨funext fun t => ?_, funext fun t => ?_,
    fun t => ?_⟩⟩, B.isIsotopicUnoriented_reverseComponents r'⟩
  · show Set.range (fun t => if r' (e none) then B.curve (e none) (-t) else B.curve (e none) t) = _
    simpa [hn] using hK
  · erw [B.framingNumber_reverseComponents r' (e none)]
    exact hf
  · show (if r' (e (some k)) then _ else B.curve (e (some k)) t) =
      if r k then A.curve k (-t) else A.curve k t
    erw [hs k, (hk k).1]
  · show (if r' (e (some k)) then _ else B.framing (e (some k)) t) =
      if r k then A.framing k (-t) else A.framing k t
    erw [hs k, (hk k).2.1]
  · show 2 < ‖if r k then A.curve k (-t) else A.curve k t‖
    split_ifs
    exacts [(hk k).2.2 _, (hk k).2.2 _]

/-- A blow-up is drawn by a sliced diagram of the link with a kinked circle above it, and the kink
is counted by the numbers of positive and negative eigenvalues. -/
theorem IsUnitCircleAdded.exists_sliced_diagram (h : A.IsUnitCircleAdded B)
    {d : SlicedTangle Unit (NoCoupon Unit) [] []}
    (hd : d.linkDiagram.toUnorientedDiagram.RepresentsFramed A) :
    ∃ pos : Bool,
      (d.comp (kinkCircle pos)).linkDiagram.toUnorientedDiagram.RepresentsFramed B ∧
      B.sigmaPos = A.sigmaPos + (if pos then 1 else 0) ∧
      B.sigmaNeg = A.sigmaNeg + if pos then 0 else 1 := by
  obtain ⟨r, hr⟩ := exists_representsFramed_reverseComponents hd
  obtain ⟨B', h', hB'⟩ := h.exists_reverseComponents r
  obtain ⟨C, B'', hC, hB'', hU⟩ := h'.exists_split_of_representsFramed hr
  obtain ⟨pos, rfl⟩ :
      ∃ pos : Bool, C = if pos then LinkDiagram.curl else LinkDiagram.curl.mirror := by
    rcases hC with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have hiso := d.linkDiagram_comp_kinkCircle_isIso pos
  have hrep := LinkDiagram.RepresentsFramed.of_isIso hU hiso.symm
  have hBB := hB'.trans hB''
  refine ⟨pos, (UnorientedDiagram.RepresentsFramed.of_linkDiagram hrep
    (UnorientedDiagram.isIso_refl _)).of_isIsotopicUnoriented hBB.symm, ?_⟩
  obtain ⟨κ, hl, hr'⟩ := (LinkDiagram.Split.disjointUnion d.linkDiagram
    (if pos then LinkDiagram.curl else LinkDiagram.curl.mirror)).exists_componentEquiv
  obtain ⟨hp, hn⟩ := (LinkDiagram.Split.disjointUnion d.linkDiagram
    (if pos then LinkDiagram.curl else LinkDiagram.curl.mirror)).index_eq hl hr'
  rw [hU.indices_eq_inertia.1, hr.indices_eq_inertia.1, hBB.inertia_eq.1,
    (A.isIsotopicUnoriented_reverseComponents r).inertia_eq.1] at hp
  rw [hU.indices_eq_inertia.2, hr.indices_eq_inertia.2, hBB.inertia_eq.2,
    (A.isIsotopicUnoriented_reverseComponents r).inertia_eq.2] at hn
  cases pos
  · exact ⟨hp.trans (congrArg _ LinkDiagram.indices_curl_mirror.1),
      hn.trans (congrArg _ LinkDiagram.indices_curl_mirror.2)⟩
  · exact ⟨hp.trans (congrArg _ LinkDiagram.indices_curl.1),
      hn.trans (congrArg _ LinkDiagram.indices_curl.2)⟩

end Canon.SpatialFramedLink

end
