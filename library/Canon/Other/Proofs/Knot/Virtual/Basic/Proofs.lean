import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Knot.GaussCircles
import Canon.Other.Proofs.Lemmas.Knot.GaussMoves
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Codes

/-!
# Classical links embed into virtual links

Every link is represented by a diagram, diagrams of isotopic links are joined by Reidemeister
moves, which keep the virtual link, and conversely planar diagrams with virtually equivalent
Gauss diagrams are joined by Reidemeister moves and so represent isotopic links.
-/

namespace Canon

/-- Every link is represented by a diagram. -/
private theorem exists_diagram (L : Link) : ∃ D : LinkDiagram, D.Represents L := by
  obtain ⟨n, β, w, -, hw⟩ := L.exists_closure
  exact ⟨_, hw⟩

/-- Diagrams of isotopic links have the same virtual link. -/
private theorem toVirtualLink_eq {D D' : LinkDiagram} {L L' : Link} (hD : D.Represents L)
    (hD' : D'.Represents L') (h : L.IsIsotopic L') :
    D.gaussDiagram.toVirtualLink = D'.gaussDiagram.toVirtualLink :=
  Quotient.sound (LinkDiagram.isVirtuallyEquivalent_gaussDiagram (hD.reidemeisterEquiv hD' h))

/-- Diagrams with virtually equivalent Gauss diagrams represent isotopic links. -/
private theorem isIsotopic_of_virtual {D D' : LinkDiagram} {L L' : Link} (hD : D.Represents L)
    (hD' : D'.Represents L') (h : D.gaussDiagram.IsVirtuallyEquivalent D'.gaussDiagram) :
    L.IsIsotopic L' := by
  refine (LinkDiagram.reidemeisterEquiv_of_isVirtuallyEquivalent ?_ ?_ h).isIsotopic_of_represents hD hD'
  · obtain ⟨M, -, hM⟩ := hD
    exact hM.isPlanar
  · obtain ⟨M, -, hM⟩ := hD'
    exact hM.isPlanar

/-- The virtual link of a link. -/
private noncomputable def classicalVirtual (L : Link) : VirtualLink :=
  (exists_diagram L).choose.gaussDiagram.toVirtualLink

private theorem classicalVirtual_eq {L : Link} {D : LinkDiagram} (hD : D.Represents L) :
    classicalVirtual L = D.gaussDiagram.toVirtualLink :=
  toVirtualLink_eq (exists_diagram L).choose_spec hD L.isIsotopic_refl

private theorem classicalVirtual_eq_iff (L L' : Link) :
    classicalVirtual L = classicalVirtual L' ↔ L.IsIsotopic L' :=
  ⟨fun h => isIsotopic_of_virtual (exists_diagram L).choose_spec (exists_diagram L').choose_spec
    (Quotient.exact h),
   toVirtualLink_eq (exists_diagram L).choose_spec (exists_diagram L').choose_spec⟩

/-- Route: not from the uniqueness of irreducible representatives in thickened surfaces, which
the source uses. Virtual moves between planar codes become planar moves by peak reduction on
paired points (`PairedPoints.exists_planar_path`, through
`LinkDiagram.reidemeisterEquiv_of_isVirtuallyEquivalent`); planar moves keep the link type by the
theorems of Alexander and Markov (`LinkDiagram.ReidemeisterEquiv.isIsotopic_of_represents`);
well-definedness is the Reidemeister theorem (`LinkDiagram.Represents.reidemeisterEquiv`) with
`LinkDiagram.isVirtuallyEquivalent_gaussDiagram`. -/
theorem classical_links_embed_into_virtual_links_proved :
    (∀ (L L' : Link) (D D' : LinkDiagram), D.Represents L → D'.Represents L' →
      D.gaussDiagram.IsVirtuallyEquivalent D'.gaussDiagram → L.IsIsotopic L') ∧
    (∀ L : Link, ∃ D : LinkDiagram, D.Represents L) ∧
    ∃ φ : Link → VirtualLink,
      (∀ (L : Link) (D : LinkDiagram), D.Represents L →
        φ L = D.gaussDiagram.toVirtualLink) ∧
      ∀ L L' : Link, φ L = φ L' ↔ L.IsIsotopic L' :=
  ⟨fun _ _ _ _ => isIsotopic_of_virtual, exists_diagram, classicalVirtual,
    fun _ _ => classicalVirtual_eq, classicalVirtual_eq_iff⟩

/-- Route: the book gives no proof beyond saying that a chain of moves can be changed to one
through realisable diagrams; that is `LinkDiagram.reidemeisterEquiv_of_isVirtuallyEquivalent`.
The proof for links (`isIsotopic_of_virtual`, `toVirtualLink_eq`) applies, and a diagram of a
knot has one circle (`LinkDiagram.numCircles_gaussDiagram`). -/
theorem classical_knots_embed_into_virtual_knots_proved :
    (∀ K : Knot, ∃ D : LinkDiagram, D.Represents K.1) ∧
    ∃ φ : KnotType → VirtualKnot, Function.Injective φ ∧
      ∀ (K : Knot) (D : LinkDiagram), D.Represents K.1 →
        (φ K.type).1 = D.gaussDiagram.toVirtualLink := by
  have hknot : ∀ K : Knot, (classicalVirtual K.1).IsKnot := fun K =>
    ⟨_, rfl, by
      rw [LinkDiagram.numCircles_gaussDiagram, (exists_diagram K.1).choose_spec.numComponents_eq]
      exact K.2⟩
  let φ : KnotType → VirtualKnot := Quotient.lift (fun K => ⟨classicalVirtual K.1, hknot K⟩)
    fun K K' h => by simp only [VirtualKnot.mk.injEq]; exact (classicalVirtual_eq_iff _ _).2 h
  refine ⟨fun K => exists_diagram K.1, φ, fun x y hxy => ?_, fun K D => classicalVirtual_eq⟩
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound ((classicalVirtual_eq_iff _ _).1 (congrArg VirtualKnot.toVirtualLink hxy))

end Canon
