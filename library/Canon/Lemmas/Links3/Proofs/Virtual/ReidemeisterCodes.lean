import Canon.Lemmas.Links3.Proofs.Virtual.GaussDiagrams
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Codes

/-!
# Reidemeister equivalence of codes and virtual equivalence of Gauss diagrams

The relation `Canon.LinkDiagram.ReidemeisterEquiv` on codes of oriented virtual diagrams makes its
moves between planar codes alone.  On planar codes it is the official virtual equivalence of their
Gauss diagrams: diagrams in the plane that give one virtual link give one classical link.  A code
that is not planar is equivalent only to its renumberings.

## Main results

* `Published3.Links.ReidemeisterCodes.reidemeisterEquiv_iff_virtualEquiv`: planar codes.
* `Published3.Links.ReidemeisterCodes.reidemeisterEquiv_iff_isIso`: the other codes.
-/

namespace Published3.Links.ReidemeisterCodes

open Canon

variable {D D' : LinkDiagram}

/-- **Planar codes.**  Two planar codes are Reidemeister equivalent exactly if their Gauss diagrams
are virtually equivalent. -/
theorem reidemeisterEquiv_iff_virtualEquiv (hD : D.IsPlanar) (hD' : D'.IsPlanar) {n : ℕ}
    {G G' : GaussDiagramB n} (hG : G.toSuccessor.IsIso D.gaussDiagram)
    (hG' : G'.toSuccessor.IsIso D'.gaussDiagram) : D.ReidemeisterEquiv D' ↔ G.VirtualEquiv G' := by
  have h : GaussDiagram.virtualSetoid G.toSuccessor D.gaussDiagram := .rel _ _ (.inl hG)
  have h' : GaussDiagram.virtualSetoid G'.toSuccessor D'.gaussDiagram := .rel _ _ (.inl hG')
  rw [← GaussDiagrams.virtualSetoid_toSuccessor_iff]
  have hs := GaussDiagram.virtualSetoid.iseqv
  exact ⟨fun hR => hs.trans h
      (hs.trans (LinkDiagram.isVirtuallyEquivalent_gaussDiagram hR) (hs.symm h')),
    fun hV => LinkDiagram.reidemeisterEquiv_of_isVirtuallyEquivalent hD hD'
      (hs.trans (hs.symm h) (hs.trans hV h'))⟩

/-- **The other codes.**  A code that is not planar is Reidemeister equivalent only to its
renumberings. -/
theorem reidemeisterEquiv_iff_isIso (hD : ¬ D.IsPlanar) : D.ReidemeisterEquiv D' ↔ D.IsIso D' := by
  refine ⟨fun h => ?_, fun h => .rel _ _ (.inl h)⟩
  suffices H : (D.IsPlanar ↔ D'.IsPlanar) ∧ (¬ D.IsPlanar → D.IsIso D') from H.2 hD
  clear hD
  induction h with
  | rel E E' h =>
    rcases h with h | ⟨E₁, E₂, h₁, h₂, hp₁, hp₂, -⟩
    · exact ⟨h.toUnoriented.isPlanar_iff, fun _ => h⟩
    · have hE := h₁.toUnoriented.isPlanar_iff.2 hp₁
      exact ⟨iff_of_true hE (h₂.toUnoriented.isPlanar_iff.2 hp₂), fun h => absurd hE h⟩
  | refl E => exact ⟨Iff.rfl, fun _ => LinkDiagram.isIso_refl E⟩
  | symm E E' _ ih => exact ⟨ih.1.symm, fun h => (ih.2 fun h' => h (ih.1.1 h')).symm⟩
  | trans E E' E'' _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 fun h' => h (ih.1.2 h'))⟩

end Published3.Links.ReidemeisterCodes
