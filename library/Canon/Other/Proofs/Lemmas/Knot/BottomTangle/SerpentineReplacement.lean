import Canon.Other.Proofs.Lemmas.Knot.BottomTangle.FramingShift
import Canon.Other.Proofs.Lemmas.Knot.BottomTangle.SerpentinePresentation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramedUniqueness

/-!
# Serpentines with the framed closures of a bottom tangle

A bottom tangle with zero linking matrix has a serpentine with zero linking matrix whose closures
with any curls draw the same oriented framed links, component by component.

## Main results

* `Canon.BottomTangleDiagram.HasZeroLinkingMatrix.exists_serpentine_representsFramed`
* `Canon.BottomTangleDiagram.IsFramedPresentation.exists_serpentine`: it presents the same link.
-/

noncomputable section

namespace Canon.BottomTangleDiagram

variable {n : ℕ} {T : BottomTangleDiagram n}

/-- A bottom tangle with zero linking matrix has a serpentine with zero linking matrix whose
closures with any curls draw the same oriented framed links. -/
theorem HasZeroLinkingMatrix.exists_serpentine_representsFramed (hT : T.HasZeroLinkingMatrix) :
    ∃ (k : Fin n → ℕ) (P : BraidWord (2 * ∑ i, (k i + 1)))
      (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _),
      (serpentine k P hP).HasZeroLinkingMatrix ∧
      ∀ f : Fin n → ℤ, ∃ F : SpatialFramedLink,
        (T.framedClosure f).linkDiagram.RepresentsFramed F ∧
          ((serpentine k P hP).framedClosure f).linkDiagram.RepresentsFramed F := by
  -- distinct framings tell the components apart
  set g : Fin n → ℤ := fun i ↦ (i : ℕ)
  obtain ⟨N, M, -, hM⟩ := LinkDiagram.IsPlanar.exists_represents
    (SlicedTangle.isPlanar_linkDiagram (T.framedClosure g))
  have hG : (T.framedClosure g).linkDiagram.RepresentsFramed (M.blackboard hM.1.immersed) :=
    ⟨M, hM, SpatialFramedLink.isIsotopic_refl _⟩
  set G := M.blackboard hM.1.immersed
  obtain ⟨L₀, h0, hL₀⟩ := id hT
  obtain ⟨e, he⟩ := exists_linkingMatrix_eq_diagonal hL₀ h0
    (f := g) (.of_linkDiagram hG (UnorientedDiagram.isIso_refl _))
  obtain ⟨k, P, hP, hS, hG', -⟩ := G.exists_serpentine_presentation he e
  rw [show (fun j ↦ g (e.symm j)) ∘ e = g from funext fun i ↦ congrArg g (e.symm_apply_apply i)]
    at hG'
  refine ⟨k, P, hP, hS, fun f ↦ ?_⟩
  obtain ⟨π, hπ, hF⟩ := exists_equiv_representsFramed hT hS hG hG'
  obtain ⟨F, hF, hF'⟩ := hF f
  refine ⟨F, hF, ?_⟩
  rwa [show π = Equiv.refl _ from Equiv.ext fun i ↦ Fin.ext (Nat.cast_injective (R := ℤ) (hπ i)),
    Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] at hF'

/-- A presentation of a framed link has a serpentine presentation with the same signs whose
closures with any curls draw the same oriented framed links. -/
theorem IsFramedPresentation.exists_serpentine {ε : Fin n → ℤ} {L : SpatialFramedLink}
    (h : T.IsFramedPresentation ε L) :
    ∃ (k : Fin n → ℕ) (P : BraidWord (2 * ∑ i, (k i + 1)))
      (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _),
      (serpentine k P hP).IsFramedPresentation ε L ∧
      ∀ f : Fin n → ℤ, ∃ F : SpatialFramedLink,
        (T.framedClosure f).linkDiagram.RepresentsFramed F ∧
          ((serpentine k P hP).framedClosure f).linkDiagram.RepresentsFramed F := by
  obtain ⟨k, P, hP, hS, hF⟩ := h.2.1.exists_serpentine_representsFramed
  obtain ⟨F, hTF, hSF⟩ := hF ε
  exact ⟨k, P, hP, ⟨h.1, hS,
    (UnorientedDiagram.RepresentsFramed.of_linkDiagram hSF
      (UnorientedDiagram.isIso_refl _)).of_isIsotopicUnoriented
      ((UnorientedDiagram.RepresentsFramed.of_linkDiagram hTF
        (UnorientedDiagram.isIso_refl _)).isIsotopicUnoriented_of_sliced h.2.2)⟩, hF⟩

end Canon.BottomTangleDiagram
