import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMove

/-!
# Any two formal maps of one step are homotopic

Over every ring a relabelling, a birth, a death, a saddle and the inclusion of a first or second
move have one formal map, and the maps of a third move and the inverses of all three moves are
determined up to homotopy by the retractions of the brackets.

## Main results

* `Canon.LinkHomology.MovieStep.IsFormalStepMap.nonempty_homotopy`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan VirtualTangleDiagram CategoryTheory

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

/-- Any two formal maps of one step are homotopic. -/
theorem MovieStep.IsFormalStepMap.nonempty_homotopy {s : MovieStep D D'} {φ ψ : _}
    (hφ : s.IsFormalStepMap k hD hD' φ) (hψ : s.IsFormalStepMap k hD hD' ψ) :
    Nonempty (Homotopy φ ψ) := by
  classical
  cases s with
  | relabel M => exact ⟨Homotopy.ofEq (IsFormalStepMap.eq_of_relabel hφ hψ)⟩
  | birth => exact ⟨Homotopy.ofEq (IsFormalStepMap.eq_of_birth hφ hψ)⟩
  | death => exact ⟨Homotopy.ofEq (IsFormalStepMap.eq_of_death hφ hψ)⟩
  | saddle band => exact ⟨Homotopy.ofEq (IsFormalStepMap.eq_of_saddle hφ hψ)⟩
  | move m =>
    cases m with
    | one M => exact ⟨Homotopy.ofEq (ReidemeisterMove.IsFormalMoveMap.eq_of_one hφ hψ)⟩
    | two M => exact ⟨Homotopy.ofEq (ReidemeisterMove.IsFormalMoveMap.eq_of_two hφ hψ)⟩
    | three M => exact ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_three hφ hψ
    | mirrorThree M =>
      obtain ⟨Z, dZ, R, R', -, -, -, hc⟩ := M.exists_mirror_retraction_pair k hD hD'
      exact ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_mirrorThree R'
        (fun z => (hc z).imp fun _ h => h.2) hφ hψ
  | unmove m =>
    cases m with
    | one M => exact ReidemeisterMove.IsFormalInverseMoveMap.nonempty_homotopy_one hφ hψ
    | two M => exact ReidemeisterMove.IsFormalInverseMoveMap.nonempty_homotopy_two hφ hψ
    | three M => exact ReidemeisterMove.IsFormalInverseMoveMap.nonempty_homotopy_three hφ hψ
    | mirrorThree M =>
      obtain ⟨Z, dZ, R, R', -, -, -, hc⟩ := M.exists_mirror_retraction_pair k hD' hD
      exact ReidemeisterMove.IsFormalInverseMoveMap.nonempty_homotopy_mirrorThree R
        (fun z => (hc z).imp fun _ h => h.1) hφ hψ

end Canon.LinkHomology
