import Canon.Lemmas.RibbonDiagram.Sweep.Planar
import Canon.Lemmas.RibbonDiagram.Sweep.Code

/-!
# Split pictures have no states

If a cap before the last one joins a region to itself, the link diagram of the finished picture
has too many faces for a state, and the state sums of the potential function vanish.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

variable {R : Type*} [CommRing R] {es : List (SweepEvent C)} {s : LinkState C}

/-- A diagram with a state has at most two faces more than crossings: every face is one of the
two faces along the arc of the base dart or the face chosen by the state at a crossing. -/
private theorem numFaces_le_of_isPotentialState {D : Diagram.PD} {b : D.Dart}
    {f : D.Crossing → ZMod 4} (hf : LinkPoly.IsPotentialState D b f) :
    D.numFaces ≤ D.numCrossings + 2 := by
  unfold Diagram.PD.numFaces Diagram.numCycles
  rw [Fintype.card_eq_nat_card]
  let g : D.Crossing ⊕ Bool → Quotient (Equiv.Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)) :=
    Sum.elim (fun c => Quotient.mk _ (c, f c))
      (fun i => Quotient.mk _ (if i then D.edge b else b))
  have hg : Function.Surjective g := by
    intro q
    induction q using Quotient.inductionOn with
    | _ d =>
      rcases hf.2.2 d with h | h | ⟨c, h⟩
      · exact ⟨Sum.inr false, (Quotient.sound h).symm⟩
      · exact ⟨Sum.inr true, (Quotient.sound h).symm⟩
      · exact ⟨Sum.inl c, (Quotient.sound h).symm⟩
  refine (Nat.card_le_card_of_surjective g hg).trans (le_of_eq ?_)
  simp

/-- If a cap before the last one joins a region to itself, the diagram has too many faces and
the state sums vanish. -/
theorem potentialSum_eq_zero_of_selfMerges
    (hfit : AllFit (es ++ [SweepEvent.cap 0]) emptyPicture)
    (hdraw : drawAll (es ++ [SweepEvent.cap 0]) emptyPicture = ([], s))
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (h₃ : ∀ d, s.out (s.edge d) = !s.out d)
    (hself : 0 < (regionRun es emptyPicture RegionState.init).selfMerges)
    (x : Fin s.crossings.length × ZMod 4 → Rˣ) (b : Fin s.crossings.length × ZMod 4) :
    LinkPoly.potentialSum (s.diagram h₁ h₂ hχ) (s.orientation h₁ h₂ hχ h₃) x (Sum.inl b) =
      0 := by
  have hs : s.crossings ≠ [] := List.ne_nil_of_length_pos b.1.pos
  have hreach : Reach ([], s)
      (regionRun (es ++ [SweepEvent.cap 0]) emptyPicture RegionState.init) := by
    have h := reach_drawAll Reach.init (es ++ [SweepEvent.cap 0]) hfit
    rwa [hdraw] at h
  obtain ⟨es', hes', -, hm, -⟩ := exists_eq_append_cap hfit hdraw (by simp)
  obtain rfl : es = es' := List.append_inj_left' hes' rfl
  have hm' : (regionRun (es ++ [SweepEvent.cap 0]) emptyPicture RegionState.init).selfMerges =
      (regionRun es emptyPicture RegionState.init).selfMerges + 1 := hm
  have hle := hreach.le_numFaces h₁ h₂ hχ hs
  have hno : ∀ f, ¬ LinkPoly.IsPotentialState (s.diagram h₁ h₂ hχ) b f := fun f hf => by
    have h := numFaces_le_of_isPotentialState hf
    have hK : (s.diagram h₁ h₂ hχ).numCrossings = s.crossings.length := rfl
    omega
  change (if (s.diagram h₁ h₂ hχ).loops = 0 then _ else (0 : R)) = 0
  exact ite_eq_right_iff.mpr fun _ => Finset.sum_eq_zero fun f _ => if_neg (hno f)

end RibbonDiagramB
