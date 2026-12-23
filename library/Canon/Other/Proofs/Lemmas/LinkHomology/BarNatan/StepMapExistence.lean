import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.FirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Homogeneous
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepUniqueness
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Homology

/-!
# Every step of a movie has a formal map

Bar-Natan's maps exist for every step between planar diagrams, over every commutative ring, and
their entries have one degree: the change of the sum of the signs of the crossings plus the degree
of the step.

## Main results

* `Canon.LinkHomology.ReidemeisterMove.exists_isFormalMoveMap`;
* `Canon.LinkHomology.MovieStep.exists_isFormalStepMap_isHomogeneousMap`,
  `Canon.LinkHomology.MovieStep.exists_isFormalStepMap`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan VirtualTangleDiagram CategoryTheory

variable (k : Type*) [CommRing k]

/-- A move has a formal map and a formal inverse map, of degree the change of the sum of the
signs. -/
theorem ReidemeisterMove.exists_isFormalMoveMap {D D' : LinkDiagram}
    (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)
    (m : ReidemeisterMove D D') :
    (∃ φ, m.IsFormalMoveMap k hD hD' φ ∧
      IsHomogeneousMap ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum) φ) ∧
    ∃ φ, m.IsFormalInverseMoveMap k hD hD' φ ∧
      IsHomogeneousMap ((ofLinkDiagram D').signSum - (ofLinkDiagram D).signSum) φ := by
  cases m with
  | one M => exact M.exists_isFormalMoveMap k hD hD'
  | two M =>
    have h : (ofLinkDiagram D').signSum = (ofLinkDiagram D).signSum :=
      (congrArg₂ (fun p n : ℕ => (p : ℤ) - n) M.numCrossings_signs.1 M.numCrossings_signs.2).trans
        (by push_cast; exact add_sub_add_right_eq_sub _ _ _)
    rw [h, sub_self]
    exact M.exists_isFormalMoveMap k hD hD'
  | three M =>
    have h : (ofLinkDiagram D').signSum = (ofLinkDiagram D).signSum :=
      congrArg₂ (fun p n : ℕ => (p : ℤ) - n) M.numSigns_eq.1 M.numSigns_eq.2
    rw [h, sub_self]
    exact M.exists_isFormalMoveMap k hD hD'
  | mirrorThree M =>
    have h₁ : ∀ E : LinkDiagram, E.mirror.numNegative = E.numPositive := fun E => by
      rw [LinkDiagram.numNegative, LinkDiagram.numPositive, Finset.card_filter, Finset.card_filter]
      exact Finset.sum_congr rfl fun (c : Fin E.numCrossings) _ => by
        show (if (!E.isPositive c) = false then 1 else 0) = _
        cases E.isPositive c <;> rfl
    have hp : D'.numPositive = D.numPositive := by
      rw [← h₁, ← h₁]
      exact M.numSigns_eq.2
    have h : (ofLinkDiagram D').signSum = (ofLinkDiagram D).signSum :=
      congrArg₂ (fun p n : ℕ => (p : ℤ) - n) hp M.numNegative_eq_mirror
    rw [h, sub_self]
    exact M.exists_isFormalMoveMap_mirror k hD hD'

/-- A step between planar diagrams has a formal map, of degree the change of the sum of the signs
plus the degree of the step. -/
theorem MovieStep.exists_isFormalStepMap_isHomogeneousMap {D D' : LinkDiagram}
    (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar) (s : MovieStep D D') :
    ∃ χ, s.IsFormalStepMap k hD hD' χ ∧ IsHomogeneousMap
      ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum + s.degree) χ := by
  cases s with
  | relabel M =>
    obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel k hD hD' M
    exact ⟨φ, hφ, isHomogeneousMap_relabel M hφ⟩
  | move m =>
    rw [show (MovieStep.move m).degree = 0 from rfl, add_zero]
    exact (m.exists_isFormalMoveMap k hD hD').1
  | unmove m =>
    rw [show (MovieStep.unmove m).degree = 0 from rfl, add_zero]
    exact (m.exists_isFormalMoveMap k hD' hD).2
  | birth =>
    obtain ⟨φ, hφ⟩ := exists_birth (k := k) hD hD'
    exact ⟨φ, hφ, isHomogeneousMap_birth hφ⟩
  | death =>
    obtain ⟨φ, hφ⟩ := exists_death (k := k) hD' hD
    exact ⟨φ, hφ, isHomogeneousMap_death hφ⟩
  | saddle _ band =>
    obtain ⟨φ, hφ⟩ := exists_saddle (k := k) D band hD hD'
    exact ⟨φ, hφ, isHomogeneousMap_saddle band hφ⟩

/-- A step between planar diagrams has a formal map. -/
theorem MovieStep.exists_isFormalStepMap {D D' : LinkDiagram}
    (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar) (s : MovieStep D D') :
    ∃ χ, s.IsFormalStepMap k hD hD' χ :=
  (s.exists_isFormalStepMap_isHomogeneousMap k hD hD').imp fun _ h => h.1

end Canon.LinkHomology

end
