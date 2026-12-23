import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeReidemeister
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ShiftFunctor
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.TangleComplex

/-!
# Reduction of invariance to single moves of codes

Diagrams of one tangle are joined by isomorphisms of codes and the three moves on planar codes.
Complexes that differ by `⟨1⟩` to the difference of the crossing numbers at each such step do so
for any two diagrams of the tangle.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization

variable {b : ℕ}

/-- The marking with one mark inside each edge and on each free circle. -/
def Marking.oneOnEach (D : VirtualTangleDiagram b) : Marking D :=
  ⟨fun _ => 1, fun _ => 1, fun _ _ _ _ _ => Nat.one_pos⟩

/-- `D'` has the directions of `D` at the boundary and, for all markings, the complexes of the two
diagrams differ by `⟨1⟩` to the sum of their numbers of crossings. -/
def IsShiftedComplex (n : ℕ) (D D' : VirtualTangleDiagram b) : Prop :=
  ∀ (ε : Fin b → Bool) (hε : D.isInward = ε), ∃ hε' : D'.isInward = ε,
    ∀ (μ : Marking D) (μ' : Marking D'), Nonempty (μ.tangleComplex n hε ≅
      ((shiftFunctor n (boundaryPotential n ε) (D.numCrossings + D'.numCrossings : ZMod 2)
        0).mapHomotopyCategory (ComplexShape.up ℤ)).obj (μ'.tangleComplex n hε'))

namespace IsShiftedComplex

variable {n : ℕ} {D D' D'' : VirtualTangleDiagram b}

/-- The relation is symmetric, the shift being an involution. -/
theorem symm (h : IsShiftedComplex n D D') : IsShiftedComplex n D' D := by
  intro ε hε
  obtain ⟨h₁, -⟩ := h _ rfl
  obtain ⟨hε', H⟩ := h ε ((h₁.symm.trans hε))
  refine ⟨h₁.symm.trans hε, fun μ' μ => ?_⟩
  obtain ⟨i⟩ := H μ μ'
  let k : ZMod 2 := D.numCrossings + D'.numCrossings
  exact ⟨(shiftComplexesZero n _ _ _).symm ≪≫
    shiftComplexesCongr n _ _ (CharTwo.add_self_eq_zero k).symm (add_zero 0).symm _ ≪≫
    ((shiftComplexesComp n _ _ k k 0 0).app _).symm ≪≫
    (((shiftFunctor n _ k 0).mapHomotopyCategory _).mapIso i).symm ≪≫
    shiftComplexesCongr n _ _ (add_comm _ _) rfl _⟩

/-- The relation is transitive, the shifts adding. -/
theorem trans (h : IsShiftedComplex n D D') (h' : IsShiftedComplex n D' D'') :
    IsShiftedComplex n D D'' := by
  intro ε hε
  obtain ⟨e', H⟩ := h ε hε
  obtain ⟨e'', H'⟩ := h' ε e'
  refine ⟨e'', fun μ μ'' => ?_⟩
  obtain ⟨i⟩ := H μ (Marking.oneOnEach D')
  obtain ⟨j⟩ := H' (Marking.oneOnEach D') μ''
  have hk : (D.numCrossings + D'.numCrossings : ZMod 2) +
      (D'.numCrossings + D''.numCrossings) = D.numCrossings + D''.numCrossings := by
    linear_combination (CharTwo.add_self_eq_zero (D'.numCrossings : ZMod 2))
  refine ⟨i ≪≫ (((shiftFunctor n _ _ 0).mapHomotopyCategory _).mapIso j) ≪≫
    (shiftComplexesComp n _ _ _ _ 0 0).app _ ≪≫
      shiftComplexesCongr n _ _ ((add_comm _ _).trans hk) (add_zero 0) _⟩

end IsShiftedComplex

/-- If the complexes of isomorphic codes, and of the two sides of each of the three moves on planar
codes, differ by the shift of their crossings, then so do those of codes joined by moves. -/
theorem IsShiftedComplex.of_moves {n : ℕ}
    (hiso : ∀ {b} {D D' : VirtualTangleDiagram b}, D.IsIso D' → IsShiftedComplex n D D')
    (hone : ∀ {b} {D D' : VirtualTangleDiagram b}, D.IsPlanar → D'.IsPlanar →
      D.IsReidemeisterOne D' → IsShiftedComplex n D D')
    (htwo : ∀ {b} {D D' : VirtualTangleDiagram b}, D.IsPlanar → D'.IsPlanar →
      D.IsReidemeisterTwo D' → IsShiftedComplex n D D')
    (hthree : ∀ {b} {D D' : VirtualTangleDiagram b}, D.IsPlanar → D'.IsPlanar →
      D.IsReidemeisterThree D' → IsShiftedComplex n D D')
    {b : ℕ} {D D' : VirtualTangleDiagram b} (h : D.MoveEquiv D') : IsShiftedComplex n D D' :=
  h.induction (r := IsShiftedComplex n)
    ⟨fun E => hiso ⟨rfl, rfl, Equiv.refl _, fun _ => rfl, fun x => by simp⟩,
      IsShiftedComplex.symm, IsShiftedComplex.trans⟩
    (fun _ _ => hiso) (fun _ _ => hone) (fun _ _ => htwo) fun _ _ => hthree

/-- Codes with shifted complexes have complexes that differ by the shift of their crossings for any
markings, and isomorphic ones if the numbers of crossings have one parity. -/
theorem IsShiftedComplex.exists_iso {n b : ℕ} {D D' : VirtualTangleDiagram b}
    (hr : IsShiftedComplex n D D') (μ : Marking D) (μ' : Marking D') :
    ∃ h : D'.isInward = D.isInward,
      Nonempty (μ.tangleComplex n rfl ≅
        ((shiftFunctor n _ (D.numCrossings + D'.numCrossings : ZMod 2)
          0).mapHomotopyCategory (ComplexShape.up ℤ)).obj (μ'.tangleComplex n h)) ∧
      ((D.numCrossings : ZMod 2) = D'.numCrossings →
        Nonempty (μ.tangleComplex n rfl ≅ μ'.tangleComplex n h)) := by
  obtain ⟨h, H⟩ := hr _ rfl
  obtain ⟨i⟩ := H μ μ'
  refine ⟨h, ⟨i⟩, fun hc => ⟨i ≪≫
    shiftComplexesCongr n _ _ (by rw [hc, CharTwo.add_self_eq_zero]) rfl _ ≪≫
      shiftComplexesZero n _ _ _⟩⟩

end Canon.LinkHomology.KhovanovRozansky
