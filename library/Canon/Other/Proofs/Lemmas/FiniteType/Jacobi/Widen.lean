import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class
import Canon.Other.Proofs.FiniteType.Jacobi.Product

/-!
# Closed diagrams among mixed ones, and stacking on link relations

A diagram without legs may be read with any colours; stacking one on top carries link relations to
link relations.
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

variable {X : Skeleton} {C : Type*}

namespace JacobiDiagram

/-- A diagram without legs, read with colours in `C`. -/
def widen (D : JacobiDiagram X Empty) (C : Type*) : JacobiDiagram X C :=
  { D with colour := fun j => (D.colour j).elim }

theorem numLegs_eq_zero (D : JacobiDiagram X Empty) : D.numLegs = 0 :=
  Nat.eq_zero_of_not_pos fun h => (D.colour ⟨0, h⟩).elim

theorem widen_mergePoints (D : JacobiDiagram X Empty) (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) :
    (D.mergePoints x p hp).widen C = (D.widen C).mergePoints x p hp := by
  have hend : ∀ e, (D.widen C).mergeEnd x p hp e = D.mergeEnd x p hp e := by
    rintro ((⟨w, i⟩ | ⟨y, j⟩ | c) | i) <;> rfl
  refine ext_of_mate rfl (funext fun a => ?_)
  obtain ⟨e, rfl⟩ := (D.mergeEnd_bijective x p hp).2 a
  refine (D.mate_mergePoints x p hp e).trans ?_
  refine ((hend _).symm.trans ((D.widen C).mate_mergePoints x p hp e).symm).trans ?_
  exact congrArg _ (hend e)

/-- An isomorphism stays one when the diagrams are read with other colours. -/
def Iso.widen {D D' : JacobiDiagram X Empty} (i : D.Iso D') : (D.widen C).Iso (D'.widen C) :=
  { i with colour_comp := fun j => (D.colour j).elim }

set_option backward.isDefEq.respectTransparency false in
/-- Stacking a diagram without legs commutes with grafting. -/
theorem stack_graft {m : ℕ} (D E : JacobiDiagram (Skeleton.strands m) C) (hD : D.numLegs = 0)
    (a b : Fin E.numLegs) (hab : b ≠ a) :
    Nonempty ((D.stack (E.graft a b hab)).Iso
      ((D.stack E).graft (a.natAdd D.numLegs) (b.natAdd D.numLegs)
        (fun h => hab (by simpa [Fin.ext_iff] using h)))) := by
  refine ⟨Iso.ofParam (finCongr (Nat.add_assoc D.numVertices E.numVertices 1).symm) rfl
    (finCongr (show D.numLegs + (E.numLegs - 1) = D.numLegs + E.numLegs - 1 by omega))
    (fun j => ?_) (Sum.map D.mate (Sum.map E.mate Fin.rev))
    (D.stackEnd (E.graft a b hab) ∘ Sum.map id (E.graftEnd a b hab))
    ((D.stackEnd_bijective _).2.comp (Function.surjective_id.sumMap
      (E.graftEnd_bijective a b hab).2))
    (fun x => (D.stack E).graftEnd (a.natAdd D.numLegs) (b.natAdd D.numLegs)
      (fun h => hab (by simpa [Fin.ext_iff] using h))
      (match x with
        | .inl d => .inl (D.stackEnd E (.inl d))
        | .inr (.inl d) => .inl (D.stackEnd E (.inr d))
        | .inr (.inr i) => .inr i))
    (fun x => ?_) (fun x => ?_) (fun x => ?_)⟩
  · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · exact absurd j.2 (by omega)
    · show Fin.append D.colour E.colour ⟨_, _⟩ = Fin.append D.colour (E.graft a b hab).colour _
      rw [finSumFinEquiv_apply_right, Fin.append_right]
      refine (congrArg (Fin.append D.colour E.colour) (Fin.ext ?_)).trans (Fin.append_right _ _
        ⟨if (j : ℕ) < a then j else j + 1, by
          have : (j : ℕ) < E.numLegs - 1 := j.2
          split_ifs <;> omega⟩)
      simp [hD]
  · refine (D.mate_stack _ _).trans (congrArg _ ?_)
    rcases x with x | x
    · rfl
    · exact congrArg Sum.inr (E.mate_graft a b hab x)
  · refine ((D.stack E).mate_graft _ _ _ _).trans (congrArg _ ?_)
    rcases x with x | x | x
    · exact congrArg Sum.inl (D.mate_stack E (.inl x))
    · exact congrArg Sum.inl (D.mate_stack E (.inr x))
    · rfl
  · apply endVal_injective
    have hP : (E.graft a b hab).numPoints = E.numPoints := rfl
    rcases x with (⟨w, i⟩ | ⟨c, p⟩ | j) | (⟨w, i⟩ | ⟨c, p⟩ | j) | i
    · simp [graftEnd, stackEnd, relabelEnd, endVal]
      rfl
    · simp [graftEnd, stackEnd, relabelEnd, endVal, hP]
    · exact absurd j.2 (by omega)
    · simp [graftEnd, stackEnd, relabelEnd, endVal]
      rfl
    · simp [graftEnd, stackEnd, relabelEnd, endVal]
    · rcases eq_or_ne j a with rfl | hja
      · simp [graftEnd, stackEnd, relabelEnd, endVal]
        rfl
      rcases eq_or_ne j b with rfl | hjb
      · simp [graftEnd, stackEnd, relabelEnd, endVal, hja, Fin.ext_iff, Fin.val_ne_of_ne hja]
        rfl
      · simp [graftEnd, stackEnd, relabelEnd, endVal, hja, hjb, Fin.ext_iff, Fin.val_ne_of_ne hja,
          Fin.val_ne_of_ne hjb, hD]
    · fin_cases i <;> simp [graftEnd, stackEnd, relabelEnd, endVal, hD]
      rfl

end JacobiDiagram

end Canon.FiniteType
