import Canon.Lemmas.Braid.ClosureDiagram.Tail
import Canon.Lemmas.StandardForms.VirtualAlexander.Numbering
import Canon.Lemmas.Virtual.Alexander.CodeDet

/-!
# The block matrix of a diagram and that of a signed Gauss code

The old matrix `Reidemeister.GaussCode.crossingBlocks a b s` has a block for each crossing of a
signed code, on the passages through the crossings.  The official matrix
`StandardForms.VirtualAlexander.crossingBlocks X ν s t` has a block for each numbered crossing of a
virtual link diagram, on the numbered short arcs.  The official matrix is the old one at the signs
of the diagram and at `s⁻¹`, `t⁻¹`, with the passages renamed.  Every old matrix with finitely many
crossings is of this form.

## Main results

* `SharedLemmas.crossingBlocks_eq_submatrix`: the official matrix is an old one.
* `SharedLemmas.exists_crossingBlocks_eq_submatrix`: every old one with finitely many crossings is an
  official one.
-/

open Reidemeister StandardForms.VirtualAlexander Virtual

namespace SharedLemmas

variable {R : Type*} [CommRing R]

/-- The official matrix of a diagram is the old matrix at the signs of its crossings and at the
inverses of the two units, when each short arc is named by the passage that it enters. -/
theorem crossingBlocks_eq_submatrix (X : OrientedDiagram) {n : ℕ} (ν : Numbering X n) (s t : Rˣ) :
    crossingBlocks X ν s t =
      (GaussCode.crossingBlocks s⁻¹ t⁻¹ fun c : X.ClassicalCrossing =>
        decide (X.code.sign X.orientation c = 1)).submatrix (shortArc X ν) (shortArc X ν) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rcases eq_or_ne i j with rfl | hij
  · by_cases hp : X.code.sign X.orientation (ν i) = 1 <;> fin_cases x <;> fin_cases y <;>
      simp [crossingBlocks, GaussCode.crossingBlocks, GaussCode.signUnit, shortArc, IsPositiveAt,
        hp, mul_comm]
  · simp [crossingBlocks, GaussCode.crossingBlocks, shortArc, hij]

/-- Every old matrix with finitely many crossings is the official matrix of a diagram with these
signs, the closure of a braid on two strands. -/
theorem exists_crossingBlocks_eq_submatrix {C : Type*} [Fintype C] [DecidableEq C] (a b : Rˣ)
    (s : C → Bool) : ∃ (X : OrientedDiagram) (ν : Numbering X (Fintype.card C))
      (e : Fin (Fintype.card C) × Fin 2 ≃ C × Bool),
        crossingBlocks X ν a⁻¹ b⁻¹ = (GaussCode.crossingBlocks a b s).submatrix e e := by
  let f := (Fintype.equivFin C).symm
  let w : List (Fin (2 - 1) × Bool) := List.ofFn fun i => (0, s (f i))
  let X : OrientedDiagram := ⟨⟨Braid.closureDiagram w, fun _ => false, by simp⟩,
    Braid.closureOrientation w⟩
  have hw : Fintype.card C = w.length := List.length_ofFn.symm
  let ν : Numbering X (Fintype.card C) :=
    (finCongr hw).trans (Equiv.subtypeUnivEquiv fun _ => rfl).symm
  have hν i : decide (X.code.sign X.orientation (ν i) = 1) = s (f i) := by
    refine (Bool.decide_congr (Braid.sign_closureOrientation_eq_one_iff w (ν i).1)).trans ?_
    rw [Bool.decide_eq_true]
    exact congrArg Prod.snd (List.get_ofFn _ _)
  refine ⟨X, ν, (Equiv.ofBijective _ (bijective_shortArc X ν)).trans
    ((ν.symm.trans f).prodCongr (Equiv.refl Bool)), ?_⟩
  rw [crossingBlocks_eq_submatrix, inv_inv, inv_inv]
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [GaussCode.crossingBlocks, shortArc, hν]

end SharedLemmas
