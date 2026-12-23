import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relink
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands

/-!
# Strands side by side

Strands of two boxes are put side by side in one wider box.
-/

noncomputable section

open Set Function

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ}

/-- The strands of `P`, and to their right those of `Q`. -/
def sideBySide (P : Fin m → ℝ → V) (Q : Fin n → ℝ → V) : Fin (m + n) → ℝ → V :=
  Fin.append P fun q z => Q q z + !₂[(m : ℝ), 0, 0]

/-- The strands stay between the first and the last straight one. -/
def IsNarrow (P : Fin m → ℝ → V) : Prop :=
  ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, P p z 0 ∈ Icc (1 : ℝ) m

lemma sideBySide_nil :
    sideBySide (strand ([] : BraidWord m)) (strand ([] : BraidWord n)) =
      strand ([] : BraidWord (m + n)) := by
  funext p z
  refine p.addCases (fun p => ?_) fun q => ?_
  · simp [sideBySide, strand_nil]
  · simp only [sideBySide, Fin.append_right, strand_nil, Fin.val_natAdd]
    ext j
    fin_cases j <;> simp
    ring

/-- The strands of a braid word are narrow. -/
lemma isNarrow_strand (w : BraidWord m) : IsNarrow (strand w) := fun p z _ => by
  simpa [strand] using (strand_mem_box w p (w.length * (1 - z))).1

end Canon.BraidWord
