import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.Assembly

/-!
# The homology of a braid does not depend on the choices

## Main results

* `OblomkovRozansky.nonempty_braidHomology_equiv_of_mk_eq`: the homology of a word depends only on
  its braid, not on the unit and the crossings that are chosen.
-/

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky

variable {n : ℕ} {U U' : MixedFactorization (configurationSpace n 2) (potential n)}
  {P P' N N' : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}

/-- Two units are isomorphic up to homotopy. -/
private theorem nonempty_iso_of_units (hU : IsUnitFactorization U) (hU' : IsUnitFactorization U') :
    Nonempty ((homotopyClass n).obj U ≅ (homotopyClass n).obj U') :=
  (exists_isInvariantPresentation_unitRow n).elim fun _ h => hU.nonempty_iso hU'
    (row := fun a => ⟨unitRow a, unitRow_mem a⟩) unitRowWeight_scalingElement
    (fun g => by simp [unitBottom]) (fun a g => by simp [unitRowWeight]) h
    (potential_mem_leftInvariants n)

/-- Two crossings of the same strands and the same sign are isomorphic up to homotopy. -/
private theorem nonempty_iso_of_crossings (hP : ∀ i, IsPositiveCrossing i (P i))
    (hP' : ∀ i, IsPositiveCrossing i (P' i)) (hN : ∀ i, IsNegativeCrossing i (N i))
    (hN' : ∀ i, IsNegativeCrossing i (N' i)) (a : Fin (n - 1) × Bool) :
    Nonempty ((homotopyClass n).obj (if a.2 then P a.1 else N a.1) ≅
      (homotopyClass n).obj (if a.2 then P' a.1 else N' a.1)) := by
  obtain ⟨i, b⟩ := a
  obtain ⟨_, h⟩ := exists_isInvariantPresentation_crossingRow i
  cases b
  · exact (hN i).nonempty_iso (hN' i) (row := fun a => ⟨crossingRow i a, crossingRow_mem i a⟩)
      (crossingRowWeight_scalingElement i) (fun g => by simp [crossingBottom, unitBottom])
      (fun a g => by simp [crossingRowWeight, unitRowWeight]) h (potential_mem_leftInvariants n)
  · exact (hP i).nonempty_iso (hP' i) (row := fun a => ⟨crossingRow i a, crossingRow_mem i a⟩)
      (crossingRowWeight_scalingElement i)
      (fun g => by simp [positiveBottom, crossingBottom, unitBottom])
      (fun a g => by simp [crossingRowWeight, unitRowWeight]) h (potential_mem_leftInvariants n)

/-- **The homology `ℍ^k` of a braid is well defined**: two words of one braid have the same
homology, whatever unit and crossings with the printed rows are chosen for each. -/
theorem nonempty_braidHomology_equiv_of_mk_eq (hU : IsUnitFactorization U)
    (hU' : IsUnitFactorization U') (hP : ∀ i, IsPositiveCrossing i (P i))
    (hP' : ∀ i, IsPositiveCrossing i (P' i)) (hN : ∀ i, IsNegativeCrossing i (N i))
    (hN' : ∀ i, IsNegativeCrossing i (N' i)) {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (BraidHomology U P N w k q t ε ≃ₗ[ℂ] BraidHomology U' P' N' w' k q t ε) := by
  obtain ⟨e⟩ := Markov.nonempty_braidHomology_conjugate hU hP hN (γ := 1) (w := w) (w' := w')
    (by rw [h, one_mul, inv_one, mul_one]) k q t ε
  suffices Nonempty ((homotopyClass n).obj (braidFactorization U P N w') ≅
      (homotopyClass n).obj (braidFactorization U' P' N' w')) from
    this.elim fun f => (nonempty_closureHomology_of_iso f k q t ε).map e.trans
  clear e h
  induction w' with
  | nil => exact nonempty_iso_of_units hU hU'
  | cons a v ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨g⟩ := nonempty_iso_of_crossings hP hP' hN hN' a
    exact ⟨(convolution n).mapIso (g.prod f)⟩

end OblomkovRozansky
