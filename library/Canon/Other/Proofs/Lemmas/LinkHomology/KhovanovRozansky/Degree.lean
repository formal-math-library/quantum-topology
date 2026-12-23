import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ColumnGrading
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Cube

/-!
# Quantum degrees in the cube

The differential of each factorization has degree `n + 1` and changes the parity, and the cube
differential has bidegree `(1, 0)`: the shifts of the two ends of an edge absorb the degree one
of `χ₀` and `χ₁`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D : LinkDiagram} {n : ℕ}

lemma mem_resolutionPart {s : Finset (Fin D.numCrossings)} {p : ZMod 2} {j : ℤ}
    {f : ResolutionChain D} : f ∈ resolutionPart D n s p j ↔
      ∀ S, ((S.card : ZMod 2) ≠ p → f S = 0) ∧
        HasDegree (f S) (j - basisDegree D n s S) :=
  mem_columnPart

lemma hasDegree_cornerVariable (c : Fin D.numCrossings) (k : Fin 4) :
    HasDegree (cornerVariable D c k) 2 :=
  HasDegree.var _

lemma hasDegree_rows (s : Finset (Fin D.numCrossings)) (r : Fin (numRows D)) :
    HasDegree (resolutionFirst D n s r) (n + 1 - rowDegree D n s r) ∧
      HasDegree (resolutionSecond D s r) (n + 1 + rowDegree D n s r) := by
  induction r using Fin.addCases with
  | right f =>
    simp only [resolutionFirst, resolutionSecond, rowDegree, Fin.append_right]
    exact ⟨(hasDegree_arcPolynomial (HasDegree.var _) (HasDegree.var _) n).congr (by ring),
      HasDegree.zero _⟩
  | left r =>
    simp only [resolutionFirst, resolutionSecond, rowDegree, Fin.append_left]
    set c := (finProdFinEquiv.symm r).1
    set u := (finProdFinEquiv.symm r).2
    have H := hasDegree_cornerVariable (D := D) c
    by_cases hc : c ∈ s
    · obtain hu | hu : u = 0 ∨ u = 1 := by omega
      all_goals simp [hc, hu, wideEdgeFirst, wideEdgeSecond]
      · exact ⟨(hasDegree_powerSumDiffSum ((H 0).add (H 1)) ((H 2).add (H 3))
          (((H 0).mul (H 1)).congr rfl) (n + 1)).congr (by push_cast; ring),
          (((H 0).add (H 1)).sub (H 2) |>.sub (H 3)).congr (by ring)⟩
      · exact ⟨(hasDegree_powerSumDiffProd ((H 2).add (H 3)) (((H 0).mul (H 1)).congr rfl)
          (((H 2).mul (H 3)).congr rfl) (n + 1)).congr (by push_cast; ring),
          (((H 0).mul (H 1)).sub ((H 2).mul (H 3))).congr (by ring)⟩
    · obtain hu | hu : u = 0 ∨ u = 1 := by omega
      all_goals simp [hc, hu]
      · exact ⟨(hasDegree_arcPolynomial (H 0) (H 3) n).congr (by ring),
          ((H 0).sub (H 3)).congr (by ring)⟩
      · exact ⟨(hasDegree_arcPolynomial (H 1) (H 2) n).congr (by ring),
          ((H 1).sub (H 2)).congr (by ring)⟩

/-- The differential of a resolution has degree `n + 1` and changes the parity. -/
theorem resolutionDifferential_mem_part (s : Finset (Fin D.numCrossings)) {p : ZMod 2} {j : ℤ}
    {f : ResolutionChain D} (hf : f ∈ resolutionPart D n s p j) :
    resolutionDifferential D n s f ∈ resolutionPart D n s (p + 1) (j + (n + 1)) :=
  koszulDifferential_mem_columnPart (fun i => (hasDegree_rows s i).1)
    (fun i => (hasDegree_rows s i).2) hf

lemma resolutionBoundaries_le (s : Finset (Fin D.numCrossings)) (j : ℤ) :
    resolutionBoundaries D n s j ≤ resolutionCycles D n s j := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨?_, resolutionDifferential_sq D n s g⟩
  have := resolutionDifferential_mem_part s hg
  rwa [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero, sub_add_cancel] at this

end Canon.LinkHomology.KhovanovRozansky
