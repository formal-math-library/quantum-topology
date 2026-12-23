import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Cable

/-!
# The lines of a cabled clasp

In a doubled diagram with `j` parallels the clasp has `j + (j + j) + j` lines between its turns, in
four clusters from left to right: those of the left and of the right strand of each of the two
crossings. The outer clusters continue into the box of the cable of the cut diagram, the middle
ones into the turns.

## Main definitions

* `Canon.CutDiagram.DoublePoint`: the points of the picture.
* `Canon.WhiteheadDouble.clusterLine`, `Canon.WhiteheadDouble.boxEnd`
-/

namespace Canon

namespace WhiteheadDouble

variable {j : ℕ}

/-- The number of lines to the left of a cluster. -/
def clusterOffset (j : ℕ) (g h : Fin 2) : ℕ := ![![0, j], ![j + j, j + j + j]] g h

theorem clusterOffset_lt (g h : Fin 2) (p : Fin j) :
    clusterOffset j g h + p < j + (j + j) + j := by
  fin_cases g <;> fin_cases h <;> simp [clusterOffset] <;> omega

/-- The line in place `p` of the cluster at the crossing `g` on the side `h`. -/
noncomputable def clusterLine : (Fin 2 × Fin 2) × Fin j ≃ Fin (j + (j + j) + j) :=
  Equiv.ofBijective (fun x => ⟨clusterOffset j x.1.1 x.1.2 + x.2, clusterOffset_lt _ _ _⟩) <| by
    constructor
    · rintro ⟨⟨g, h⟩, p⟩ ⟨⟨g', h'⟩, p'⟩ e
      have e' := congrArg Fin.val e
      fin_cases g <;> fin_cases h <;> fin_cases g' <;> fin_cases h' <;>
        simp [clusterOffset, Fin.ext_iff] at e' ⊢ <;> omega
    · intro i
      by_cases h₁ : (i : ℕ) < j
      · exact ⟨((0, 0), ⟨i, h₁⟩), Fin.ext (by simp [clusterOffset])⟩
      by_cases h₂ : (i : ℕ) < j + j
      · exact ⟨((0, 1), ⟨i - j, by omega⟩), Fin.ext (by simp [clusterOffset]; omega)⟩
      by_cases h₃ : (i : ℕ) < j + j + j
      · exact ⟨((1, 0), ⟨i - (j + j), by omega⟩), Fin.ext (by simp [clusterOffset]; omega)⟩
      · exact ⟨((1, 1), ⟨i - (j + j + j), by omega⟩), Fin.ext (by simp [clusterOffset]; omega)⟩

/-- The place of a line among all. -/
theorem clusterLine_val (g h : Fin 2) (p : Fin j) :
    (clusterLine ((g, h), p) : ℕ) = clusterOffset j g h + p := rfl

/-- The end of the box at which an outer cluster continues. -/
def boxEnd : Fin 2 × Fin j ≃ Fin (j + 0 + j) where
  toFun x := if x.1 = 0 then ⟨x.2, by omega⟩ else ⟨j + x.2, by omega⟩
  invFun u := if h : (u : ℕ) < j then (0, ⟨u, h⟩) else (1, ⟨u - j, by omega⟩)
  left_inv := fun ⟨e, p⟩ => by fin_cases e <;> simp
  right_inv u := by
    by_cases h : (u : ℕ) < j
    · simp [h]
    · simp [h, Fin.ext_iff]
      omega

/-- The outer line that continues at an end of the box. -/
noncomputable def outerLine (u : Fin (j + 0 + j)) : Fin (j + (j + j) + j) :=
  clusterLine (((boxEnd.symm u).1, (boxEnd.symm u).1), (boxEnd.symm u).2)

end WhiteheadDouble

namespace CutDiagram

variable (K : CutDiagram)

/-- The crossings of the picture: the grids of the cable and the two grids of the clasp. -/
abbrev DoubleCrossing (j : ℕ) : Type :=
  (Fin K.numCrossings × Fin (j + 0 + j) × Fin (j + 0 + j)) ⊕ (Fin 2 × Fin j × Fin j)

/-- The points of the picture, with a box on the lines of the clasp. -/
abbrev DoublePoint (j : ℕ) : Type :=
  ((K.DoubleCrossing j × Fin 4) ⊕ Empty) ⊕ (Fin (j + 0 + j) ⊕ Fin (j + (j + j) + j))

/-- A point of the cable in the picture in which the clasp is in the box. -/
noncomputable def linePoint {j : ℕ} : K.CablePoint (j + 0 + j) → K.DoublePoint j
  | .inl (.inl (x, s)) => .inl (.inl (.inl x, s))
  | .inl (.inr e) => e.elim
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr u) => .inr (.inr (WhiteheadDouble.outerLine u))

end CutDiagram

end Canon
