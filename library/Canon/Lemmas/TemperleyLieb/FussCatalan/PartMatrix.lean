/-
The colour matrices of a two-coloured Fuss–Catalan diagram are the matrices of its parts.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.ColourModel
import Canon.Lemmas.TemperleyLieb.FussCatalan.Parts

/-!
# Colour matrices and colour parts

With two colours the matrix of a diagram in one colour is the transposed colouring matrix of its
part of that colour.

## Main results

* `TemperleyLiebB.FussCatalan.mat_eq_colMatrix_part`: this identification.
-/

namespace TemperleyLiebB.FussCatalan

open Sum ColourModel

variable {m n : ℕ} {i : Fin 2}

/-- The colouring of the places that spreads a colouring of the pairs is the colour extension. -/
theorem colRestr_ext_colExt (X : Fin n → Bool) :
    colRestr (n * 2) (ext i (colExt X)) = spread i X := by
  funext y
  have hy : (y : ℕ) / 2 < n := (placePair y).isLt
  simp only [colRestr, ColourModel.ext, spread, colExt_apply X hy]
  rfl

/-- The matrix in one colour is the transposed colouring matrix of the part of that colour. -/
theorem mat_eq_colMatrix_part (D : ColouredDiagram (colour 2) (m * 2) (n * 2))
    (α : Fin n → Bool) (β : Fin m → Bool) :
    mat i n m D.1 α β = (colMatrix Bool (part i D).1 β α : ℤ) := by
  classical
  rw [← markedMatrix_spread]
  unfold mat markedMatrix ColourModel.Rel
  rw [colRestr_ext_colExt, colRestr_ext_colExt]
  have hsupp : ∀ {d : ℕ} (X : Fin d → Bool) (x : Fin (d * 2)),
      decide (colour 2 (x : ℕ) = i) = false → spread i X x = false :=
    fun X x hx => if_neg (by simpa using hx)
  by_cases h : Compat D.1.1 (Sum.elim (spread i β) (spread i α))
  · rw [if_pos h, if_pos ⟨h, hsupp β, hsupp α⟩]
    rfl
  · rw [if_neg h, if_neg fun h' => h h'.1]
    rfl

end TemperleyLiebB.FussCatalan
