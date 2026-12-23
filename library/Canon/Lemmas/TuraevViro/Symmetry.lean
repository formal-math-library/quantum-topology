/-
Symmetries of the trihedral and tetrahedral coefficients.
-/
import Canon.Lemmas.TuraevViro.LevelThreeFactor

/-!
# Symmetries of the coefficients of Kauffman and Lins

The trihedral coefficient does not depend on the order of the three colours, and the tetrahedral
coefficient does not depend on the order of the vertices of the tetrahedron.
-/

namespace TuraevViro

open QuantumGroup

variable {K : Type*} [Field K]

/-- The trihedral coefficient depends only on the multiset of its three colours. -/
theorem theta_congr (A : Kˣ) {i j k i' j' k' : ℕ}
    (h : ({i, j, k} : Multiset ℕ) = {i', j', k'}) : theta A i j k = theta A i' j' k' := by
  have hs : i + j + k = i' + j' + k' := by
    have := congrArg Multiset.sum h
    simpa [Multiset.insert_eq_cons, add_assoc] using this
  rw [theta_eq, theta_eq, h, hs]

/-- The first two columns of a tetrahedral coefficient may be exchanged. -/
theorem tet_swap_columns (A : Kˣ) (i j k l m n : ℕ) :
    tet A j i k m l n = tet A i j k l m n := by
  have h := sixJ_swap_columns A i j k l m n
  simp only [sixJ] at h
  simp only [tet, ← h, Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val]
  rw [show j + i + k = i + j + k by ring, show j + i + m + l = i + j + l + m by ring,
    show k + m + l = k + l + m by ring]
  ring

/-- The columns of a tetrahedral coefficient may be shifted cyclically. -/
theorem tet_cycle_columns (A : Kˣ) (i j k l m n : ℕ) :
    tet A j k i m n l = tet A i j k l m n := by
  have h := sixJ_cycle_columns A i j k l m n
  simp only [sixJ] at h
  simp only [tet, ← h, Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val]
  rw [show j + k + i = i + j + k by ring, show j + n + l = j + l + n by ring,
    show k + m + l = k + l + m by ring, show j + i + m + l = i + j + l + m by ring,
    show k + i + n + l = i + k + l + n by ring]
  ring

/-- The rows of a tetrahedral coefficient may be exchanged in its first two columns. -/
theorem tet_swap_rows (A : Kˣ) (i j k l m n : ℕ) : tet A l m k i j n = tet A i j k l m n := by
  have h := sixJ_swap_rows A i j k l m n
  simp only [sixJ] at h
  simp only [tet, ← h, Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val]
  rw [show l + m + k = k + l + m by ring, show l + j + n = j + l + n by ring,
    show m + i + n = i + m + n by ring, show k + i + j = i + j + k by ring,
    show l + m + i + j = i + j + l + m by ring, show l + k + i + n = i + k + l + n by ring,
    show m + k + j + n = j + k + m + n by ring]
  ring

end TuraevViro
