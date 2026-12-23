import Canon.WKnot.ArrowAlexander
import Canon.Lemmas.WKnot.CableWord

/-!
# The polynomial `A(K)` indexed by arrows: lemmas

The arrows of a long Gauss diagram are numbered by the order of their tails. Along this
numbering the determinant `WKnot.LongGaussDiagram.arrowAlexander`, whose matrices are indexed
by the arrows, becomes the determinant `WKnot.LongGaussDiagram.alexander`, whose matrices are
indexed by the numbers of the crossings.
-/

namespace WKnot

namespace LongGaussDiagram

/-- The numbering of the arrows of a diagram by the order of their tails. -/
def arrowEquiv (K : LongGaussDiagram) : Fin K.crossings ≃ K.Arrow where
  toFun i := ⟨K.arrowAt i, K.arrowAt_mem i.2⟩
  invFun a := ⟨a.1.1, by
    have h : a.1.1 ∈ (tails K.word).map Prod.fst := List.mem_map_of_mem a.2
    rw [K.isGaussWord.1] at h
    exact List.mem_range.1 h⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext (K.arrowAt_fst a.2)

/-- The arrow with the number `i` in the numbering of the arrows of a long Gauss diagram `K` is
`K.arrowAt i`. -/
theorem coe_arrowEquiv (K : LongGaussDiagram) (i : Fin K.crossings) :
    (K.arrowEquiv i : ℕ × ℤˣ) = K.arrowAt i :=
  rfl

/-- The place of the tail of the arrow with number `i` is the position of the over passage
of the crossing `i`. -/
theorem tailPlace_arrowEquiv (K : LongGaussDiagram) (i : Fin K.crossings) :
    K.tailPlace (K.arrowEquiv i) = K.position (Sum.inl (i : ℕ)) := by
  have h := idxOf_map_letter K.fst_injOn_arrows_word (mem_tails.1 (K.arrowAt_mem i.2))
  unfold tailPlace position
  convert h.symm using 2
  all_goals first | rfl | (congr 1 <;> exact lawful_beq_subsingleton _ _)

/-- The place of the head of the arrow with number `i` is the position of the under passage
of the crossing `i`. -/
theorem headPlace_arrowEquiv (K : LongGaussDiagram) (i : Fin K.crossings) :
    K.headPlace (K.arrowEquiv i) = K.position (Sum.inr (i : ℕ)) := by
  have h := idxOf_map_letter K.fst_injOn_arrows_word
    (K.valid_word.inr_mem_iff.2 (mem_tails.1 (K.arrowAt_mem i.2)))
  unfold headPlace position
  convert h.symm using 2
  all_goals first | rfl | (congr 1 <;> exact lawful_beq_subsingleton _ _)

/-- The sign of the arrow with number `i` is the sign of the crossing `i`. -/
theorem sign_arrowEquiv (K : LongGaussDiagram) (i : Fin K.crossings) :
    (((K.arrowEquiv i : ℕ × ℤˣ).2 : ℤˣ) : ℤ) = K.sign i :=
  (K.sign_fst (K.arrowAt_mem i.2)).symm

/-- The head of the arrow `j` lies strictly between the ends of the arrow `i` exactly when
the under passage of the crossing `j` is within the span of the crossing `i`. -/
theorem between_arrowEquiv_iff (K : LongGaussDiagram) (i j : Fin K.crossings) :
    (min (K.tailPlace (K.arrowEquiv i)) (K.headPlace (K.arrowEquiv i)) <
        K.headPlace (K.arrowEquiv j) ∧
      K.headPlace (K.arrowEquiv j) <
        max (K.tailPlace (K.arrowEquiv i)) (K.headPlace (K.arrowEquiv i))) ↔ K.InSpan i j := by
  rw [tailPlace_arrowEquiv, headPlace_arrowEquiv, headPlace_arrowEquiv]
  unfold InSpan
  omega

/-- The determinant indexed by the arrows is the determinant for any numbering of the
arrows. -/
theorem arrowAlexander_eq_det_of_equiv {n : ℕ} (K : LongGaussDiagram) (e : Fin n ≃ K.Arrow) :
    K.arrowAlexander = (1 + Matrix.of (fun i j : Fin n =>
        if min (K.tailPlace (e i)) (K.headPlace (e i)) < K.headPlace (e j) ∧
            K.headPlace (e j) < max (K.tailPlace (e i)) (K.headPlace (e i)) then
          (1 : LaurentPolynomial ℤ) else 0) *
      (1 - Matrix.diagonal fun i : Fin n =>
        LaurentPolynomial.T (-((((e i : ℕ × ℤˣ).2 : ℤˣ) : ℤ) *
          if K.tailPlace (e i) < K.headPlace (e i) then 1 else -1)))).det := by
  rw [arrowAlexander, ← Matrix.det_submatrix_equiv_self e]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  refine congrArg₂ (fun a b : LaurentPolynomial ℤ => a + b) ?_ ?_
  · simp [Matrix.one_apply]
  · refine (Fintype.sum_equiv e _ _ fun x => ?_).symm
    simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- The polynomial `A(K)` indexed by the arrows is the Alexander polynomial of the diagram,
whose crossings are numbered in the order of their over passages. -/
theorem arrowAlexander_eq_alexander (K : LongGaussDiagram) : K.arrowAlexander = K.alexander := by
  rw [K.arrowAlexander_eq_det_of_equiv K.arrowEquiv, alexander]
  congr 2
  · refine congrArg₂ (fun a b : Matrix (Fin K.crossings) (Fin K.crossings) (LaurentPolynomial ℤ) =>
      a * b) ?_ ?_
    · refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, Matrix.map_apply, spanMatrix, between_arrowEquiv_iff]
      split_ifs <;> simp
    · congr 2
      funext i
      rw [sign_arrowEquiv, tailPlace_arrowEquiv, headPlace_arrowEquiv]
      rfl

end LongGaussDiagram

end WKnot
