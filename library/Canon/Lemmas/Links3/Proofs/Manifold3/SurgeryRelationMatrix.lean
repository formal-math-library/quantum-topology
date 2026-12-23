import Canon.Lemmas.Manifold3.RationalSurgeryHomology
import Canon.Published3.Manifold3.SurgeryRelationMatrix

/-!
# The relation matrix of a rational surgery in the proofs and officially

In the proofs the coefficients of a surgery are read in the coordinates of a tube of the link, whose
parallels may link their components. Officially the coefficient `p / q` is the slope `p μ + q λ` for
the preferred longitude `λ`. The two relation matrices agree after this change of coordinates.

## Main results

* `surgeryRelationMatrix_eq`: the matrices for all tubes.
* `surgeryRelationMatrix_eq_of_preferred`: they are equal for tubes with preferred parallels.
-/

open scoped Manifold

namespace Published3.Links.SurgeryRelationMatrix

variable {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The relation matrix of a surgery.** If the parallel `λ'` of a component in the tube has the
linking number `f` with it, then `λ' = λ + f μ`, so that the slope `p μ + q λ'` has the coefficient
`(p + q f) / q`. -/
theorem surgeryRelationMatrix_eq (T : Knot.Tube L) (p q : Fin n → ℤ) :
    Manifold3.surgeryRelationMatrix T p q =
      surgeryRelationMatrix L (fun i => p i + q i * (T.corePair i).sphereLinkingNumber 0 1) q := by
  ext i j
  rw [Manifold3.surgeryRelationMatrix_apply, surgeryRelationMatrix, Knot.Link.linkingMatrix,
    Matrix.of_apply, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact zero_add _

/-- The relation matrices are equal when the parallels in the tube are the preferred ones. -/
theorem surgeryRelationMatrix_eq_of_preferred {T : Knot.Tube L}
    (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = 0) (p q : Fin n → ℤ) :
    Manifold3.surgeryRelationMatrix T p q = surgeryRelationMatrix L p q := by
  simp [surgeryRelationMatrix_eq, hT]

end Published3.Links.SurgeryRelationMatrix
