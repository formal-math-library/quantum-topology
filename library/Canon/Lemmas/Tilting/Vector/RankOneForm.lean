/-
The invariant form in rank one.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The invariant form in rank one

* `QuantumGroup.CartanDatum.index_of_rank_one`: the determinant of the Cartan matrix is `2`.
* `QuantumGroup.CartanDatum.IsSimple.scaledWeightForm_of_rank_one`: for `sl₂` the integer form of
  two weights is their product.
-/

namespace QuantumGroup.CartanDatum

variable {C : CartanDatum (Fin 1)}

/-- The Cartan matrix of rank one is `2`. -/
theorem index_of_rank_one : C.index = 2 :=
  (Matrix.det_fin_one _).trans (C.cartan_diag 0)

/-- For `sl₂` the integer form of two weights is their product. -/
theorem IsSimple.scaledWeightForm_of_rank_one (hC : C.IsSimple) (x y : Fin 1 → ℤ) :
    C.scaledWeightForm x y = x 0 * y 0 := by
  obtain ⟨i, hi⟩ := hC.2.2
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [scaledWeightForm, dotProduct, Matrix.mulVec, Matrix.adjugate_subsingleton, hi]

end QuantumGroup.CartanDatum
