/-
The quantum Serre relation of two curve operators.
-/
import Canon.Lemmas.WRT.LarsenWang.CurvePair
import Canon.Published3.QuantumGroup.InhomogeneousSerre

/-!
# The quantum Serre relation of two curve operators

`WRT.LarsenWang.SerreRelation` is the relation of the operators of two curves that meet once; it is
the official inhomogeneous quantum Serre relation.

## Main result

* `Published3.Links.serreRelation_iff`
-/

namespace Published3.Links

open WRT.LarsenWang

/-- **The relation of two curve operators** at `A` is the inhomogeneous quantum Serre relation for
`q = A²` and the scalar `-(A² - A⁻²)²`. -/
theorem serreRelation_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (A : ℂˣ)
    (x y : Module.End ℂ V) : SerreRelation A x y ↔
      InhomogeneousSerre (A ^ 2) (-((A : ℂ) ^ 2 - ((A : ℂ) ^ 2)⁻¹) ^ 2) x y := by
  rw [SerreRelation, InhomogeneousSerre, powerValue, powerDiff, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, pow_two x, ← mul_assoc y]
  exact Iff.rfl

end Published3.Links
