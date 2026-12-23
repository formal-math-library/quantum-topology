import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Canon.RepresentationTheory.QuantumGroup.SixJ.Racah

/-!
# The tetrahedral coefficient: the two definitions agree

The coefficient of six colours at a unit `q` of `ℂ` is defined twice. The two are the same number
for every `q` and all six natural numbers, admissible or not:
`SharedLemmasB.TetrahedralCoefficient.tetrahedralCoefficient_eq`.
-/

namespace SharedLemmasB.TetrahedralCoefficient

open QuantumGroup

/-- The tetrahedral coefficient at `A ^ 2` is that of the Turaev–Viro state sums at `A`. -/
theorem tetrahedralCoefficient_sq (A : ℂˣ) (i j k l m n : ℕ) :
    QuantumGroup.tetrahedralCoefficient (A ^ 2) i j k l m n = TuraevViro.tet A i j k l m n := by
  simp only [QuantumGroup.tetrahedralCoefficient, sixJSymbol, racahSum, TuraevViro.tet,
    racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, balancedFactorial_eq_qFactorial, min_assoc]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The two tetrahedral coefficients are equal at every unit and for all six colours. -/
theorem tetrahedralCoefficient_eq (q : ℂˣ) (i j k l m n : ℕ) :
    QuantumGroup.tetrahedralCoefficient q i j k l m n =
      Canon.tetrahedralCoefficient q i j k l m n := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a ^ 2 = q := ⟨_, Complex.cpow_nat_inv_pow (q : ℂ) two_ne_zero⟩
  have ha0 : a ≠ 0 := fun h => q.ne_zero (by rw [← ha, h, zero_pow two_ne_zero])
  obtain rfl : Units.mk0 a ha0 ^ 2 = q := Units.ext (by simpa using ha)
  rw [tetrahedralCoefficient_sq, TuraevViro.tet_eq_other]

end SharedLemmasB.TetrahedralCoefficient
