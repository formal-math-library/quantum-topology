/-
The R-matrix `D Θ⁻¹` of the h-adic quantum group over a commutative `ℚ`-algebra is a universal
R-matrix.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChangeRMatrix
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm

/-!
# The universal R-matrix `D Θ⁻¹` over a commutative `ℚ`-algebra

## Main results

* `QuantumGroup.UhB.isUniversalRMatrix_rMatrixOp_of_rat`: if the product `R̃ R̊` along a word is
  a universal R-matrix of the `h`-adic quantum group over the rational numbers at the parameter
  `-1`, then the product `D Θ⁻¹` along that word is a universal R-matrix of the `h`-adic quantum
  group over every commutative `ℚ`-algebra `k` at the parameter `c`, for every unit `c` of `k`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- If the product `R̃ R̊` along a word `w` is a universal R-matrix of the `h`-adic quantum group
over the rational numbers at the parameter `-1`, then the product `D Θ⁻¹` along `w` is a
universal R-matrix of the `h`-adic quantum group of a Cartan datum of finite type over every
commutative `ℚ`-algebra `k` at the parameter `c`, for every unit `c` of `k`. -/
theorem isUniversalRMatrix_rMatrixOp_of_rat (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (hC : C.IsFiniteType) {c : k} (hc : IsUnit c) (w : List I)
    (h₀ : Hadic.IsUniversalRMatrix ℚ (comul ℚ C (-1))
      (rMatrix.quasi ℚ C (-1) w * rMatrix.cartan ℚ C (-1) 1)) :
    Hadic.IsUniversalRMatrix k (comul k C (PowerSeries.C c))
      (rMatrixOp k C (PowerSeries.C c) hC w) := by
  have h := isUniversalRMatrix_of_rat k C hc w h₀
  have e : (PowerSeries.C (-c) : k⟦X⟧) = -PowerSeries.C c := map_neg _ _
  rw [e] at h
  exact isUniversalRMatrix_rMatrixOp_of_neg k C (PowerSeries.C c) hC w h

end UhB

end QuantumGroup
