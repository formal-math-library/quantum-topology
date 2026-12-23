import Canon.Algebra.Central.Simple
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.SimpleRing.Matrix

namespace NT.Witnesses.Algebra.Central.Simple

/-- The matrix algebra `M_2(ℚ)` of `2 × 2` rational matrices is a central simple `ℚ`-algebra:
finite-dimensional (of dimension `4`), with centre the scalar matrices `ℚ`, and simple. -/
theorem isCentralSimple_M2 :
    Algebra.IsCentralSimple ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The subring `M_2(ℤ) ⊆ M_2(ℚ)` of integral matrices: the image of entrywise `ℤ → ℚ`. -/
def intMatrices : Subring (Matrix (Fin 2) (Fin 2) ℚ) :=
  ((Int.castRingHom ℚ).mapMatrix : Matrix (Fin 2) (Fin 2) ℤ →+* _).range

/-- The integral matrices `M_2(ℤ)` are `ℤ`-linearly equivalent to `intMatrices`. -/
noncomputable def intMatricesEquiv : Matrix (Fin 2) (Fin 2) ℤ ≃ₗ[ℤ] intMatrices :=
  LinearEquiv.ofBijective
    (((Int.castRingHom ℚ).mapMatrix : Matrix (Fin 2) (Fin 2) ℤ →+* _).rangeRestrict.toIntAlgHom
      |>.toLinearMap)
    ⟨fun a b hab => by
      have h := congrArg Subtype.val hab
      ext i j
      have := congrFun (congrFun h i) j
      simpa using this,
     fun x => by
      obtain ⟨a, ha⟩ := x.2
      exact ⟨a, Subtype.ext ha⟩⟩

/-- The integral matrices `M_2(ℤ)` form an order in `M_2(ℚ)`: a finitely generated
`ℤ`-module of `ℤ`-rank `4 = dim_ℚ M_2(ℚ)` (indeed the standard maximal order). -/
theorem isOrder_intMatrices : intMatrices.IsOrder :=
  ⟨Module.Finite.equiv intMatricesEquiv, by
    rw [← intMatricesEquiv.finrank_eq, Module.finrank_matrix, Module.finrank_matrix,
      Module.finrank_self, Module.finrank_self]⟩

end NT.Witnesses.Algebra.Central.Simple
