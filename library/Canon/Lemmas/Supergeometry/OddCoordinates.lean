import Canon.Lemmas.Supergeometry.DomainPoints
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Products of odd coordinates

## Main results

* `Supermanifold.oddCoordinate_mul_ne_zero`: the product of two odd coordinates is not zero.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}

/-- The product of two odd coordinates is not zero. -/
theorem oddCoordinate_mul_ne_zero (w : W) {i j : Fin q} (h : i ≠ j) :
    (oddCoordinate i * oddCoordinate j : (superDomain p q W).functions ⊤) ≠ 0 := fun h0 => by
  have h1 : ExteriorAlgebra.ι ℝ (Pi.single i 1 : Fin q → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single j 1) =
    0 := congrFun (congrArg Subtype.val h0) ⟨w.1, w, trivial, rfl⟩
  let d : (Fin q → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ := (Matrix.detRowAlternating (n := Fin 2)).compLinearMap
    (LinearMap.pi ![LinearMap.proj i, LinearMap.proj j])
  have e := ExteriorAlgebra.liftAlternating_apply_ιMulti (R := ℝ)
    (Pi.single 2 d : ∀ n, (Fin q → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ) ![Pi.single i 1, Pi.single j 1]
  rw [ExteriorAlgebra.ιMulti_apply] at e
  simp only [List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, h1, map_zero, Pi.single_eq_same] at e
  simpa [h] using e.trans (Matrix.det_fin_two _)

end Supermanifold

end
