/-
The group-like elements of the simple roots.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal
import Canon.Lemmas.QuantumGroup.UhBraid.Values

/-!
# The group-like elements of the simple roots
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- On the root lattice, `K_γ` is the unit `e^{t h H_γ}`. -/
theorem rootK_eq_expUnit (γ : I →₀ ℤ) : rootK k C t γ = expUnit (rootH k C t γ) t :=
  Units.ext (rootK_eq_cartanEval k C t γ)

/-- On the root lattice, `H_(n α_i) = (n d_i) • H_i`. -/
theorem rootH_lattice_single (i : I) (n : ℤ) :
    rootH k C t (Finsupp.single i n) = (n * (C.d i : ℤ)) • H k C t i := by
  rw [rootH_eq_sum_zsmul_H, Finsupp.sum_single_index (by rw [zero_mul, zero_smul])]

/-- On the root lattice, `K_(n α_i) = K_i ^ n`. -/
theorem rootK_lattice_single (i : I) (n : ℤ) :
    rootK k C t (Finsupp.single i n) = K k C t i ^ n := by
  rw [rootK_eq_expUnit, rootH_lattice_single, mul_smul, expUnit_zsmul, expUnit_zsmul,
    zpow_natCast, ← expUnit_nsmul_right, ← K_eq_expUnit]

end UhB

end QuantumGroup
