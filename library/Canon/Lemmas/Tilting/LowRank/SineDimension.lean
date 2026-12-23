/-
Quantum dimensions of the alcove as products of sines.
-/
import Canon.Lemmas.RootSystem.SinWeylProduct
import Canon.Lemmas.Tilting.LowRank.Dimension
import Canon.Lemmas.Tilting.Modular.Alcove
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Quantum dimensions of the alcove as products of sines
-/

universe v

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- For `s = exp(πi/(ℓD))`, `D` the index of a Cartan datum of finite type, the number
`q = s ^ D` is `exp(πi/ℓ)`; here `ℓ = dκ`. -/
theorem coe_zpow_index_eq_exp (hC : C.IsFiniteType) {κ : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    ((s ^ C.index : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I / ((C.lacingNumber * κ : ℕ) : ℂ)) := by
  have hD : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (C.index_pos hC).ne'
  rw [Units.val_zpow_eq_zpow_val, hs, ← Complex.exp_int_mul, Nat.cast_mul, mul_div_assoc',
    mul_comm (C.index : ℂ), mul_div_mul_right _ _ hD]

variable {C}

omit [DecidableEq I] in
/-- The weight `0` lies in the Weyl alcove at `dκ` when `κ` is at least the dual Coxeter
number. -/
theorem zero_mem_alcove_lacingNumber_mul (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) : (0 : I → ℤ) ∈ C.alcove (C.lacingNumber * κ) := by
  rw [CartanDatum.alcove, if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ hC.lacingNumber_pos]
  exact C.zero_mem_alcoveLong hC hκ

variable (C)

/-- **The quantum dimensions of the tilting modules of the alcove.**  At `q = exp(πi/(dκ))`,
the trace of `K_{2ρ}` on an indecomposable tilting module whose highest weight `x` lies in the
Weyl alcove is Weyl's quotient `∏ β > 0, sin(π (β, x + ρ) / ℓ) / sin(π (β, ρ) / ℓ)`,
`ℓ = dκ`. -/
theorem quantumGroupCategory.trace_id_eq_sinWeylDim (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    {x : I → ℤ} (hx : x ∈ C.alcove (C.lacingNumber * κ))
    {T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    quantumGroupCategory.trace C (s ^ C.index) T (𝟙 T) =
      (C.sinWeylDim (C.lacingNumber * κ) x : ℂ) := by
  have hζ := coe_zpow_index_eq_exp C hC.1 hs
  have hord := (orderOf_of_eq_exp C hC hκ hs).2
  have hd : ∀ i, C.d i ∣ C.lacingNumber * κ := fun i =>
    (hC.d_dvd_lacingNumber i).mul_right κ
  have h0 := hC.sinWeylProduct_add_rho_pos hd (zero_mem_alcove_lacingNumber_mul hC hκ)
  rw [zero_add] at h0
  have h := quantumGroupCategory.trace_id_mul_qWeylProduct C hC (s ^ C.index)
    (by rw [hord]; exact hx) hT
  rw [C.qWeylProduct_eq_sinWeylProduct hC.1 hζ, C.qWeylProduct_eq_sinWeylProduct hC.1 hζ] at h
  have h2 : ((2 : ℂ) * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have h0' : (C.sinWeylProduct (C.lacingNumber * κ) C.rho : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h0.ne'
  rw [CartanDatum.sinWeylDim, Complex.ofReal_div, eq_div_iff h0']
  exact mul_left_cancel₀ h2 (by linear_combination h)

end Tilting
