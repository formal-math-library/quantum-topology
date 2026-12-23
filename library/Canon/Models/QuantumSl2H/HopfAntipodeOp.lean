import Canon.Models.QuantumSl2H.HopfCounit

noncomputable section

open PowerSeries MulOpposite

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace HopfAux

open Completed

/-- `Uᵐᵒᵖ⟦h⟧`. -/
abbrev UUo : Type := PowerSeries Uᵐᵒᵖ

/-- Coefficientwise `unop : Uᵐᵒᵖ⟦h⟧ → 𝕌`. -/
def unopS (p : UUo) : UU := mk fun n => unop (coeff n p)

/-- Coefficientwise `op : 𝕌 → Uᵐᵒᵖ⟦h⟧`. -/
def opS (p : UU) : UUo := mk fun n => op (coeff n p)

@[simp] theorem coeff_unopS (p : UUo) (n : ℕ) : coeff n (unopS p) = unop (coeff n p) :=
  coeff_mk _ _

@[simp] theorem coeff_opS (p : UU) (n : ℕ) : coeff n (opS p) = op (coeff n p) :=
  coeff_mk _ _

@[simp] theorem unopS_opS (p : UU) : unopS (opS p) = p := by ext n; simp

@[simp] theorem opS_unopS (p : UUo) : opS (unopS p) = p := by ext n; simp

theorem unopS_injective : Function.Injective unopS := fun a b h => by
  rw [← opS_unopS a, h, opS_unopS]

theorem unopS_add (a b : UUo) : unopS (a + b) = unopS a + unopS b := by ext n; simp

theorem unopS_mul (a b : UUo) : unopS (a * b) = unopS b * unopS a := by
  ext n
  rw [coeff_unopS, coeff_mul, coeff_mul, Finset.unop_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

theorem unopS_C (u : Uᵐᵒᵖ) : unopS (C u) = C (unop u) := by
  ext n
  simp only [coeff_unopS, coeff_C]
  split_ifs <;> simp

theorem unopS_algebraMap (q : ℚ) : unopS (algebraMap ℚ UUo q) = algebraMap ℚ UU q := by
  rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, unopS_C]
  rfl

/-- `unopS` as a `ℚ`-algebra isomorphism onto `𝕌ᵐᵒᵖ`. -/
def unopA : UUo ≃ₐ[ℚ] UUᵐᵒᵖ where
  toFun p := op (unopS p)
  invFun p := opS (unop p)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' a b := by simp [unopS_mul]
  map_add' a b := by simp [unopS_add]
  commutes' q := by simp [unopS_algebraMap, MulOpposite.algebraMap_apply]

theorem unopA_apply (p : UUo) : unopA p = op (unopS p) := rfl

theorem unopS_eq (p : UUo) : unopS p = unop (unopA p) := rfl

theorem unopS_neg (a : UUo) : unopS (-a) = -unopS a := by
  rw [unopS_eq, map_neg, unop_neg, ← unopS_eq]

theorem unopS_sub (a b : UUo) : unopS (a - b) = unopS a - unopS b := by
  rw [unopS_eq, map_sub, unop_sub, ← unopS_eq, ← unopS_eq]

theorem unopS_one : unopS 1 = 1 := by rw [unopS_eq, map_one, unop_one]

theorem unopS_ofNat (n : ℕ) [n.AtLeastTwo] : unopS (OfNat.ofNat n) = OfNat.ofNat n := by
  rw [unopS_eq, map_ofNat, unop_ofNat]

theorem unopS_pow (a : UUo) (n : ℕ) : unopS (a ^ n) = unopS a ^ n := by
  rw [unopS_eq, map_pow, unop_pow, ← unopS_eq]

theorem unopS_smul (c : ℚ⟦X⟧) (p : UUo) :
    letI := Completed.psAlgebra Uᵐᵒᵖ; unopS (c • p) = c • unopS p := by
  let := Completed.psAlgebra Uᵐᵒᵖ
  rw [smul_def', unopS_mul]
  have h : unopS (PowerSeries.map (algebraMap ℚ Uᵐᵒᵖ) c) = algebraMap ℚ⟦X⟧ UU c := by
    ext n; simp [coeff_map]; rfl
  rw [h, ← Algebra.commutes, ← Algebra.smul_def]

/-- `unopS` as a `ℚ⟦h⟧`-linear map. -/
def unopL : letI := Completed.psAlgebra Uᵐᵒᵖ; UUo →ₗ[ℚ⟦X⟧] UU :=
  letI := Completed.psAlgebra Uᵐᵒᵖ
  { toFun := unopS
    map_add' := unopS_add
    map_smul' := unopS_smul }

theorem unop_aeval {A : Type*} [Ring A] [Algebra ℚ A] (a : Aᵐᵒᵖ) (p : Polynomial ℚ) :
    unop (Polynomial.aeval a p) = Polynomial.aeval (unop a) p := by
  simp [Polynomial.aeval_eq_sum_range, Finset.unop_sum]

theorem unopS_aeval (y : UUo) (p : Polynomial ℚ) :
    unopS (Polynomial.aeval y p) = Polynomial.aeval (unopS y) p := by
  rw [unopS_eq, ← Polynomial.aeval_algHom_apply, unop_aeval, ← unopS_eq]

theorem unopS_substP (P : (Polynomial ℚ)⟦X⟧) (y : UUo) :
    unopS (substP P y) = substP P (unopS y) := by
  ext n
  simp only [substP, coeff_unopS, coeff_mk, Finset.unop_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← coeff_unopS, unopS_aeval]

theorem unopS_map {R : Type*} [Semiring R] (f : R →+* Uᵐᵒᵖ) (g : R →+* U)
    (h : ∀ r, unop (f r) = g r) (P : R⟦X⟧) : unopS (PowerSeries.map f P) = PowerSeries.map g P := by
  ext n; simp [coeff_map, h]

end HopfAux

end UhSl2
