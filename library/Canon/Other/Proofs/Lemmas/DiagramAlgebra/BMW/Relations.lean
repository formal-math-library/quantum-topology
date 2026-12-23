import Canon.Other.Proofs.DiagramAlgebra.BMWAlgebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Relations in the BMW algebra

The defining relations, and first consequences of them, in a form indexed by natural numbers.
-/

noncomputable section

namespace Canon.BMWAlgebra

universe u

variable {R : Type u} [CommRing R] (p : BMWParameters R) {n : ℕ}

/-- The crossing with a natural number as index; one outside the range. -/
def gNat (n i : ℕ) : (BMWAlgebra p n)ˣ := if h : i < n - 1 then g p ⟨i, h⟩ else 1

/-- The cup-cap with a natural number as index; zero outside the range. -/
def eNat (n i : ℕ) : BMWAlgebra p n := if h : i < n - 1 then e p ⟨i, h⟩ else 0

variable {p}

theorem gNat_of_lt {i : ℕ} (h : i < n - 1) : gNat p n i = g p ⟨i, h⟩ := dif_pos h

theorem eNat_of_lt {i : ℕ} (h : i < n - 1) : eNat p n i = e p ⟨i, h⟩ := dif_pos h

theorem gNat_fin (i : Fin (n - 1)) : gNat p n i = g p i := gNat_of_lt i.isLt

variable {i j : ℕ}

theorem gNat_braid (h : i + 1 = j) (hj : j < n - 1) :
    (gNat p n i : BMWAlgebra p n) * gNat p n j * gNat p n i =
      (gNat p n j : BMWAlgebra p n) * gNat p n i * gNat p n j := by
  have hi : i < n - 1 := by omega
  rw [gNat_of_lt hi, gNat_of_lt hj, ← Units.val_mul, ← Units.val_mul, braid _ _ h]
  simp

theorem gNat_commute (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Commute (gNat p n i : BMWAlgebra p n) (gNat p n j) := by
  by_cases hi : i < n - 1
  · by_cases hj : j < n - 1
    · rw [gNat_of_lt hi, gNat_of_lt hj, commute_iff_eq, ← Units.val_mul, g_comm _ _ h,
        Units.val_mul]
    · simp [gNat, hj]
  · simp [gNat, hi]

theorem gNat_commute_eNat (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Commute (gNat p n i : BMWAlgebra p n) (eNat p n j) := by
  by_cases hi : i < n - 1
  · by_cases hj : j < n - 1
    · rw [gNat_of_lt hi, eNat_of_lt hj]
      simpa [g, e, of, commute_iff_eq] using
        mk_rel (BMWRel.g_e_comm (p := p) ⟨i, hi⟩ ⟨j, hj⟩ h)
    · simp [eNat, hj]
  · simp [gNat, hi]

theorem eNat_commute (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Commute (eNat p n i) (eNat p n j) := by
  by_cases hi : i < n - 1
  · by_cases hj : j < n - 1
    · rw [eNat_of_lt hi, eNat_of_lt hj]
      simpa [e, of, commute_iff_eq] using mk_rel (BMWRel.e_comm (p := p) ⟨i, hi⟩ ⟨j, hj⟩ h)
    · simp [eNat, hj]
  · simp [eNat, hi]

theorem gNat_add_inv (hi : i < n - 1) :
    (gNat p n i : BMWAlgebra p n) + ↑(gNat p n i)⁻¹ = p.z • (1 + eNat p n i) := by
  rw [gNat_of_lt hi, eNat_of_lt hi, g_add_inv]

theorem gInv_eq (hi : i < n - 1) :
    (↑(gNat p n i)⁻¹ : BMWAlgebra p n) = p.z • (1 + eNat p n i) - gNat p n i := by
  rw [← gNat_add_inv hi]; abel

theorem gNat_mul_eNat (hi : i < n - 1) :
    (gNat p n i : BMWAlgebra p n) * eNat p n i = (↑p.a⁻¹ : R) • eNat p n i := by
  rw [gNat_of_lt hi, eNat_of_lt hi, g_mul_e]

theorem gNat_sq (hi : i < n - 1) :
    (gNat p n i : BMWAlgebra p n) * gNat p n i =
      p.z • (gNat p n i : BMWAlgebra p n) + (p.z * ↑p.a⁻¹) • eNat p n i - 1 := by
  have h := congrArg ((gNat p n i : BMWAlgebra p n) * ·) (gNat_add_inv (p := p) hi)
  simp only [mul_add, Units.mul_inv, mul_smul_comm, mul_one, gNat_mul_eNat hi, smul_add,
    smul_smul] at h
  rw [← h]; abel

section

variable (h : i + 1 = j ∨ j + 1 = i) (hi : i < n - 1) (hj : j < n - 1)
include h hi hj

theorem eNat_mul_eNat_mul_eNat : eNat p n i * eNat p n j * eNat p n i = eNat p n i := by
  rw [eNat_of_lt hi, eNat_of_lt hj]
  simpa [e, of] using mk_rel (BMWRel.e_mul_e_mul_e (p := p) ⟨i, hi⟩ ⟨j, hj⟩ h)

theorem gNat_mul_gNat_mul_eNat :
    (gNat p n i : BMWAlgebra p n) * gNat p n j * eNat p n i = eNat p n j * eNat p n i := by
  rw [gNat_of_lt hi, gNat_of_lt hj, eNat_of_lt hi, eNat_of_lt hj]
  simpa [g, e, of] using mk_rel (BMWRel.g_mul_g_mul_e (p := p) ⟨i, hi⟩ ⟨j, hj⟩ h)

theorem eNat_mul_gNat_mul_gNat :
    eNat p n i * (gNat p n j : BMWAlgebra p n) * gNat p n i = eNat p n i * eNat p n j := by
  rw [gNat_of_lt hi, gNat_of_lt hj, eNat_of_lt hi, eNat_of_lt hj]
  simpa [g, e, of] using mk_rel (BMWRel.e_mul_g_mul_g (p := p) ⟨i, hi⟩ ⟨j, hj⟩ h)

theorem eNat_mul_gNat_mul_eNat :
    eNat p n i * (gNat p n j : BMWAlgebra p n) * eNat p n i = (p.a : R) • eNat p n i := by
  rw [gNat_of_lt hj, eNat_of_lt hi]
  simpa [g, e, of] using mk_rel (BMWRel.e_mul_g_mul_e (p := p) ⟨i, hi⟩ ⟨j, hj⟩ h)

theorem eNat_mul_eNat_mul_gInv :
    eNat p n i * eNat p n j * (↑(gNat p n i)⁻¹ : BMWAlgebra p n) =
      eNat p n i * (gNat p n j : BMWAlgebra p n) := by
  rw [← eNat_mul_gNat_mul_gNat h hi hj, mul_assoc, Units.mul_inv, mul_one]

theorem eNat_mul_eNat_mul_gNat :
    eNat p n i * eNat p n j * (gNat p n i : BMWAlgebra p n) =
      eNat p n i * (↑(gNat p n j)⁻¹ : BMWAlgebra p n) := by
  have hinv := eNat_mul_eNat_mul_gInv h hi hj (p := p)
  rw [gInv_eq hi] at hinv
  rw [gInv_eq hj]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one, eNat_mul_eNat_mul_eNat h hi hj] at hinv ⊢
  rw [← hinv]
  module

theorem gNat_mul_eNat_neighbour :
    (gNat p n j : BMWAlgebra p n) * eNat p n i =
      (↑(gNat p n i)⁻¹ : BMWAlgebra p n) * (eNat p n j * eNat p n i) := by
  rw [← gNat_mul_gNat_mul_eNat h hi hj, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]

theorem gNat_mul_eNat_mul_eNat :
    (gNat p n j : BMWAlgebra p n) * eNat p n i * eNat p n j =
      (↑(gNat p n i)⁻¹ : BMWAlgebra p n) * eNat p n j := by
  rw [gNat_mul_eNat_neighbour h hi hj, mul_assoc,
    eNat_mul_eNat_mul_eNat (Or.symm h) hj hi]

theorem eNat_mul_gNat_neighbour :
    eNat p n i * (gNat p n j : BMWAlgebra p n) =
      eNat p n i * eNat p n j * (↑(gNat p n i)⁻¹ : BMWAlgebra p n) :=
  (eNat_mul_eNat_mul_gInv h hi hj).symm

end

end Canon.BMWAlgebra
