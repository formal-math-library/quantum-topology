import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumAffine.OfModule

/-!
# The relations of the loop generators in an algebra

For an algebra map `π` out of the quantum affine algebra with `π c^{1/2} = 1`, the images of the
`h_{i,r}` and `φ^+_{i,m}` commute, the series `φ^+_i` is an exponential of the `h_{i,r}`, and it
exchanges with the currents. All this is read off the regular module of the target algebra.

## Main statements

* `QuantumGroup.QuantumAffine.map_phi_recursion`, `map_phi_exchange`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  (π : QuantumAffine C q →ₐ[ℂ] A)

/-- The regular module of `A` along `π`. -/
def RegularModule (_π : QuantumAffine C q →ₐ[ℂ] A) : Type _ := A

namespace RegularModule

instance : AddCommGroup (RegularModule π) := inferInstanceAs (AddCommGroup A)

instance : Module ℂ (RegularModule π) := inferInstanceAs (Module ℂ A)

instance : Module (QuantumAffine C q) (RegularModule π) :=
  Module.compHom A π.toRingHom

instance : IsScalarTower ℂ (QuantumAffine C q) (RegularModule π) :=
  ⟨fun c u a => by
    show π (c • u) * (show A from a) = c • (π u * (show A from a))
    rw [map_smul, smul_mul_assoc]⟩

/-- An identity between the actions on the regular module is one in the algebra. -/
theorem eq_of_lsmul_eq {u v : QuantumAffine C q}
    (h : Algebra.lsmul ℂ ℂ (RegularModule π) u = Algebra.lsmul ℂ ℂ (RegularModule π) v) :
    π u = π v := by
  have h1 : π u * (1 : A) = π v * (1 : A) := LinearMap.congr_fun h (1 : A)
  rwa [mul_one, mul_one] at h1

/-- `c^{1/2}` acts as the identity. -/
theorem cHalf_smul (hπ : π (cHalf C q 1) = 1) (a : RegularModule π) : cHalf C q 1 • a = a := by
  show π (cHalf C q 1) * (show A from a) = a
  rw [hπ, one_mul]

end RegularModule

variable {π} (hπ : π (cHalf C q 1) = 1)
include hπ

/-- The images of the `h_{i,r}` commute. -/
theorem map_h_comm (i j : I) (r t : {r : ℤ // r ≠ 0}) :
    Commute (π (h C q i r)) (π (h C q j t)) := by
  have h1 := commute_imagMode (V := RegularModule π) (RegularModule.cHalf_smul π hπ) i j r t
  rw [imagMode, imagMode, dif_neg r.2, dif_neg t.2] at h1
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  exact RegularModule.eq_of_lsmul_eq π (by simpa only [map_mul] using h1.eq)

/-- The images of `h_{i,r}` and `φ^s_{j,m}` commute. -/
theorem map_h_phi_comm (i j : I) (r : {r : ℤ // r ≠ 0}) (s : ℤˣ) (m : ℕ) :
    Commute (π (h C q i r)) (π (phi C q s j ((s : ℤ) * m))) := by
  have h1 := commute_imagMode_phiMode (V := RegularModule π) (RegularModule.cHalf_smul π hπ)
    i j r s m
  rw [imagMode, phiMode, dif_neg r.2] at h1
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  exact RegularModule.eq_of_lsmul_eq π (by simpa only [map_mul] using h1.eq)

/-- The images of the `φ^s_{i,n}` commute. -/
theorem map_phi_comm (s t : ℤˣ) (i j : I) (m n : ℤ) :
    Commute (π (phi C q s i m)) (π (phi C q t j n)) := by
  have h1 := commute_lsmul_phi_phi (V := RegularModule π) (RegularModule.cHalf_smul π hπ)
    s t i j m n
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  exact RegularModule.eq_of_lsmul_eq π (by simpa only [map_mul] using h1.eq)

/-- `φ^+_{i,n}` is the exponential of the `h_{i,r}`, as a recursion. -/
theorem map_phi_recursion (i : I) (m : ℕ) :
    ((m + 1 : ℕ) : ℂ) • π (phi C q 1 i ((m + 1 : ℕ) : ℤ)) = ∑ t ∈ Finset.range (m + 1),
      (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * (t + 1 : ℕ)) •
        (π (h C q i ⟨((t + 1 : ℕ) : ℤ), by omega⟩) * π (phi C q 1 i ((m - t : ℕ) : ℤ))) := by
  have h1 := natCast_smul_phiMode (V := RegularModule π) (RegularModule.cHalf_smul π hπ) 1 i (m + 1)
  simp only [phiMode, imagMode, Units.val_one, one_mul, Int.cast_one, Nat.add_sub_cancel,
    Units.val_inv_eq_inv_val, ← map_smul] at h1 ⊢
  simp only [dif_neg (show ((_ + 1 : ℕ) : ℤ) ≠ 0 by omega), ← map_mul, ← map_smul, ← map_sum]
    at h1 ⊢
  exact RegularModule.eq_of_lsmul_eq π h1

/-- The exchange of `φ^+_i` with the currents, in all degrees. -/
theorem map_phi_exchange (s : ℤˣ) (i j : I) (n l : ℤ) :
    π (phi C q 1 i (n + 1)) * π (x C q s j l) -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (π (phi C q 1 i n) * π (x C q s j (l + 1))) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (π (x C q s j l) * π (phi C q 1 i (n + 1))) -
        π (x C q s j (l + 1)) * π (phi C q 1 i n) := by
  have hx := exchangeRelations_x (V := RegularModule π) (RegularModule.cHalf_smul π hπ) s j
  have ht : qPow C q i ^ ((s : ℤ) * C.cartan i j) =
      q ^ ((s : ℤ) * ((C.d i : ℤ) * C.cartan i j)) := by
    rw [qPow, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rcases lt_trichotomy n (-1) with hn | rfl | hn
  · rw [phi_eq_zero i (s := 1) (by simp; omega), phi_eq_zero i (s := 1) (by simp; omega)]
    simp
  · have h1 := hx.zero i l
    rw [phi_eq_zero i (s := 1) (n := (-1 : ℤ)) (by simp)]
    simp only [neg_add_cancel, map_zero, zero_mul, mul_zero, smul_zero, sub_zero]
    simp only [Sum.elim_inl, phiMode, Units.val_one, one_mul, Nat.cast_zero, ← map_mul, ← map_smul]
      at h1 ⊢
    rw [ht]
    exact RegularModule.eq_of_lsmul_eq π h1
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    have h1 := hx.plus i m l
    simp only [Sum.elim_inl, phiMode, Units.val_one, one_mul, Nat.cast_add, Nat.cast_one,
      ← map_mul, ← map_smul, ← map_sub] at h1 ⊢
    rw [ht]
    exact RegularModule.eq_of_lsmul_eq π h1

end QuantumGroup.QuantumAffine
