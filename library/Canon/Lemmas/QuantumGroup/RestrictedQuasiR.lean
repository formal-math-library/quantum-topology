/-
The quasi-R-matrix of a rank one subalgebra and the divided powers in the restricted quantum
group.
-/
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.DividedIntertwine
import Canon.Lemmas.QuantumGroup.RestrictedCommutation

/-!
# The quasi-R-matrix and the divided powers in the restricted quantum group

For a simple root `α_i` the elements `E_i`, `F_i`, `K_i = K_(α_i)` and `K_i⁻¹` of a quantum
group satisfy the relations of quantum `sl₂` at `q_i = q ^ d_i`, and the quasi-R-matrix
`Θ_i = ∑ₜ κₜ E_iᵗ ⊗ F_iᵗ` of this copy of quantum `sl₂` intertwines the two coproducts of the
divided powers `E_i^(n)` and `F_i^(n)`.  Term by term, these are identities with coefficients in
`ℤ[X, X⁻¹]` between elements of Lusztig's integral form, so they hold in the restricted quantum
group at every unit `ζ` of every commutative ring:

* `QuantumGroup.RestrictedUq.sum_quasiCoeff_smul_F_pow_mul_E`:
  `∑ₐ c(m, n, a) F_i ^ (m - a) K_i ^ a E_i^(n - a) =
  ∑ₐ c(m, n, a) E_i^(n - a) K_i ^ (-a) F_i ^ (m - a)`;
* `QuantumGroup.RestrictedUq.sum_quasiCoeff_smul_E_pow_mul_F`:
  `∑ₐ c(m, n, a) E_i ^ (m - a) K_i ^ (-a) F_i^(n - a) =
  ∑ₐ c(m, n, a) F_i^(n - a) K_i ^ a E_i ^ (m - a)`,

with `c(m, n, a) = κ_(m - a) ζ_i ^ (-a (n - a)) [m choose a]` at `ζ_i = ζ ^ d_i`.
-/

namespace QuantumGroup

open Finset

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (k : Type*) [Field k]
  (q : kˣ) (R : LatticeDatum C Λ)

/-- The relations of quantum `sl₂` at `q_i = q ^ d_i` for `E_i`, `F_i`, `K_i` and `K_i⁻¹`. -/
theorem rel_root (i : I) :
    Sl2RMatrix.Rel (q ^ C.d i) (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹
      (E k q R i) (F k q R i) (K k q R (R.root i)) (K k q R (-R.root i)) where
  K_mul_Kinv := K_mul_K_neg _
  Kinv_mul_K := K_neg_mul_K _
  K_mul_E := by rw [K_root_mul_E, zpow_ofNat]
  K_mul_F := by
    rw [K_root_mul_F, ← Units.val_zpow_eq_zpow_val, ← Units.val_pow_eq_pow_val, inv_pow, zpow_neg]
    rfl
  comm := E_mul_F_sub i

end Uq

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- Transfer to the restricted quantum group of the relation between the quasi-R-matrix of
quantum `sl₂` and the divided powers: for elements `X`, `κ`, `κ'` and `Y n` of Lusztig's integral
form such that `Y n` is the `n`-th divided power of an element `y` and `y`, `X`, `κ`, `κ'` satisfy
the relations of quantum `sl₂` at `X ^ d_i`. -/
theorem sum_quasiCoeff_smul_ofLusztigForm (i : I)
    {y : Uq (RatFunc ℚ) (genericParameter ℚ) R} (X κ κ' : Uq.lusztigForm ℤ ℚ R)
    (Y : ℕ → Uq.lusztigForm ℤ ℚ R)
    (hY : ∀ n, ((Y n : Uq.lusztigForm ℤ ℚ R) : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      dividedPowerB (genericParameter ℚ ^ C.d i) y n)
    (h : Sl2RMatrix.Rel (genericParameter ℚ ^ C.d i)
      (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((genericParameter ℚ ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ y
      (X : Uq (RatFunc ℚ) (genericParameter ℚ) R) κ κ') (m n : ℕ) :
    ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff (ζ ^ C.d i) (m - a) *
        (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (a * (n - a)) * qBinomial (ζ ^ C.d i) m a) •
        (ofLusztigForm R B ζ X ^ (m - a) * ofLusztigForm R B ζ κ ^ a *
          ofLusztigForm R B ζ (Y (n - a))) =
      ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff (ζ ^ C.d i) (m - a) *
        (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (a * (n - a)) * qBinomial (ζ ^ C.d i) m a) •
        (ofLusztigForm R B ζ (Y (n - a)) * ofLusztigForm R B ζ κ' ^ a *
          ofLusztigForm R B ζ X ^ (m - a)) := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have hd : (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((genericParameter ℚ ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ *
      (((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((genericParameter ℚ ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) = 1 := by
    refine inv_mul_cancel₀ fun h0 => hv 2 two_ne_zero ?_
    have h1 : genericParameter ℚ ^ C.d i = (genericParameter ℚ ^ C.d i)⁻¹ :=
      Units.ext (sub_eq_zero.1 h0)
    rw [pow_two]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel _
  let c : ℕ → laurentSubalgebra ℤ ℚ := fun a =>
    Sl2RMatrix.quasiCoeff (parameterUnit ^ C.d i) (m - a) *
      ((((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ)) : laurentSubalgebra ℤ ℚ) ^
        (a * (n - a)) * qBinomial (parameterUnit ^ C.d i) m a
  have hc : ∀ a, ((c a : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      Sl2RMatrix.quasiCoeff (genericParameter ℚ ^ C.d i) (m - a) *
        (((genericParameter ℚ ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (a * (n - a)) *
        qBinomial (genericParameter ℚ ^ C.d i) m a := by
    intro a
    have h1 := map_qBinomial (parameterUnit ^ C.d i)
      (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) m a
    have h2 := Sl2RMatrix.map_quasiCoeff (parameterUnit ^ C.d i)
      (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) (m - a)
    have h3 := map_val_zpow_inv (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ))
      (parameterUnit ^ C.d i) 1
    rw [map_pow, parameterUnit, map_unitOfMem] at h1 h2 h3
    rw [zpow_one, zpow_one] at h3
    change algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) (c a) = _
    rw [map_mul, map_mul, map_pow]
    exact congrArg₂ (· * ·) (congrArg₂ (fun x y => x * y ^ (a * (n - a))) h2 h3) h1
  have key : ∑ a ∈ range (n + 1), c a • (X ^ (m - a) * κ ^ a * Y (n - a)) =
      ∑ a ∈ range (n + 1), c a • (Y (n - a) * κ' ^ a * X ^ (m - a)) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
    refine ((sum_congr rfl fun a _ => ?_).trans
      (Sl2RMatrix.sum_quasiCoeff_smul_dividedPower_eq h hd m n hgen)).trans
      (sum_congr rfl fun a _ => ?_)
    · rw [← hc a, ← hY]
      rfl
    · rw [← hc a, ← hY]
      rfl
  have hs : ∀ a, specializationHom B ζ (c a) = Sl2RMatrix.quasiCoeff (ζ ^ C.d i) (m - a) *
      (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (a * (n - a)) * qBinomial (ζ ^ C.d i) m a := by
    intro a
    have h1 := map_qBinomial (parameterUnit ^ C.d i) (specializationHom B ζ) m a
    have h2 := Sl2RMatrix.map_quasiCoeff (parameterUnit ^ C.d i) (specializationHom B ζ) (m - a)
    have h3 := map_val_zpow_inv (specializationHom B ζ) (parameterUnit ^ C.d i) 1
    rw [map_pow, map_parameterUnit] at h1 h2 h3
    rw [zpow_one, zpow_one] at h3
    rw [map_mul, map_mul, map_pow]
    exact congrArg₂ (· * ·) (congrArg₂ (fun x y => x * y ^ (a * (n - a))) h2 h3) h1
  have h5 := congrArg (ofLusztigForm R B ζ) key
  rw [map_sum, map_sum] at h5
  refine ((sum_congr rfl fun a _ => ?_).trans h5).trans (sum_congr rfl fun a _ => ?_)
  · rw [ofLusztigForm_smul, hs, map_mul, map_mul, map_pow, map_pow]
  · rw [ofLusztigForm_smul, hs, map_mul, map_mul, map_pow, map_pow]

/-- The quasi-R-matrix `Θ_i = ∑ₜ κₜ E_iᵗ ⊗ F_iᵗ` and the divided powers of `E_i` in the
restricted quantum group, at the term `E_i ^ m ⊗ -` of the relation
`Θ_i Δ(E_i^(n)) = Δ'(E_i^(n)) Θ_i`:
`∑ₐ c(m, n, a) F_i ^ (m - a) K_i ^ a E_i^(n - a) =
∑ₐ c(m, n, a) E_i^(n - a) K_i ^ (-a) F_i ^ (m - a)` with
`c(m, n, a) = κ_(m - a) ζ_i ^ (-a (n - a)) [m choose a]` at `ζ_i = ζ ^ d_i`. -/
theorem sum_quasiCoeff_smul_F_pow_mul_E (i : I) (m n : ℕ) :
    ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff (ζ ^ C.d i) (m - a) *
        (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (a * (n - a)) * qBinomial (ζ ^ C.d i) m a) •
        (F R B ζ i 1 ^ (m - a) * K R B ζ (R.root i) ^ a * E R B ζ i (n - a)) =
      ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff (ζ ^ C.d i) (m - a) *
        (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (a * (n - a)) * qBinomial (ζ ^ C.d i) m a) •
        (E R B ζ i (n - a) * K R B ζ (-R.root i) ^ a * F R B ζ i 1 ^ (m - a)) :=
  sum_quasiCoeff_smul_ofLusztigForm R B ζ i
    ⟨dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
      Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
      Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩
    (fun n => ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩)
    (fun _ => rfl)
    (by
      change Sl2RMatrix.Rel _ _ _ (dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1) _ _
      rw [dividedPower_one]
      exact Uq.rel_root (RatFunc ℚ) (genericParameter ℚ) R i) m n

/-- The quasi-R-matrix `Θ_i = ∑ₜ κₜ E_iᵗ ⊗ F_iᵗ` and the divided powers of `F_i` in the
restricted quantum group, at the term `- ⊗ F_i ^ m` of the relation
`Θ_i Δ(F_i^(n)) = Δ'(F_i^(n)) Θ_i`:
`∑ₐ c(m, n, a) E_i ^ (m - a) K_i ^ (-a) F_i^(n - a) =
∑ₐ c(m, n, a) F_i^(n - a) K_i ^ a E_i ^ (m - a)` with
`c(m, n, a) = κ_(m - a) ζ_i ^ (-a (n - a)) [m choose a]` at `ζ_i = ζ ^ d_i`. -/
theorem sum_quasiCoeff_smul_E_pow_mul_F (i : I) (m n : ℕ) :
    ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff (ζ ^ C.d i) (m - a) *
        (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (a * (n - a)) * qBinomial (ζ ^ C.d i) m a) •
        (E R B ζ i 1 ^ (m - a) * K R B ζ (-R.root i) ^ a * F R B ζ i (n - a)) =
      ∑ a ∈ range (n + 1), (Sl2RMatrix.quasiCoeff (ζ ^ C.d i) (m - a) *
        (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (a * (n - a)) * qBinomial (ζ ^ C.d i) m a) •
        (F R B ζ i (n - a) * K R B ζ (R.root i) ^ a * E R B ζ i 1 ^ (m - a)) :=
  sum_quasiCoeff_smul_ofLusztigForm R B ζ i
    ⟨dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
      Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
      Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩
    (fun n => ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩)
    (fun _ => rfl)
    (by
      change Sl2RMatrix.Rel _ _ _ (dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1) _ _
      rw [dividedPower_one]
      exact (Uq.rel_root (RatFunc ℚ) (genericParameter ℚ) R i).swap) m n

end RestrictedUq

end QuantumGroup
