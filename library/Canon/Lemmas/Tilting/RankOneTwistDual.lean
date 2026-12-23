/-
The twist of the dual of a module of quantum `sl₂` is the transpose of the twist of the module.
-/
import Canon.Lemmas.Tilting.RankOneTwist
import Canon.Lemmas.Tilting.RankOneWeights
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.PivotalElement
import Canon.Lemmas.Tilting.RankOneTrace
import Canon.Lemmas.QuantumGroup.RestrictedDual
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.Hopf.Representation

/-!
# The twist of the dual of a module of quantum `sl₂`

For the Cartan datum of type `A₁` and a unit `s` of a field of characteristic zero, the
restricted quantum group is taken at `q = s ^ 2`.  The twist `RestrictedUq.twist` of the dual of
a finite-dimensional module of type 1 is the transpose of the twist of the module
(`QuantumGroup.RestrictedUq.twist_typeA_one_dualRep`), at every unit `s`, roots of unity
included: the twist of the R-matrix is compatible with duals.

On a vector `v` of weight `x` the twist is `∑ₜ aₜ(x) F^(t) E^(t) v`
(`RestrictedUq.twist_typeA_one_apply`).  The antipode sends `F^(t) E^(t)` to `E^(t) F^(t)`
(`QuantumGroup.RestrictedUq.antipode_E_mul_antipode_F`), so the twist of a functional `φ` of
weight `y` of the dual is `v ↦ ∑ₜ aₜ(y) φ (E^(t) F^(t) v)`
(`QuantumGroup.RestrictedUq.twist_typeA_one_dualRep_apply_apply`), and `φ` vanishes on the
vectors of weight other than `-y`
(`QuantumGroup.RestrictedUq.apply_eq_zero_of_mem_weightSpace_dualRep`).  For `x = n ≥ 0` the
commutation formula `E^(t) F^(t) v = ∑ⱼ [n choose j] F^(t - j) E^(t - j) v` and the identity

`∑ⱼ a_(m + j)(-n) [n choose j] = aₘ(n)`

(`QuantumGroup.Sl2RMatrix.sum_twistCoeff_neg_mul`, again the `q`-binomial theorem
`QuantumGroup.sum_qBinomial_mul_prod`, at `w = q ^ (2 m)`) give
`∑ₜ aₜ(-n) E^(t) F^(t) v = ∑ₜ aₜ(n) F^(t) E^(t) v`.  The vectors of negative weight are reached
through the double dual: the isomorphism of a module with its double dual given by `K_{2ρ}`
commutes with the twists.
-/

namespace QuantumGroup

open Finset

section Scalar

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- `[m + j]! = [m]! [m + 1] ⋯ [m + j]`. -/
theorem qFactorial_add_eq_mul_prod (m j : ℕ) :
    qFactorial v (m + j) = qFactorial v m * ∏ i ∈ range j, qInt v ((m : ℤ) + 1 + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, qFactorial_succ, ih, prod_range_succ, mul_assoc,
      show ((m + j : ℕ) : ℤ) + 1 = (m : ℤ) + 1 + j by push_cast; ring]

end Scalar

namespace Sl2RMatrix

variable {B : Type*} [CommRing B] (s : Bˣ)

/-- The identity between the coefficients of the twist of quantum `sl₂` that makes the twist of
a dual the transpose of the twist: for all natural numbers `n`, `m`,
`∑ⱼ a_(m + j)(-n) [n choose j] = aₘ(n)`, the sum over `0 ≤ j ≤ n`, with `aₜ(x) = twistCoeff s t x`
and the Gaussian binomial coefficients at `q = s ^ 2`. -/
theorem sum_twistCoeff_neg_mul (n m : ℕ) :
    ∑ j ∈ range (n + 1), twistCoeff s (m + j) (-(n : ℤ)) * qBinomial (s ^ (2 : ℤ)) n j =
      twistCoeff s m n := by
  have key : ∀ j : ℕ, twistCoeff s (m + j) (-(n : ℤ)) * qBinomial (s ^ (2 : ℤ)) n j =
      (twistCoeff s m n * (((s ^ (2 : ℤ)) ^ (-(2 * (n : ℤ) * ((m : ℤ) + 1))) : Bˣ) : B)) *
        ((((s ^ (2 : ℤ)) ^ ((j : ℤ) * (1 - (n : ℤ))) : Bˣ) : B) * qBinomial (s ^ (2 : ℤ)) n j *
          ∏ i ∈ range j, ((((s ^ (2 : ℤ)) ^ (2 * (m : ℤ)) : Bˣ) : B) *
            (((s ^ (2 : ℤ)) ^ (2 * ((i : ℤ) + 1)) : Bˣ) : B) - 1)) := by
    intro j
    have hA := qFactorial_add_eq_mul_prod (s ^ (2 : ℤ)) m j
    have hD : (1 : B) - (((s ^ (2 : ℤ)) ^ (-2 : ℤ) : Bˣ) : B) =
        (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B) *
          (((s ^ (2 : ℤ) : Bˣ) : B) - (((s ^ (2 : ℤ))⁻¹ : Bˣ) : B)) := by
      have e1 : (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B) * ((s ^ (2 : ℤ) : Bˣ) : B) = 1 := by
        rw [← Units.val_mul, zpow_neg_one, inv_mul_cancel, Units.val_one]
      have e2 : (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B) * (((s ^ (2 : ℤ))⁻¹ : Bˣ) : B) =
          (((s ^ (2 : ℤ)) ^ (-2 : ℤ) : Bˣ) : B) := by
        rw [← Units.val_mul, zpow_neg_one, ← mul_inv, ← zpow_two, ← zpow_neg]
      linear_combination e2 - e1
    have hDj := congrArg (· ^ j) hD
    simp only [mul_pow] at hDj
    have h3 : (m + j) * (m + j + 1) / 2 = m * (m + 1) / 2 + j * (j + 1) / 2 + m * j := by
      have hm : m * (m + 1) / 2 * 2 = m * (m + 1) :=
        Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      have hj : j * (j + 1) / 2 * 2 = j * (j + 1) :=
        Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))
      have e : (m + j) * (m + j + 1) = m * (m + 1) + j * (j + 1) + m * j * 2 := by ring
      rw [e]
      omega
    rw [prod_zpow_sub_one, twistCoeff, twistCoeff, h3, hA]
    generalize m * (m + 1) / 2 = Tm
    generalize j * (j + 1) / 2 = Tj
    have hU : (((s ^ (2 : ℤ)) ^ (Tm + Tj + m * j) : Bˣ) : B) *
        (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B) ^ j *
          ((s ^ ((-(n : ℤ) + 2 * ((m + j : ℕ) : ℤ)) * -(n : ℤ)) : Bˣ) : B) *
            (((s ^ (2 : ℤ)) ^ (-(n : ℤ) + 2 * ((m + j : ℕ) : ℤ)) : Bˣ) : B) =
        (((s ^ (2 : ℤ)) ^ Tm : Bˣ) : B) *
          ((s ^ (((n : ℤ) + 2 * (m : ℤ)) * (n : ℤ)) : Bˣ) : B) *
          (((s ^ (2 : ℤ)) ^ ((n : ℤ) + 2 * (m : ℤ)) : Bˣ) : B) *
          (((s ^ (2 : ℤ)) ^ (-(2 * (n : ℤ) * ((m : ℤ) + 1))) : Bˣ) : B) *
          (((s ^ (2 : ℤ)) ^ ((j : ℤ) * (1 - (n : ℤ))) : Bˣ) : B) *
          (((s ^ (2 : ℤ)) ^ ((j : ℤ) * (m : ℤ) + (Tj : ℤ)) : Bˣ) : B) := by
      simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul,
        ← zpow_add]
      congr 2
      push_cast
      ring
    rw [pow_add ((1 : B) - (((s ^ (2 : ℤ)) ^ (-2 : ℤ) : Bˣ) : B)) m j, hDj]
    set a := (((s ^ (2 : ℤ)) ^ (Tm + Tj + m * j) : Bˣ) : B)
    set D := (1 : B) - (((s ^ (2 : ℤ)) ^ (-2 : ℤ) : Bˣ) : B)
    set w := (((s ^ (2 : ℤ)) ^ (-1 : ℤ) : Bˣ) : B)
    set δ := ((s ^ (2 : ℤ) : Bˣ) : B) - (((s ^ (2 : ℤ))⁻¹ : Bˣ) : B)
    set P := ∏ i ∈ range j, qInt (s ^ (2 : ℤ)) ((m : ℤ) + 1 + i)
    linear_combination
      (D ^ m * δ ^ j * qFactorial (s ^ (2 : ℤ)) m * qBinomial (s ^ (2 : ℤ)) n j * P) * hU
  rw [sum_congr rfl fun j _ => key j, ← mul_sum, sum_qBinomial_mul_prod, mul_assoc]
  have e : (((s ^ (2 : ℤ)) ^ (-(2 * (n : ℤ) * ((m : ℤ) + 1))) : Bˣ) : B) *
      ((((s ^ (2 : ℤ)) ^ (2 * (m : ℤ)) : Bˣ) : B) ^ n *
        (((s ^ (2 : ℤ)) ^ (2 * (n : ℤ)) : Bˣ) : B)) = 1 := by
    have hz : ∀ a : ℤ, a = 0 → ((s ^ a : Bˣ) : B) = 1 := fun a ha => by
      rw [ha, zpow_zero, Units.val_one]
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add]
    exact hz _ (by ring)
  rw [e, mul_one]

end Sl2RMatrix

namespace RestrictedUq

open TensorProduct Finset Sl2RMatrix

section Antipode

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- In the restricted quantum group the antipodes of the divided powers `E_i^(n)` and `F_i^(n)`
multiply to `E_i^(n) F_i^(n)`: the signs, the powers of the parameter and the elements
`K_i ^ (-n)`, `K_i ^ n` cancel. -/
theorem antipode_E_mul_antipode_F (i : I) (n : ℕ) :
    HopfAlgebra.antipode B (E R B ζ i n) * HopfAlgebra.antipode B (F R B ζ i n) =
      E R B ζ i n * F R B ζ i n := by
  have hK : K R B ζ (-R.root i) ^ n * K R B ζ (R.root i) ^ n = 1 := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one]
    | succ n ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (K R B ζ (-R.root i)), K_neg_mul_K,
        one_mul, ih]
  have hc : ((-1 : B) ^ n * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (n * (n - 1))) *
      ((-1 : B) ^ n * ((ζ ^ C.d i : Bˣ) : B) ^ (n * (n - 1))) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  rw [antipode_E, antipode_F, smul_mul_smul_comm, hc, one_smul, mul_assoc,
    ← mul_assoc (K R B ζ (-R.root i) ^ n), hK, one_mul]

end Antipode

section Weight

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}

/-- A weight vector of the dual representation vanishes on the weight vectors of the
representation whose weight is not the opposite weight. -/
theorem apply_eq_zero_of_mem_weightSpace_dualRep {x y : I → ℤ} {φ : Module.Dual k V} {v : V}
    (hφ : φ ∈ weightSpace (Hopf.dualRep ρ) y) (hv : v ∈ weightSpace ρ x) (hxy : y ≠ -x) :
    φ v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  refine eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq (ζ ^ C.d i) hi (φ v) ?_ fun t => ?_
  · have h := congrArg (fun ψ : Module.Dual k V => ψ v) (hφ i).1
    simp only [Hopf.dualRep_apply_apply, antipode_K, K_neg_root_apply_of_mem_weightSpace hv,
      map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [← h, Pi.neg_apply, zpow_neg]
  · have h := congrArg (fun ψ : Module.Dual k V => ψ v) ((hφ i).2 t)
    simp only [Hopf.dualRep_apply_apply, antipode_kBinomial_zero_apply_of_mem_weightSpace hv,
      map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [← h, Pi.neg_apply]

end Weight

section Commutation

variable {k : Type*} [Field k] (s : kˣ) {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k V}

/-- On a vector `v` of weight `x` of a module of quantum `sl₂` at `q = s ^ 2`:
`E^(t) F^(t) v = ∑ⱼ [x choose j] F^(t - j) E^(t - j) v`, the sum over `0 ≤ j ≤ t`. -/
theorem E_apply_F_apply_of_mem_weightSpace_typeA_one {x : Fin 1 → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) (t : ℕ) :
    ρ (E _ k _ 0 t) (ρ (F _ k _ 0 t) v) =
      ∑ j ∈ range (t + 1), qBinomialInt (s ^ (2 : ℤ)) (x 0) j •
        ρ (F _ k _ 0 (t - j)) (ρ (E _ k _ 0 (t - j)) v) := by
  have hE : ∀ r : ℕ, ρ (E _ k _ 0 r) v ∈ weightSpace ρ (fun _ => x 0 + 2 * (r : ℤ)) :=
    fun r => E_apply_mem_weightSpace hv r
  rw [← Module.End.mul_apply, ← map_mul, E_mul_F, map_sum, LinearMap.sum_apply, Nat.min_self]
  refine sum_congr rfl fun j hj => ?_
  have hjt : j ≤ t := by have := mem_range.1 hj; omega
  have e : x 0 + 2 * ((t - j : ℕ) : ℤ) + (2 * (j : ℤ) - t - t) = x 0 := by
    rw [Nat.cast_sub hjt]; ring
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    kBinomial_apply_of_mem_weightSpace (hE (t - j)) 0, parameter_typeA_one, e, map_smul]

/-- On a vector `v` of weight `n ≥ 0` of a finite-dimensional module of type 1 of quantum `sl₂`
the twist is also `∑ₜ aₜ(-n) E^(t) F^(t) v`, the sum over `t < N + n` when the divided powers
`E^(t)`, `t ≥ N`, vanish on the module. -/
theorem sum_twistCoeff_neg_smul_E_apply_F_apply [Module.Finite k V] (hρ : IsTypeOne ρ) {N : ℕ}
    (hN : ∀ t, N ≤ t → ρ (E _ k _ 0 t) = 0) {x : Fin 1 → ℤ} {n : ℕ} (hx : x 0 = n) {v : V}
    (hv : v ∈ weightSpace ρ x) :
    ∑ t ∈ range (N + n), twistCoeff s t (-(n : ℤ)) • ρ (E _ k _ 0 t) (ρ (F _ k _ 0 t) v) =
      twist (CartanDatum.typeA 1) s ρ [0] v := by
  have h1 : ∀ t, twistCoeff s t (-(n : ℤ)) • ρ (E _ k _ 0 t) (ρ (F _ k _ 0 t) v) =
      ∑ j ∈ range (min n t + 1), (twistCoeff s t (-(n : ℤ)) * qBinomial (s ^ (2 : ℤ)) n j) •
        ρ (F _ k _ 0 (t - j)) (ρ (E _ k _ 0 (t - j)) v) := by
    intro t
    rw [E_apply_F_apply_of_mem_weightSpace_typeA_one s hv, hx, smul_sum]
    refine (sum_subset (range_subset_range.2 (Nat.succ_le_succ (Nat.min_le_right n t)))
      fun j hjt hj => ?_).symm.trans (sum_congr rfl fun j _ => ?_)
    · have hnj : n < j := by
        have h3 := mem_range.1 hjt
        have h4 := mt mem_range.2 hj
        omega
      rw [qBinomialInt_natCast, qBinomial_eq_zero_of_lt _ hnj, zero_smul, smul_zero]
    · rw [qBinomialInt_natCast, smul_smul]
  have h2 : ∀ j ∈ range (n + 1), ∑ m ∈ range (N + n - j),
      (twistCoeff s (j + m) (-(n : ℤ)) * qBinomial (s ^ (2 : ℤ)) n j) •
        ρ (F _ k _ 0 (j + m - j)) (ρ (E _ k _ 0 (j + m - j)) v) =
      ∑ m ∈ range N, (twistCoeff s (m + j) (-(n : ℤ)) * qBinomial (s ^ (2 : ℤ)) n j) •
        ρ (F _ k _ 0 m) (ρ (E _ k _ 0 m) v) := by
    intro j hj
    have hjn : j ≤ n := by have := mem_range.1 hj; omega
    refine (sum_congr rfl fun m _ => ?_).trans
      (sum_subset (range_subset_range.2 (show N ≤ N + n - j by omega)) fun m _ hm => ?_).symm
    · rw [Nat.add_sub_cancel_left, add_comm j m]
    · rw [hN m (by have := mt mem_range.2 hm; omega), LinearMap.zero_apply, map_zero, smul_zero]
  rw [twist_typeA_one_apply s hρ hN hv, hx, sum_congr rfl fun t _ => h1 t,
    sum_range_sum_range_min, sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_smul, sum_twistCoeff_neg_mul]

end Commutation

section RankOne

variable {k : Type*} [Field k] [Algebra ℚ k] (s : kˣ)
  {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k V}

/-- The twist of the dual of a finite-dimensional module of type 1 of quantum `sl₂`, on a
functional `φ` of weight `y`, evaluated at a vector `v`:
`∑ₜ aₜ(y) φ (E^(t) F^(t) v)`, the sum over `t < N` when the divided powers `E^(t)`, `t ≥ N`,
vanish on the module. -/
theorem twist_typeA_one_dualRep_apply_apply [Module.Finite k V] (hρ : IsTypeOne ρ) {N : ℕ}
    (hN : ∀ t, N ≤ t → ρ (E _ k _ 0 t) = 0) {y : Fin 1 → ℤ} {φ : Module.Dual k V}
    (hφ : φ ∈ weightSpace (Hopf.dualRep ρ) y) (v : V) :
    twist (CartanDatum.typeA 1) s (Hopf.dualRep ρ) [0] φ v =
      ∑ t ∈ range N, twistCoeff s t (y 0) * φ (ρ (E _ k _ 0 t) (ρ (F _ k _ 0 t) v)) := by
  have hN' : ∀ t, N ≤ t → Hopf.dualRep ρ (E _ k _ 0 t) = 0 := by
    intro t ht
    refine LinearMap.ext fun ψ => ?_
    rw [Hopf.dualRep_apply, antipode_E, map_smul, map_mul, hN t ht, zero_mul, smul_zero,
      LinearMap.comp_zero, LinearMap.zero_apply]
  rw [twist_typeA_one_apply s hρ.dualRep hN' hφ, LinearMap.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, Hopf.dualRep_apply_apply, Hopf.dualRep_apply_apply,
    ← Module.End.mul_apply, ← map_mul, antipode_E_mul_antipode_F, map_mul, Module.End.mul_apply]

/-- The twist of the dual of a finite-dimensional module of type 1 of quantum `sl₂` is the
transpose of the twist of the module, on a functional of weight `-n` and a vector of weight
`n ≥ 0`. -/
theorem twist_typeA_one_dualRep_apply_apply_of_nonneg [Module.Finite k V] (hρ : IsTypeOne ρ)
    {x y : Fin 1 → ℤ} {n : ℕ} (hx : x 0 = n) (hy : y 0 = -(n : ℤ)) {φ : Module.Dual k V}
    (hφ : φ ∈ weightSpace (Hopf.dualRep ρ) y) {v : V} (hv : v ∈ weightSpace ρ x) :
    twist (CartanDatum.typeA 1) s (Hopf.dualRep ρ) [0] φ v =
      φ (twist (CartanDatum.typeA 1) s ρ [0] v) := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero
  rw [twist_typeA_one_dualRep_apply_apply s hρ (N := N + n) (fun t ht => (hN t (by omega)).1) hφ,
    hy, ← sum_twistCoeff_neg_smul_E_apply_F_apply s hρ (fun t ht => (hN t ht).1) hx hv, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **The twist of the dual.**  The twist of the dual of a finite-dimensional module of type 1
of quantum `sl₂` at `q = s ^ 2` is the transpose of the twist of the module, for every unit
`s`. -/
theorem twist_typeA_one_dualRep [Module.Finite k V] (hρ : IsTypeOne ρ) :
    twist (CartanDatum.typeA 1) s (Hopf.dualRep ρ) [0] =
      Module.Dual.transpose (R := k) (twist (CartanDatum.typeA 1) s ρ [0]) := by
  refine hρ.dualRep.ext fun y φ hφ => LinearMap.ext fun v => ?_
  rw [Module.Dual.transpose_apply, LinearMap.comp_apply]
  refine hρ.induction (p := fun v => twist (CartanDatum.typeA 1) s (Hopf.dualRep ρ) [0] φ v =
    φ (twist (CartanDatum.typeA 1) s ρ [0] v)) ?_ (fun a b ha hb => ?_) (fun x v hv => ?_) v
  · rw [map_zero, map_zero, map_zero]
  · rw [map_add, map_add, map_add, ha, hb]
  · by_cases hxy : y = -x
    · rcases le_or_gt 0 (x 0) with h0 | h0
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
        exact twist_typeA_one_dualRep_apply_apply_of_nonneg s hρ hn
          (by rw [hxy, Pi.neg_apply, hn]) hφ hv
      · have hg := isPivotalElem_K_twoRho (CartanDatum.typeA 1)
          (s ^ (CartanDatum.typeA 1).index) CartanDatum.isFiniteType_typeA_one
        have hδ := Tilting.isRepHom_doubleDualEquiv hg ρ
        have hδv : Tilting.doubleDualEquiv hg ρ v ∈
            weightSpace (Hopf.dualRep (Hopf.dualRep ρ)) x :=
          map_weightSpace_le hδ x ⟨v, hv, rfl⟩
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
          (show 0 ≤ y 0 by rw [hxy, Pi.neg_apply]; omega)
        have h1 := twist_typeA_one_dualRep_apply_apply_of_nonneg s hρ.dualRep (x := y) (y := x)
          hn (by rw [← hn, hxy, Pi.neg_apply, neg_neg]) hδv hφ
        have h2 := congrArg (fun f : V →ₗ[k] Module.Dual k (Module.Dual k V) => f v φ)
          (twist_typeA_one_naturality s hρ hρ.dualRep.dualRep hδ)
        have hK : ∀ w ∈ weightSpace ρ x, ρ (K _ k _ (CartanDatum.typeA 1).twoRho) w =
            (((s ^ (2 : ℤ)) ^ x 0 : kˣ) : k) • w := by
          intro w hw
          rw [CartanDatum.twoRho_typeA_one, ← parameter_typeA_one k s]
          exact (hw 0).1
        have e1 : ∀ w ψ, Tilting.doubleDualEquiv hg ρ w ψ =
            ψ (ρ (K _ k _ (CartanDatum.typeA 1).twoRho) w) := fun w ψ => rfl
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
        rw [e1, hK _ (twist_typeA_one_apply_mem_weightSpace s hρ hv), map_smul] at h2
        rw [e1, hK v hv, map_smul] at h1
        exact (smul_right_injective k (Units.ne_zero _) (h2.trans h1)).symm
    · rw [apply_eq_zero_of_mem_weightSpace_dualRep
          (twist_typeA_one_apply_mem_weightSpace s hρ.dualRep hφ) hv hxy,
        apply_eq_zero_of_mem_weightSpace_dualRep hφ
          (twist_typeA_one_apply_mem_weightSpace s hρ hv) hxy]

end RankOne

end RestrictedUq

end QuantumGroup
