/-
Weights of tensor products of representations of the restricted quantum group.
-/
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.Tilting.LatticeGenerator
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Weights of tensor products for the restricted quantum group

The weight spaces of `QuantumGroup.RestrictedUq.weightSpace` are cut out by the eigenvalues of
the elements `K_i` and of Lusztig's binomial elements `[K_i; 0 choose t]`.  The `K_i` are
group-like, and the coproduct of the binomial elements is given by Vandermonde's identity; so
weights add under tensor products.

* `QuantumGroup.KBinomial.kBinom_mul_eq_sum`, `QuantumGroup.KBinomial.kBinom_tmul_eq_sum`:
  Vandermonde's identity for the binomial elements, in a commutative algebra and in the tensor
  square of an algebra.
* `QuantumGroup.Uq.comul_kBinom_zero`, `QuantumGroup.RestrictedUq.comul_kBinomial_zero`: the
  coproduct `Δ [K_i; 0 choose t] = ∑ j, K_i^j [K_i; 0 choose t - j] ⊗ K_i^(-(t - j))
  [K_i; 0 choose j]`, in `U_q(𝔤)` and in the restricted quantum group.
* `QuantumGroup.qBinomialInt_add`: Vandermonde's identity for Gaussian binomial coefficients
  with integer upper arguments, at every unit of every commutative ring.
* `QuantumGroup.RestrictedUq.tmul_mem_weightSpace`: the tensor product of weight vectors of
  weights `x` and `y` is a weight vector of weight `x + y`.
* `QuantumGroup.RestrictedUq.isTypeOne_tensorRep`: tensor products of type 1 representations
  are of type 1.
* `QuantumGroup.RestrictedUq.tensorRep_E_tmul`, `QuantumGroup.RestrictedUq.tensorRep_F_tmul`:
  the action of the divided powers `E_i^(r)` and `F_i^(r)` on a tensor product.
-/

namespace QuantumGroup

namespace KBinomial

open Finset
open scoped TensorProduct

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {v : kˣ}

/-- The element `[XY; -t]` of a commutative algebra splits along every integer `j` as
`v^j Y' [X; -(t - j)] + v^(-(t - j)) X [Y; -j]`. -/
theorem kBracket_mul_neg (X X' Y Y' : A) (t j : ℤ) :
    kBracket v (X * Y) (X' * Y') (-t) =
      (v : k) ^ j • (Y' * kBracket v X X' (-(t - j))) +
        (v : k) ^ (-(t - j)) • (X * kBracket v Y Y' (-j)) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have e1 : (v : k) ^ (-t) = (v : k) ^ (-(t - j)) * (v : k) ^ (-j) := by
    rw [← zpow_add₀ hv0]; congr 1; ring
  have e2 : (v : k) ^ (-(-t)) = (v : k) ^ j * (v : k) ^ (-(-(t - j))) := by
    rw [← zpow_add₀ hv0]; congr 1; ring
  unfold kBracket
  rw [e1, e2, neg_neg j]
  simp only [Algebra.smul_def, map_mul]
  ring

/-- The step from `[K; 0 choose s]` to `[K; 0 choose s + 1]`. -/
theorem kBinom_zero_mul_kBracket (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (K K' : A) (s : ℕ) :
    kBinom v K K' 0 s * kBracket v K K' (-(s : ℤ)) =
      qInt v ((s : ℤ) + 1) • kBinom v K K' 0 (s + 1) := by
  have hs : qInt v ((s : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
  rw [kBinom, zero_sub, mul_smul_comm, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Vandermonde's identity for the binomial elements of a commutative algebra:
`[XY; 0 choose t] = ∑ j, X^j [X; 0 choose t - j] Y'^(t - j) [Y; 0 choose j]`. -/
theorem kBinom_mul_eq_sum (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (X X' Y Y' : A) (t : ℕ) :
    kBinom v (X * Y) (X' * Y') 0 t =
      ∑ j ∈ range (t + 1),
        X ^ j * kBinom v X X' 0 (t - j) * (Y' ^ (t - j) * kBinom v Y Y' 0 j) := by
  induction t with
  | zero => simp [kBinom]
  | succ t ih =>
    have hc : qInt v ((t : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
    set T' : ℕ → A := fun j =>
      X ^ j * kBinom v X X' 0 (t + 1 - j) * (Y' ^ (t + 1 - j) * kBinom v Y Y' 0 j) with hT'
    set a : ℕ → k := fun j => (v : k) ^ (j : ℤ) * qInt v ((t : ℤ) + 1 - j) with ha
    set b : ℕ → k := fun j => (v : k) ^ (-((t : ℤ) + 1 - j)) * qInt v (j : ℤ) with hb
    have key : ∀ j ∈ range (t + 1),
        X ^ j * kBinom v X X' 0 (t - j) * (Y' ^ (t - j) * kBinom v Y Y' 0 j) *
          kBracket v (X * Y) (X' * Y') (-(t : ℤ)) = a j • T' j + b (j + 1) • T' (j + 1) := by
      intro j hj
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have e1 : ((t - j : ℕ) : ℤ) = (t : ℤ) - j := by push_cast [hjt]; ring
      have h1 := kBinom_zero_mul_kBracket hv X X' (t - j)
      have h2 := kBinom_zero_mul_kBracket hv Y Y' j
      rw [e1] at h1
      rw [kBracket_mul_neg X X' Y Y' (t : ℤ) (j : ℤ)]
      have e2 : t + 1 - j = t - j + 1 := by omega
      have e3 : t + 1 - (j + 1) = t - j := by omega
      simp only [hT', ha, hb, e2, e3]
      have e4 : ((t : ℤ) + 1 - ((j + 1 : ℕ) : ℤ)) = (t : ℤ) - j := by push_cast; ring
      have e5 : (((j + 1 : ℕ) : ℤ)) = (j : ℤ) + 1 := by push_cast; ring
      rw [e4, e5]
      simp only [Algebra.smul_def, map_mul] at h1 h2 ⊢
      rw [show (t : ℤ) + 1 - j = (t : ℤ) - j + 1 by ring]
      linear_combination
        (algebraMap k A ((v : k) ^ (j : ℤ)) * X ^ j * Y' ^ (t - j) * Y' * kBinom v Y Y' 0 j) * h1 +
        (algebraMap k A ((v : k) ^ (-((t : ℤ) - j))) * X ^ j * X * kBinom v X X' 0 (t - j) *
          Y' ^ (t - j)) * h2
    have ha0 : a (t + 1) = 0 := by
      simp only [ha]
      rw [show (t : ℤ) + 1 - ((t + 1 : ℕ) : ℤ) = 0 by push_cast; ring, qInt_zero, mul_zero]
    have hb0 : b 0 = 0 := by
      simp only [hb]
      rw [Nat.cast_zero, qInt_zero, mul_zero]
    have hab : ∀ j, a j + b j = qInt v ((t : ℤ) + 1) := by
      intro j
      have h := qInt_add' v (j : ℤ) ((t : ℤ) + 1 - j)
      rw [show (j : ℤ) + ((t : ℤ) + 1 - j) = (t : ℤ) + 1 by ring, Units.val_zpow_eq_zpow_val,
        Units.val_zpow_eq_zpow_val] at h
      simp only [ha, hb]
      rw [h]
      ring
    rw [kBinom, zero_sub, ih, mul_smul_comm, sum_mul, sum_congr rfl key, sum_add_distrib]
    have s1 : ∑ j ∈ range (t + 1), a j • T' j = ∑ j ∈ range (t + 1 + 1), a j • T' j := by
      rw [sum_range_succ _ (t + 1), ha0, zero_smul, add_zero]
    have s2 : ∑ j ∈ range (t + 1), b (j + 1) • T' (j + 1) =
        ∑ j ∈ range (t + 1 + 1), b j • T' j := by
      rw [sum_range_succ' _ (t + 1), hb0, zero_smul, add_zero]
    rw [s1, s2, ← sum_add_distrib]
    simp only [← add_smul, hab, ← smul_sum]
    rw [smul_smul, inv_mul_cancel₀, one_smul]
    exact hc

/-- Vandermonde's identity in the tensor square of a commutative algebra. -/
theorem kBinom_tmul_eq_sum_of_comm (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (κ κ' : A) (t : ℕ) :
    kBinom v (κ ⊗ₜ[k] κ) (κ' ⊗ₜ[k] κ') 0 t =
      ∑ j ∈ range (t + 1),
        (κ ^ j * kBinom v κ κ' 0 (t - j)) ⊗ₜ[k] (κ' ^ (t - j) * kBinom v κ κ' 0 j) := by
  have h := kBinom_mul_eq_sum hv (κ ⊗ₜ[k] (1 : A)) (κ' ⊗ₜ[k] (1 : A)) ((1 : A) ⊗ₜ[k] κ)
    ((1 : A) ⊗ₜ[k] κ') t
  have hl : ∀ s, kBinom v (κ ⊗ₜ[k] (1 : A)) (κ' ⊗ₜ[k] (1 : A)) 0 s =
      (kBinom v κ κ' 0 s) ⊗ₜ[k] (1 : A) := fun s =>
    (map_kBinom (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) v κ κ' 0 s).symm
  have hr : ∀ s, kBinom v ((1 : A) ⊗ₜ[k] κ) ((1 : A) ⊗ₜ[k] κ') 0 s =
      (1 : A) ⊗ₜ[k] (kBinom v κ κ' 0 s) := fun s =>
    (map_kBinom (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) v κ κ' 0 s).symm
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hl, hr,
    Algebra.TensorProduct.tmul_pow, one_pow] at h
  exact h

variable {U : Type*} [Ring U] [Algebra k U]

open scoped IsMulCommutative in
/-- Vandermonde's identity for the binomial elements in the tensor square of an algebra, for
two commuting elements `K`, `K'`:
`[K ⊗ K; 0 choose t] = ∑ j, K^j [K; 0 choose t - j] ⊗ K'^(t - j) [K; 0 choose j]`. -/
theorem kBinom_tmul_eq_sum (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (K K' : U) (hK : K * K' = K' * K)
    (t : ℕ) :
    kBinom v (K ⊗ₜ[k] K) (K' ⊗ₜ[k] K') 0 t =
      ∑ j ∈ range (t + 1),
        (K ^ j * kBinom v K K' 0 (t - j)) ⊗ₜ[k] (K' ^ (t - j) * kBinom v K K' 0 j) := by
  have hcomm : ∀ a ∈ ({K, K'} : Set U), ∀ b ∈ ({K, K'} : Set U), a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl)
    · rfl
    · exact hK
    · exact hK.symm
    · rfl
  have : IsMulCommutative (Algebra.adjoin k ({K, K'} : Set U)) :=
    Algebra.isMulCommutative_adjoin k hcomm
  let κ : Algebra.adjoin k ({K, K'} : Set U) := ⟨K, Algebra.subset_adjoin (by simp)⟩
  let κ' : Algebra.adjoin k ({K, K'} : Set U) := ⟨K', Algebra.subset_adjoin (by simp)⟩
  have h := congrArg (Algebra.TensorProduct.map (Algebra.adjoin k ({K, K'} : Set U)).val
    (Algebra.adjoin k ({K, K'} : Set U)).val) (kBinom_tmul_eq_sum_of_comm hv κ κ' t)
  have hval : ∀ s, (Algebra.adjoin k ({K, K'} : Set U)).val (kBinom v κ κ' 0 s) =
      kBinom v K K' 0 s := fun s => map_kBinom _ v κ κ' 0 s
  rw [map_kBinom, map_sum] at h
  simp only [Algebra.TensorProduct.map_tmul, map_mul, map_pow, hval] at h
  exact h

end KBinomial

section Vandermonde

open Finset

/-- The Gaussian binomial coefficient `[m choose 0]` is `1`, for every integer `m`. -/
theorem qBinomialInt_zero_right {R : Type*} [CommRing R] (v : Rˣ) (m : ℤ) :
    qBinomialInt v m 0 = 1 := by
  rw [qBinomialInt]
  split_ifs
  · rw [qBinomial_zero_right]
  · rw [qBinomial_zero_right, pow_zero, mul_one]

/-- In the ground field, with `K = v ^ m` and `K' = v ^ (-m)`, the binomial element
`[K; 0 choose t]` is the Gaussian binomial coefficient `[m choose t]`, when `v` is not a root of
unity. -/
theorem kBinom_zpow {k : Type*} [Field k] {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (m : ℤ)
    (t : ℕ) :
    kBinom v ((v ^ m : kˣ) : k) (((v ^ m)⁻¹ : kˣ) : k) 0 t = qBinomialInt v m t := by
  have h := KBinomial.kBinom_smul_eq (K := ((v ^ m : kˣ) : k)) (K' := (((v ^ m)⁻¹ : kˣ) : k)) hv
    (x := (1 : k)) m (by rw [Units.val_zpow_eq_zpow_val])
    (by rw [← zpow_neg, Units.val_zpow_eq_zpow_val]) 0 t
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_one, add_zero, KBinomial.prod_qInt_eq_ite hv] at h
  exact h

/-- Vandermonde's identity for Gaussian binomial coefficients with integer upper arguments over
a field, at a parameter that is not a root of unity. -/
theorem qBinomialInt_add_of_field {k : Type*} [Field k] {v : kˣ}
    (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (a b : ℤ) (t : ℕ) :
    qBinomialInt v (a + b) t =
      ∑ j ∈ range (t + 1),
        ((v ^ a : kˣ) : k) ^ j * qBinomialInt v a (t - j) *
          ((((v ^ b)⁻¹ : kˣ) : k) ^ (t - j) * qBinomialInt v b j) := by
  have h := KBinomial.kBinom_mul_eq_sum (A := k) hv ((v ^ a : kˣ) : k) (((v ^ a)⁻¹ : kˣ) : k)
    ((v ^ b : kˣ) : k) (((v ^ b)⁻¹ : kˣ) : k) t
  rw [← Units.val_mul, ← Units.val_mul, ← mul_inv, ← zpow_add, kBinom_zpow hv] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  rw [kBinom_zpow hv, kBinom_zpow hv]

/-- Ring homomorphisms commute with inverses of integer powers of units. -/
theorem map_val_zpow_inv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ) (m : ℤ) :
    f (((v ^ m)⁻¹ : Rˣ) : R) = (((Units.map (f : R →* S) v ^ m)⁻¹ : Sˣ) : S) := by
  rw [← map_zpow, ← map_inv]
  rfl

/-- Vandermonde's identity for Gaussian binomial coefficients with integer upper arguments, at
a unit `v` of a commutative ring:
`[a + b choose t] = ∑ j, v^(a j) [a choose t - j] v^(-b (t - j)) [b choose j]`.  It holds at the
variable of `ℤ[X, X⁻¹]`, inside the field `ℚ(X)`, and is carried to every unit by
specialisation. -/
theorem qBinomialInt_add {B : Type*} [CommRing B] (v : Bˣ) (a b : ℤ) (t : ℕ) :
    qBinomialInt v (a + b) t =
      ∑ j ∈ range (t + 1),
        ((v ^ a : Bˣ) : B) ^ j * qBinomialInt v a (t - j) *
          ((((v ^ b)⁻¹ : Bˣ) : B) ^ (t - j) * qBinomialInt v b j) := by
  let _ := specializationAlgebra B v
  have key : qBinomialInt (laurentUnit ℤ ℚ) (a + b) t =
      ∑ j ∈ range (t + 1),
        ((laurentUnit ℤ ℚ ^ a : (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ) ^ j *
            qBinomialInt (laurentUnit ℤ ℚ) a (t - j) *
          ((((laurentUnit ℤ ℚ ^ b)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ) ^
            (t - j) * qBinomialInt (laurentUnit ℤ ℚ) b j) := by
    apply algebraMap_laurentSubalgebra_injective ℤ ℚ
    rw [map_sum, map_qBinomialInt, map_laurentUnit]
    simp only [map_mul, map_pow, map_qBinomialInt, map_val_zpow, map_val_zpow_inv,
      map_laurentUnit]
    exact qBinomialInt_add_of_field
      (fun n hn => genericParameter_pow_ne_one ℚ hn) a b t
  have h := congrArg (algebraMap (laurentSubalgebra ℤ ℚ) B) key
  rw [map_sum, map_qBinomialInt, map_specialization_laurentUnit] at h
  simp only [map_mul, map_pow, map_qBinomialInt, map_val_zpow, map_val_zpow_inv,
    map_specialization_laurentUnit] at h
  exact h

end Vandermonde


variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

namespace Uq

variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}

/-- The coproduct of the binomial element `[K_i; 0 choose t]` of `U_q(𝔤)`:
`Δ [K_i; 0 choose t] = ∑ j, K_i^j [K_i; 0 choose t - j] ⊗ K_i^(-(t - j)) [K_i; 0 choose j]`. -/
theorem comul_kBinom_zero (i : I) (hv : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1) (t : ℕ) :
    comul k q R (kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) 0 t) =
      ∑ j ∈ Finset.range (t + 1),
        (K k q R (R.root i) ^ j *
          kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) 0 (t - j)) ⊗ₜ[k]
        (K k q R (-R.root i) ^ (t - j) *
          kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) 0 j) := by
  rw [map_kBinom, comul_K, comul_K]
  exact KBinomial.kBinom_tmul_eq_sum hv _ _ ((K_mul_K_neg _).trans (K_neg_mul_K _).symm) t

end Uq

namespace RestrictedUq

section Comul

variable (R : LatticeDatum C Λ) (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The coproduct of the restricted quantum group on Lusztig's binomial elements:
`Δ [K_i; 0 choose t] = ∑ j, K_i^j [K_i; 0 choose t - j] ⊗ K_i^(-(t - j)) [K_i; 0 choose j]`. -/
theorem comul_kBinomial_zero (i : I) (t : ℕ) :
    Coalgebra.comul (R := B) (kBinomial R B ζ i 0 t) =
      ∑ j ∈ Finset.range (t + 1),
        (K R B ζ (R.root i) ^ j * kBinomial R B ζ i 0 (t - j)) ⊗ₜ[B]
          (K R B ζ (-R.root i) ^ (t - j) * kBinomial R B ζ i 0 j) := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  let κ : Λ → Uq.lusztigForm ℤ ℚ R := fun μ =>
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩
  let β : ℕ → Uq.lusztigForm ℤ ℚ R := fun s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) 0 s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv 0 s⟩
  have h := comul_tmul R B ζ (Finset.range (t + 1))
    (fun j => κ (R.root i) ^ j * β (t - j)) (fun j => κ (-R.root i) ^ (t - j) * β j) 1 (β t) (by
      change Uq.comul (RatFunc ℚ) (genericParameter ℚ) R _ = _
      exact Uq.comul_kBinom_zero i hv t)
  refine h.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ofLusztigForm R B ζ (κ (R.root i) ^ j * β (t - j)) =
      K R B ζ (R.root i) ^ j * kBinomial R B ζ i 0 (t - j) := by
    rw [map_mul, map_pow]
    rfl
  have e2 : ofLusztigForm R B ζ (κ (-R.root i) ^ (t - j) * β j) =
      K R B ζ (-R.root i) ^ (t - j) * kBinomial R B ζ i 0 j := by
    rw [map_mul, map_pow]
    rfl
  rw [← e1, ← e2]
  rfl

end Comul

section Weight

open Finset
open scoped TensorProduct

variable {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ}
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]

omit [Algebra ℚ B] in
/-- On a weight vector of weight `x` the element `K_i⁻¹` acts as the scalar `ζ_i ^ (-x i)`. -/
theorem K_neg_root_apply_of_mem_weightSpace
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x : I → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) (i : I) :
    ρ (K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i)) v =
      ((((ζ ^ C.d i) ^ x i)⁻¹ : Bˣ) : B) • v := by
  have h1 : ρ (K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i))
      (ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i)) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, K_mul_K, neg_add_cancel, K_zero, map_one,
      Module.End.one_apply]
  rw [(hv i).1, map_smul] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, Units.inv_mul, one_smul]

omit [Algebra ℚ B] in
/-- On a weight vector of weight `x` the power `K_i ^ j` acts as the scalar `ζ_i ^ (j x i)`. -/
theorem K_root_pow_apply_of_mem_weightSpace
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x : I → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) (i : I) (j : ℕ) :
    ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) ^ j) v =
      (((ζ ^ C.d i) ^ x i : Bˣ) : B) ^ j • v := by
  induction j with
  | zero => rw [pow_zero, pow_zero, map_one, Module.End.one_apply, one_smul]
  | succ j ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, (hv i).1, map_smul, ih, smul_smul, pow_succ,
      mul_comm]

omit [Algebra ℚ B] in
/-- On a weight vector of weight `x` the power `K_i ^ (-j)` acts as the scalar
`ζ_i ^ (-j x i)`. -/
theorem K_neg_root_pow_apply_of_mem_weightSpace
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x : I → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) (i : I) (j : ℕ) :
    ρ (K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i) ^ j) v =
      ((((ζ ^ C.d i) ^ x i)⁻¹ : Bˣ) : B) ^ j • v := by
  induction j with
  | zero => rw [pow_zero, pow_zero, map_one, Module.End.one_apply, one_smul]
  | succ j ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, K_neg_root_apply_of_mem_weightSpace hv i,
      map_smul, ih, smul_smul, pow_succ, mul_comm]

/-- The tensor product of a weight vector of weight `x` and a weight vector of weight `y` is a
weight vector of weight `x + y`. -/
theorem tmul_mem_weightSpace
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
    {σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W} {x y : I → ℤ}
    {v : V} {w : W} (hv : v ∈ weightSpace ρ x) (hw : w ∈ weightSpace σ y) :
    v ⊗ₜ[B] w ∈ weightSpace (Hopf.tensorRep ρ σ) (x + y) := by
  intro i
  refine ⟨?_, fun t => ?_⟩
  · rw [Hopf.tensorRep_of_isGroupLikeElem ρ σ (isGroupLikeElem_K _ B ζ _),
      TensorProduct.map_tmul, (hv i).1, (hw i).1, TensorProduct.smul_tmul_smul, Pi.add_apply,
      zpow_add, Units.val_mul]
  · rw [Hopf.tensorRep_apply, comul_kBinomial_zero, map_sum, map_sum, LinearMap.sum_apply,
      Pi.add_apply, qBinomialInt_add, sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul,
      map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, (hv i).2, (hw i).2, map_smul,
      map_smul, K_root_pow_apply_of_mem_weightSpace hv, K_neg_root_pow_apply_of_mem_weightSpace hw,
      smul_smul, smul_smul, TensorProduct.smul_tmul_smul]
    congr 1
    ring

/-- The tensor product of two type 1 representations of the restricted quantum group is of
type 1. -/
theorem isTypeOne_tensorRep
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
    {σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W}
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) : IsTypeOne (Hopf.tensorRep ρ σ) := by
  rw [IsTypeOne, eq_top_iff]
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul v w =>
    have hv : v ∈ ⨆ x : I → ℤ, weightSpace ρ x := by rw [hρ]; exact Submodule.mem_top
    have hw : w ∈ ⨆ x : I → ℤ, weightSpace σ x := by rw [hσ]; exact Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem x v hv =>
      induction hw using Submodule.iSup_induction' with
      | mem y w hw =>
        exact Submodule.mem_iSup_of_mem (x + y) (tmul_mem_weightSpace hv hw)
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb

end Weight

section Action

open Finset
open scoped TensorProduct

variable {I : Type*} {C : CartanDatum I}
variable {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ}
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]

/-- The divided power `E_i^(r)` acts on a tensor product through its coproduct
`∑ s, ζ_i^(-s (r - s)) E_i^(s) ⊗ K_i^s E_i^(r - s)`. -/
theorem tensorRep_E_tmul
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W)
    (i : I) (r : ℕ) (v : V) (w : W) :
    Hopf.tensorRep ρ σ (E (RootDatum.rootLattice C) B ζ i r) (v ⊗ₜ[B] w) =
      ∑ s ∈ range (r + 1), ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (r - s))) •
        (ρ (E (RootDatum.rootLattice C) B ζ i s) v ⊗ₜ[B]
          σ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) ^ s)
            (σ (E (RootDatum.rootLattice C) B ζ i (r - s)) w)) := by
  rw [Hopf.tensorRep_apply, comul_E, map_sum, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, map_mul,
    Module.End.mul_apply]

/-- The divided power `F_i^(r)` acts on a tensor product through its coproduct
`∑ s, ζ_i^(s (r - s)) F_i^(s) K_i^(-(r - s)) ⊗ F_i^(r - s)`. -/
theorem tensorRep_F_tmul
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W)
    (i : I) (r : ℕ) (v : V) (w : W) :
    Hopf.tensorRep ρ σ (F (RootDatum.rootLattice C) B ζ i r) (v ⊗ₜ[B] w) =
      ∑ s ∈ range (r + 1), (((ζ ^ C.d i : Bˣ) : B) ^ (s * (r - s))) •
        (ρ (F (RootDatum.rootLattice C) B ζ i s)
            (ρ (K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i) ^ (r - s)) v)
          ⊗ₜ[B] σ (F (RootDatum.rootLattice C) B ζ i (r - s)) w) := by
  rw [Hopf.tensorRep_apply, comul_F, map_sum, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, map_mul,
    Module.End.mul_apply]

end Action

end RestrictedUq

end QuantumGroup
