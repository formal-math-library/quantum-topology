/-
The inverse of the braiding of a matrix module of a quantum group, by an explicit product formula.
-/
import Canon.Lemmas.QuantumInvariant.ProductFactors
import Canon.Lemmas.QuantumGroup.LusztigSerre

/-!
# The inverse of the braiding, written out

Let `ρ` be a module of finite dimension with a basis over the quantum group
`Uq K (s ^ D) (RootDatum.rootLattice C)`, given by matrices, which is the sum of its weight
spaces, at a parameter that is not a root of unity.  Its braiding along a reduced word `w` of the
longest element is, up to the exchange of the two factors, the product of the diagonal factor
`QuantumGroup.diagFactor` and of the root factors
`∑_t c_t(v_r) • E_r^(t) ⊗ F_r^(t)`, one for each position `r` of `w`
(`QuantumGroup.expFactor`), with `c_t(v) = v^(t(t+1)/2) (1 - v⁻²)^t [t]_v!`.

`Canon.Lemmas.QuantumGroup.RMatrixInverse` shows that this product has an inverse, by geometric
series.  This file gives the inverse as a product of the same shape: the inverse of a root factor
is the root factor with the coefficients `c_t(v_r⁻¹)`, by Gauss's identity for the Gaussian
binomial coefficients, and the inverse of the diagonal factor has the inverse scalars.

## Main definitions

* `QuantumGroup.rootCoeff v t`: the coefficient `c_t(v)`.
* `QuantumGroup.diagFactorInv C s ρ`, `QuantumGroup.expFactorInv C s ρ w`: the inverses of the two
  factors of the product formula.

## Main results

* `QuantumGroup.sum_range_rootCoeff`: the coefficient identity
  `∑_{j ≤ n} c_j(v) c_{n-j}(v⁻¹) [n choose j]² = δ_{n,0}`.
* `QuantumGroup.rootFactor_mul_rootFactor_inv`: the sums `∑ c_t(v) • E t ⊗ F t` and
  `∑ c_t(v⁻¹) • E t ⊗ F t` over divided powers are inverse to each other.
* `QuantumGroup.expFactor_mul_expFactorInv`, `QuantumGroup.diagFactor_mul_diagFactorInv`: each
  factor of the product formula times its inverse.
* `QuantumGroup.braiding_inv_eq`: the inverse of the braiding.
-/

open scoped TensorProduct

namespace QuantumGroup

section Coeff

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The coefficient `c_t(v) = v^(t(t+1)/2) (1 - v⁻²)^t [t]_v!` of `E^(t) ⊗ F^(t)` in a root
factor of the product formula for the R-matrix. -/
def rootCoeff (t : ℕ) : R :=
  ((v ^ (t * (t + 1) / 2) : Rˣ) : R) * (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ t * qFactorial v t

/-- The coefficient of `E^(0) ⊗ F^(0)` is `1`. -/
theorem rootCoeff_zero : rootCoeff v 0 = 1 := by
  simp [rootCoeff, qFactorial]

/-- One term of the convolution of the coefficients at `v` and at `v⁻¹`, weighted by the square
of a Gaussian binomial coefficient, is a term of Gauss's alternating sum. -/
theorem rootCoeff_mul_rootCoeff_inv_mul (m k : ℕ) (hk : k ≤ m + 1) :
    rootCoeff v (m + 1 - k) * rootCoeff v⁻¹ k * qBinomial v (m + 1) (m + 1 - k) ^ 2 =
      rootCoeff v (m + 1) * (qBinomial v (m + 1) k * (-((v ^ (-(m : ℤ)) : Rˣ) : R)) ^ k) := by
  have hB := qBinomial_mul_qFactorial v hk
  rw [qBinomial_symm v hk]
  obtain ⟨d, hd⟩ : ∃ d, m + 1 = k + d := ⟨m + 1 - k, by omega⟩
  have hdk : m + 1 - k = d := by omega
  rw [hdk] at hB ⊢
  have hW : (1 - ((v⁻¹ ^ (-2 : ℤ) : Rˣ) : R)) =
      -((v ^ (2 : ℤ) : Rˣ) : R) * (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) := by
    have h1 : ((v ^ (2 : ℤ) : Rˣ) : R) * ((v ^ (-2 : ℤ) : Rˣ) : R) = 1 := by
      rw [val_zpow_mul_val_zpow v (c := 0) (by norm_num), zpow_zero, Units.val_one]
    have h2 : (v⁻¹ ^ (-2 : ℤ) : Rˣ) = v ^ (2 : ℤ) := by
      rw [inv_zpow, zpow_neg, inv_inv]
    rw [h2]
    linear_combination -h1
  have hpow : (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ (m + 1) =
      (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ d * (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ k := by
    rw [hd, pow_add, mul_comm]
  have hunit : ((v ^ (d * (d + 1) / 2) : Rˣ) : R) * ((v⁻¹ ^ (k * (k + 1) / 2) : Rˣ) : R) *
      ((v ^ (2 : ℤ) : Rˣ) : R) ^ k =
        ((v ^ ((m + 1) * (m + 1 + 1) / 2) : Rˣ) : R) * ((v ^ (-(m : ℤ)) : Rˣ) : R) ^ k := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul]
    congr 1
    rw [inv_pow, ← zpow_natCast v (d * (d + 1) / 2), ← zpow_natCast v (k * (k + 1) / 2),
      ← zpow_neg, ← zpow_natCast (v ^ (2 : ℤ)) k, ← zpow_mul,
      ← zpow_natCast (v ^ (-(m : ℤ))) k, ← zpow_mul,
      ← zpow_natCast v ((m + 1) * (m + 1 + 1) / 2), ← zpow_add, ← zpow_add, ← zpow_add]
    congr 1
    have htri : ∀ a : ℕ, 2 * (a * (a + 1) / 2) = a * (a + 1) := fun a =>
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
    have h1 := htri d
    have h2 := htri k
    have h3 := htri (m + 1)
    rw [hd] at h3
    have hm : (m : ℤ) = k + d - 1 := by omega
    rw [hd, hm]
    zify at h1 h2 h3
    push_cast at h1 h2 h3 ⊢
    linarith
  unfold rootCoeff
  rw [hW, hpow, qFactorial_inv, mul_pow, neg_pow ((v ^ (2 : ℤ) : Rˣ) : R),
    neg_pow ((v ^ (-(m : ℤ)) : Rˣ) : R)]
  linear_combination ((-1) ^ k * (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ d *
      (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ k * qBinomial v (m + 1) k *
      (qFactorial v d * qFactorial v k * qBinomial v (m + 1) k)) * hunit +
    ((-1) ^ k * (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ d * (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ k *
      qBinomial v (m + 1) k * ((v ^ ((m + 1) * (m + 1 + 1) / 2) : Rˣ) : R) *
      ((v ^ (-(m : ℤ)) : Rˣ) : R) ^ k) * hB

/-- The coefficient sequences of the root factor at `v` and at `v⁻¹` are inverse to each other
for the convolution weighted by the squares of the Gaussian binomial coefficients, which is the
product of the sums `∑ c_t • E^(t) ⊗ F^(t)` of divided powers. -/
theorem sum_range_rootCoeff (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), rootCoeff v k * rootCoeff v⁻¹ (n - k) * qBinomial v n k ^ 2 =
      if n = 0 then 1 else 0 := by
  rcases n with _ | m
  · simp [rootCoeff_zero, qBinomial]
  · rw [if_neg (Nat.succ_ne_zero m), ← Finset.sum_range_reflect]
    have h : ∀ k ∈ Finset.range (m + 1 + 1),
        rootCoeff v (m + 1 + 1 - 1 - k) * rootCoeff v⁻¹ (m + 1 - (m + 1 + 1 - 1 - k)) *
          qBinomial v (m + 1) (m + 1 + 1 - 1 - k) ^ 2 =
        rootCoeff v (m + 1) * (qBinomial v (m + 1) k * (-((v ^ (-(m : ℤ)) : Rˣ) : R)) ^ k) := by
      intro k hk
      have hk' : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have e1 : m + 1 + 1 - 1 - k = m + 1 - k := by omega
      have e2 : m + 1 - (m + 1 - k) = k := by omega
      rw [e1, e2]
      exact rootCoeff_mul_rootCoeff_inv_mul v m k hk'
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, sum_qBinomial_mul_neg_pow_eq_zero, mul_zero]

end Coeff

section Exp

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The product of two sums `∑ c t • E t ⊗ F t` over divided powers: if the families `E t` and
`F t` multiply by Gaussian binomial coefficients, start at `1`, the `E t` vanish for large `t`,
and the coefficient sequences `c`, `c'` are inverse to each other for the convolution weighted by
the squares of the binomial coefficients, then the product of the two sums is `1`. -/
theorem finsum_smul_tmul_mul_finsum_smul_tmul (v : kˣ) (E F : ℕ → B) (c c' : ℕ → k)
    (hE0 : E 0 = 1) (hF0 : F 0 = 1)
    (hE : ∀ t u, E t * E u = qBinomial v (t + u) t • E (t + u))
    (hF : ∀ t u, F t * F u = qBinomial v (t + u) t • F (t + u))
    (hN : ∃ N : ℕ, ∀ t, N ≤ t → E t = 0)
    (hc : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), c j * c' (n - j) * qBinomial v n j ^ 2 =
      if n = 0 then 1 else 0) :
    (∑ᶠ t : ℕ, c t • (E t ⊗ₜ[k] F t)) * (∑ᶠ t : ℕ, c' t • (E t ⊗ₜ[k] F t)) = 1 := by
  obtain ⟨N, hN⟩ := hN
  have hfin : ∀ a : ℕ → k, (∑ᶠ t : ℕ, a t • (E t ⊗ₜ[k] F t)) =
      ∑ t ∈ Finset.range (N + 1), a t • (E t ⊗ₜ[k] F t) := by
    intro a
    refine finsum_eq_sum_of_support_subset _ fun t ht => ?_
    by_contra hcon
    apply ht
    have h0 : E t = 0 := hN t (by
      have : t ∉ Finset.range (N + 1) := fun h => hcon (by exact_mod_cast h)
      rw [Finset.mem_range] at this
      omega)
    simp [h0]
  set g : ℕ → ℕ → B ⊗[k] B := fun t u =>
    (c t * c' u * qBinomial v (t + u) t ^ 2) • (E (t + u) ⊗ₜ[k] F (t + u)) with hg
  have hterm : ∀ t u, c t • (E t ⊗ₜ[k] F t) * c' u • (E u ⊗ₜ[k] F u) = g t u := by
    intro t u
    rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, hE, hF,
      TensorProduct.smul_tmul_smul, smul_smul, hg]
    congr 1
    ring
  have hzero : ∀ t u, N + 1 ≤ t + u → g t u = 0 := by
    intro t u h
    rw [hg]
    simp only
    rw [hN (t + u) (by omega), TensorProduct.zero_tmul, smul_zero]
  have hflip := Finset.sum_range_diag_flip (N + 1) g
  have hinner : ∀ t ∈ Finset.range (N + 1), ∑ u ∈ Finset.range (N + 1), g t u =
      ∑ u ∈ Finset.range (N + 1 - t), g t u := by
    intro t _
    refine (Finset.sum_subset (Finset.range_subset_range.2 (Nat.sub_le _ _)) fun u _ hu => ?_).symm
    rw [Finset.mem_range] at hu
    exact hzero t u (by omega)
  have hdiag : ∀ n ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (n + 1), g j (n - j) =
      (if n = 0 then (1 : k) else 0) • (E n ⊗ₜ[k] F n) := by
    intro n _
    rw [← hc n, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + (n - j) = n := by
      have := Finset.mem_range.1 hj
      omega
    rw [hg]
    simp only
    rw [hj']
  rw [hfin c, hfin c', Finset.sum_mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_congr rfl hinner, ← hflip, Finset.sum_congr rfl hdiag, Finset.sum_range_succ',
    if_pos rfl, one_smul, hE0, hF0]
  simp [Algebra.TensorProduct.one_def]

/-- A root factor `∑ c_t(v) • E t ⊗ F t` of the product formula and the sum with the
coefficients at `v⁻¹` are inverse to each other. -/
theorem rootFactor_mul_rootFactor_inv (v : kˣ) (E F : ℕ → B) (hE0 : E 0 = 1) (hF0 : F 0 = 1)
    (hE : ∀ t u, E t * E u = qBinomial v (t + u) t • E (t + u))
    (hF : ∀ t u, F t * F u = qBinomial v (t + u) t • F (t + u))
    (hN : ∃ N : ℕ, ∀ t, N ≤ t → E t = 0) :
    (∑ᶠ t : ℕ, rootCoeff v t • (E t ⊗ₜ[k] F t)) *
        (∑ᶠ t : ℕ, rootCoeff v⁻¹ t • (E t ⊗ₜ[k] F t)) = 1 ∧
      (∑ᶠ t : ℕ, rootCoeff v⁻¹ t • (E t ⊗ₜ[k] F t)) *
        (∑ᶠ t : ℕ, rootCoeff v t • (E t ⊗ₜ[k] F t)) = 1 :=
  ⟨finsum_smul_tmul_mul_finsum_smul_tmul v E F _ _ hE0 hF0 hE hF hN (sum_range_rootCoeff v),
    finsum_smul_tmul_mul_finsum_smul_tmul v E F _ _ hE0 hF0 hE hF hN fun n => by
      simpa only [inv_inv, qBinomial_inv] using sum_range_rootCoeff v⁻¹ n⟩

end Exp

section List

variable {R : Type*} [Monoid R]

/-- The product of a list times the product, in the reverse order, of right inverses of its
entries is `1`. -/
theorem prod_ofFn_mul_prod_reverse_ofFn : ∀ {n : ℕ} (f g : Fin n → R), (∀ i, f i * g i = 1) →
    (List.ofFn f).prod * (List.ofFn g).reverse.prod = 1
  | 0, _, _, _ => by simp
  | n + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton]
    calc f 0 * (List.ofFn fun i : Fin n => f i.succ).prod *
          ((List.ofFn fun i : Fin n => g i.succ).reverse.prod * g 0)
        = f 0 * ((List.ofFn fun i : Fin n => f i.succ).prod *
          (List.ofFn fun i : Fin n => g i.succ).reverse.prod) * g 0 := by simp only [mul_assoc]
      _ = 1 := by
        rw [prod_ofFn_mul_prod_reverse_ofFn _ _ fun i => h i.succ, mul_one, h 0]

end List

section Module

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The inverse of the diagonal factor of the product formula of the module `ρ`: the sum of the
`s ^ (-D (λ, μ)) • P_λ ⊗ P_μ` over the pairs of weights. -/
noncomputable def diagFactorInv : Matrix ι ι K ⊗[K] Matrix ι ι K :=
  ∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ (-C.scaledWeightForm x.1 x.2) : Kˣ) : K) •
    (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2)

/-- The inverse of the second factor of the product formula of the module `ρ` along the word
`w`: the product, over the positions `r` of `w` in the reverse order, of the sums
`∑_t c_t(v_r⁻¹) • E_r^(t) ⊗ F_r^(t)`, the root factors of `expFactor` with the coefficients taken
at the inverse parameters. -/
noncomputable def expFactorInv (w : List I) : Matrix ι ι K ⊗[K] Matrix ι ι K :=
  (List.ofFn fun r : Fin w.length =>
    ∑ᶠ t : ℕ, rootCoeff ((s ^ C.index) ^ C.d (w.get r))⁻¹ t •
      (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
          (w.take r) (eDiv C s ρ (w.get r) t) ⊗ₜ[K]
        braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
          (w.take r) (fDiv C s ρ (w.get r) t))).reverse.prod

variable {C s ρ}

/-- The second factor of the product formula is the ordered product of the root factors
`∑_t c_t(v_r) • E_r^(t) ⊗ F_r^(t)` with the coefficients `rootCoeff`. -/
theorem expFactor_eq_prod (w : List I) :
    expFactor C s ρ w = (List.ofFn fun r : Fin w.length =>
      ∑ᶠ t : ℕ, rootCoeff ((s ^ C.index) ^ C.d (w.get r)) t •
        (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            (w.take r) (eDiv C s ρ (w.get r) t) ⊗ₜ[K]
          braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            (w.take r) (fDiv C s ρ (w.get r) t))).prod :=
  rfl

/-- The diagonal factor times its inverse. -/
theorem diagFactor_mul_diagFactorInv (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) : diagFactor C s ρ * diagFactorInv C s ρ = 1 :=
  finsum_smul_proj_tmul_proj_mul (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
    (fun μ ν => ((s ^ (-C.scaledWeightForm μ ν) : Kˣ) : K)) (weightProj C s ρ)
    (fun μ ν => by rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one])
    (weightProj_mul_self hq hW) (fun μ ν h => weightProj_mul_of_ne hq hW h)
    (finite_setOf_weightProj_ne_zero hq hW) (finsum_weightProj hq hW)

/-- Each root factor of the product formula of a module, along any word, is inverse to the sum
with the coefficients at the inverse parameter. -/
theorem rootFactor_mul_rootFactor_inv_matrix (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (u : List I) (i : I) :
    (∑ᶠ t : ℕ, rootCoeff ((s ^ C.index) ^ C.d i) t •
        (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            u (eDiv C s ρ i t) ⊗ₜ[K]
          braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            u (fDiv C s ρ i t))) *
      (∑ᶠ t : ℕ, rootCoeff ((s ^ C.index) ^ C.d i)⁻¹ t •
        (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            u (eDiv C s ρ i t) ⊗ₜ[K]
          braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            u (fDiv C s ρ i t))) = 1 ∧
    (∑ᶠ t : ℕ, rootCoeff ((s ^ C.index) ^ C.d i)⁻¹ t •
        (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            u (eDiv C s ρ i t) ⊗ₜ[K]
          braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            u (fDiv C s ρ i t))) *
      (∑ᶠ t : ℕ, rootCoeff ((s ^ C.index) ^ C.d i) t •
        (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            u (eDiv C s ρ i t) ⊗ₜ[K]
          braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            u (fDiv C s ρ i t))) = 1 := by
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  obtain ⟨g, -, g', -, h1, h2, h3⟩ := exists_braidConj_eq_mul_mul (⊤ : Subring (Matrix ι ι K))
    (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
    (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).1)
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).2) u
  simp only [h3]
  have hconj : ∀ x y : Matrix ι ι K, g * x * g' * (g * y * g') = g * (x * y) * g' := by
    intro x y
    calc g * x * g' * (g * y * g') = g * x * (g' * g) * y * g' := by simp only [mul_assoc]
      _ = g * (x * y) * g' := by rw [h2, mul_one, mul_assoc g x y]
  refine rootFactor_mul_rootFactor_inv ((s ^ C.index) ^ C.d i) (fun t => g * eDiv C s ρ i t * g')
    (fun t => g * fDiv C s ρ i t * g') ?_ ?_ (fun t u => ?_) (fun t u => ?_) ⟨N, fun t ht => ?_⟩
  · rw [eDiv, dividedPower_zero, map_one, mul_one, h1]
  · rw [fDiv, dividedPower_zero, map_one, mul_one, h1]
  · rw [hconj, eDiv, eDiv, eDiv, ← map_mul, dividedPower_mul_dividedPower _ _
      (KBinomial.qFactorial_ne_zero (pow_d_pow_ne_one hq i) _), map_smul, mul_smul_comm,
      smul_mul_assoc]
  · rw [hconj, fDiv, fDiv, fDiv, ← map_mul, dividedPower_mul_dividedPower _ _
      (KBinomial.qFactorial_ne_zero (pow_d_pow_ne_one hq i) _), map_smul, mul_smul_comm,
      smul_mul_assoc]
  · rw [eDiv, (hN i t ht).1, mul_zero, zero_mul]

/-- The second factor of the product formula times its inverse. -/
theorem expFactor_mul_expFactorInv (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (w : List I) :
    expFactor C s ρ w * expFactorInv C s ρ w = 1 :=
  prod_ofFn_mul_prod_reverse_ofFn _ _ fun r =>
    (rootFactor_mul_rootFactor_inv_matrix hq hW (w.take r) (w.get r)).1

/-- **The inverse of the braiding.**  For a module that is the sum of its weight spaces, at a
parameter that is not a root of unity, the inverse of the braiding along a reduced word of the
longest element is given by the product formula with the factors inverted and in the reverse
order: the root factors with the coefficients at the inverse parameters, then the inverse of the
diagonal factor. -/
theorem braiding_inv_eq (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w) :
    (braiding C s ρ ρ w)⁻¹ = (Matrix.kroneckerAlgEquiv ι ι K
      (expFactorInv C s ρ w * diagFactorInv C s ρ)).submatrix Prod.swap id := by
  refine Matrix.inv_eq_right_inv ?_
  have h2 := Matrix.submatrix_mul_equiv (Matrix.kroneckerAlgEquiv ι ι K
      (diagFactor C s ρ * expFactor C s ρ w))
    (Matrix.kroneckerAlgEquiv ι ι K (expFactorInv C s ρ w * diagFactorInv C s ρ)) id
    (Equiv.prodComm ι ι) id
  rw [Equiv.coe_prodComm] at h2
  have h1 : diagFactor C s ρ * expFactor C s ρ w *
      (expFactorInv C s ρ w * diagFactorInv C s ρ) = 1 := by
    calc diagFactor C s ρ * expFactor C s ρ w * (expFactorInv C s ρ w * diagFactorInv C s ρ)
        = diagFactor C s ρ * (expFactor C s ρ w * expFactorInv C s ρ w) *
          diagFactorInv C s ρ := by simp only [mul_assoc]
      _ = 1 := by
        rw [expFactor_mul_expFactorInv hq hW, mul_one, diagFactor_mul_diagFactorInv hq hW]
  rw [braiding_eq_submatrix hw, h2, ← map_mul, h1, map_one, Matrix.submatrix_id_id]

end Module

end QuantumGroup
