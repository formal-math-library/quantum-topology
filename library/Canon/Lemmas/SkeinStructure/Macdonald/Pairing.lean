/-
Macdonald's scalar product in the coordinates of the power sums.
-/
import Canon.Lemmas.SkeinStructure.Interface.Macdonald
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Canon.SymmetricFunction.Macdonald
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Macdonald's scalar product

Over a field of characteristic zero the symmetric functions are the polynomials in the power
sums.  In these coordinates Macdonald's scalar product is diagonal, and on Schur functions it is
`SymmetricFunction.schurPairing`.

## Main definitions

* `SkeinStructure.Macdonald.powerSumCoords`: the expansion in power sums.
* `SkeinStructure.Macdonald.pairing q t`: the scalar product in these coordinates.

## Main results

* `SkeinStructure.Macdonald.pairing_schur`: its values on Schur functions.
* `SkeinStructure.Macdonald.sum_coeff_mul_coeff_mul_centralizer`: at `q = t` the Schur functions
  are orthonormal.
* `SkeinStructure.Macdonald.schurPairing_inv`: inverting both parameters rescales each degree.
* `SkeinStructure.Macdonald.isMacdonaldFunction_inv_iff`: it keeps the Macdonald functions.
* `SkeinStructure.Macdonald.eq_zero_of_pairing_eq_zero`: the scalar product is non-degenerate.
-/

noncomputable section

open MvPolynomial SymmetricFunction

namespace SkeinStructure.Macdonald

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient-wise inclusion of the polynomials over `ℚ`. -/
abbrev rationalMap : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ K :=
  MvPolynomial.map (algebraMap ℚ K)

/-- A substitution of rational polynomials commutes with the inclusion of `ℚ`. -/
theorem algHom_rationalMap {φ : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K}
    {ψ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ}
    (h : ∀ m, φ (X m) = rationalMap (ψ (X m))) (p : MvPolynomial ℕ ℚ) :
    φ (rationalMap p) = rationalMap (ψ p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have h1 : φ (C (algebraMap ℚ K r)) = C (algebraMap ℚ K r) := φ.commutes _
    have h2 : ψ (C r) = C r := ψ.commutes _
    rw [MvPolynomial.map_C, h1, h2, MvPolynomial.map_C]
  | add p p' hp hp' => rw [map_add, map_add, hp, hp', map_add, map_add]
  | mul_X p m hp => rw [map_mul, map_mul, hp, MvPolynomial.map_X, h, map_mul, map_mul]

variable (K) in
/-- The expansion of a symmetric function in power sums, the variable of index `m` standing for
`p_(m+1)` on the right and for `h_(m+1)` on the left. -/
def powerSumCoords : MvPolynomial ℕ K ≃ₐ[K] MvPolynomial ℕ K :=
  AlgEquiv.ofAlgHom
    (aeval fun m => rationalMap (powerSumEquiv (X m)))
    (aeval fun m => rationalMap (powerSumEquiv.symm (X m)))
    (algHom_ext fun m => by
      rw [AlgHom.comp_apply, aeval_X,
        algHom_rationalMap (ψ := powerSumEquiv.toAlgHom) (fun j => by simp)]
      simp)
    (algHom_ext fun m => by
      rw [AlgHom.comp_apply, aeval_X,
        algHom_rationalMap (ψ := powerSumEquiv.symm.toAlgHom) (fun j => by simp)]
      simp)

/-- The expansion commutes with the inclusion of `ℚ`. -/
theorem powerSumCoords_rationalMap (p : MvPolynomial ℕ ℚ) :
    powerSumCoords K (rationalMap p) = rationalMap (powerSumEquiv p) :=
  algHom_rationalMap (φ := (powerSumCoords K).toAlgHom) (ψ := powerSumEquiv.toAlgHom)
    (fun m => by simp [powerSumCoords]) p

/-- The Schur functions over `K` come from those over `ℚ`. -/
theorem rationalMap_schur (A : YoungDiagram) :
    (rationalMap (schur ℚ A) : MvPolynomial ℕ K) = schur K A := by
  simp only [rationalMap, schur, RingHom.map_det, RingHom.mapMatrix_apply]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [Matrix.map_apply, Matrix.of_apply, complete]
  split_ifs <;> simp

/-- The Schur functions in the coordinates of the power sums. -/
theorem powerSumCoords_schur (A : YoungDiagram) :
    powerSumCoords K (schur K A) = rationalMap (powerSumExpansion A) := by
  rw [← rationalMap_schur, powerSumCoords_rationalMap]
  simp [powerSumEquiv, powerSumExpansion]

/-- The factor `(1 - q^n) / (1 - t^n)` of the part `n = m + 1`. -/
def partRatio (q t : K) (m : ℕ) : K :=
  (1 - q ^ (m + 1)) / (1 - t ^ (m + 1))

/-- The number `⟨p_α, p_α⟩`. -/
def pairingWeight (q t : K) (α : ℕ →₀ ℕ) : K :=
  (cycleTypeCentralizer α : K) * α.prod fun m e => partRatio q t m ^ e

/-- Macdonald's scalar product in the coordinates of the power sums. -/
def pairing (q t : K) : MvPolynomial ℕ K →ₗ[K] MvPolynomial ℕ K →ₗ[K] K :=
  (basisMonomials ℕ K).constr K fun α => pairingWeight q t α • lcoeff K α

omit [CharZero K] in
/-- The scalar product with a monomial. -/
theorem pairing_monomial (q t : K) (α : ℕ →₀ ℕ) (c : K) (g : MvPolynomial ℕ K) :
    pairing q t (monomial α c) g = c * pairingWeight q t α * coeff α g := by
  have h : monomial α c = c • basisMonomials ℕ K α := by simp [smul_monomial]
  rw [h, map_smul, pairing, Module.Basis.constr_basis]
  simp [mul_assoc]

omit [CharZero K] in
/-- The scalar product as a sum over monomials. -/
theorem pairing_apply (q t : K) (f g : MvPolynomial ℕ K) :
    pairing q t f g = ∑ α ∈ f.support, coeff α f * pairingWeight q t α * coeff α g := by
  conv_lhs => rw [f.as_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun α _ => pairing_monomial q t α _ g

omit [CharZero K] in
/-- The scalar product is symmetric. -/
theorem pairing_comm (q t : K) (f g : MvPolynomial ℕ K) :
    pairing q t f g = pairing q t g f := by
  classical
  have key : ∀ f g : MvPolynomial ℕ K, pairing q t f g =
      ∑ α ∈ f.support ∪ g.support, coeff α f * pairingWeight q t α * coeff α g := fun f g => by
    rw [pairing_apply]
    refine Finset.sum_subset Finset.subset_union_left fun α _ hα => ?_
    rw [notMem_support_iff.1 hα, zero_mul, zero_mul]
  rw [key, key g f, Finset.union_comm]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- The scalar product of two Schur functions. -/
theorem pairing_schur (q t : K) (A B : YoungDiagram) :
    pairing q t (powerSumCoords K (schur K A)) (powerSumCoords K (schur K B)) =
      schurPairing q t A B := by
  classical
  rw [pairing_apply, powerSumCoords_schur, powerSumCoords_schur,
    support_map_of_injective _ (algebraMap ℚ K).injective, schurPairing_eq]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [rationalMap, coeff_map, pairingWeight, partRatio, eq_ratCast]
  push_cast
  ring

/-- The Schur functions are orthonormal in the product `⟨p_α, p_β⟩ = δ z_α`. -/
theorem sum_coeff_mul_coeff_mul_centralizer (A B : YoungDiagram) :
    ∑ α ∈ (powerSumExpansion A).support, (powerSumExpansion A).coeff α *
        ((powerSumExpansion B).coeff α * cycleTypeCentralizer α) = if A = B then 1 else 0 := by
  classical
  have hs : schur ℚ A =
      aeval (fun m => powerSum ℚ (m + 1)) (powerSumExpansion A) :=
    (powerSumEquiv.symm_apply_apply (schur ℚ A)).symm
  have h := congrArg (fun f => (schurBasis ℚ).repr f B) hs
  simp only [← schurBasis_apply, Module.Basis.repr_self, Finsupp.single_apply] at h
  rw [h]
  conv_rhs => rw [(powerSumExpansion A).as_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aeval_monomial, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
    schurBasis_repr_prod_powerSum, symmetricCharacter]
  ring

omit [CharZero K] in
/-- Inverting both parameters multiplies the factor of `p_n` by `(t / q)^n`. -/
theorem partRatio_inv {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (m : ℕ) :
    partRatio q⁻¹ t⁻¹ m = (t / q) ^ (m + 1) * partRatio q t m := by
  simp only [partRatio]
  generalize m + 1 = n
  rcases eq_or_ne (t ^ n) 1 with h | h
  · simp [h]
  · have h' : 1 - t ^ n ≠ 0 := sub_ne_zero.2 h.symm
    have h'' : t ^ n - 1 ≠ 0 := sub_ne_zero.2 h
    rw [inv_pow, inv_pow, div_pow]
    field_simp
    ring

/-- Inverting both parameters multiplies the scalar product in degree `d` by `(t / q)^d`. -/
theorem schurPairing_inv {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (A B : YoungDiagram) :
    schurPairing q⁻¹ t⁻¹ A B = (t / q) ^ A.card * schurPairing q t A B := by
  rw [schurPairing_eq, schurPairing_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hw := isWeightedHomogeneous_powerSumExpansion A (mem_support_iff.1 hα)
  have : (α.prod fun m e => ((1 - q⁻¹ ^ (m + 1)) / (1 - t⁻¹ ^ (m + 1))) ^ e) =
      (t / q) ^ A.card * α.prod fun m e => ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) ^ e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod,
      Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    have := partRatio_inv hq ht m
    simp only [partRatio] at this
    rw [this, mul_pow, ← pow_mul, smul_eq_mul, partWeight, mul_comm (m + 1)]
  rw [this]
  ring

omit [CharZero K] in
/-- Inverting both parameters keeps the Macdonald functions. -/
theorem isMacdonaldFunction_inv {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) {μ : YoungDiagram}
    {F : MvPolynomial ℕ K} (h : IsMacdonaldFunction q t μ F) :
    IsMacdonaldFunction q⁻¹ t⁻¹ μ F := by
  obtain ⟨_, ht', c, hc, hF, huniq⟩ := h
  have key : ∀ (c' : YoungDiagram →₀ K), (∀ A ∈ c'.support, DominanceLE A μ) → ∀ ν,
      c'.sum (fun A a => a * schurPairing q⁻¹ t⁻¹ A ν) =
        (t / q) ^ μ.card * c'.sum (fun A a => a * schurPairing q t A ν) := fun c' hle ν => by
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [schurPairing_inv hq ht, show A.card = μ.card from (hle A hA).1]
    ring
  have ht'' : ∀ k : ℕ, t⁻¹ ^ (k + 1) ≠ 1 := fun k h' =>
    ht' k (inv_eq_one.1 ((inv_pow t (k + 1)).symm.trans h'))
  refine isMacdonaldFunction_of_coeff ht'' c ⟨hc.1, hc.2.1, fun ν hν hne => ?_⟩ hF fun c' hc' =>
    huniq c' ⟨hc'.1, hc'.2.1, fun ν hν hne => ?_⟩
  · rw [key c hc.2.1, hc.2.2 ν hν hne, mul_zero]
  · exact (mul_eq_zero.1 ((key c' hc'.2.1 ν).symm.trans (hc'.2.2 ν hν hne))).resolve_left
      (pow_ne_zero _ (div_ne_zero ht hq))

omit [CharZero K] in
/-- The parameters `q`, `t` and their inverses have the same Macdonald functions. -/
theorem isMacdonaldFunction_inv_iff {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) {μ : YoungDiagram}
    {F : MvPolynomial ℕ K} : IsMacdonaldFunction q⁻¹ t⁻¹ μ F ↔ IsMacdonaldFunction q t μ F :=
  ⟨fun h => by simpa using isMacdonaldFunction_inv (inv_ne_zero hq) (inv_ne_zero ht) h,
    isMacdonaldFunction_inv hq ht⟩

omit [CharZero K] in
/-- The factors do not vanish when `q` and `t` are no roots of unity. -/
theorem partRatio_ne_zero {q t : K} (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (ht : ∀ k : ℕ, 0 < k → t ^ k ≠ 1) (m : ℕ) : partRatio q t m ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 (hq _ m.succ_pos).symm) (sub_ne_zero.2 (ht _ m.succ_pos).symm)

/-- The numbers `⟨p_α, p_α⟩` do not vanish. -/
theorem pairingWeight_ne_zero {q t : K} (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (ht : ∀ k : ℕ, 0 < k → t ^ k ≠ 1) (α : ℕ →₀ ℕ) : pairingWeight q t α ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos α).ne')
    (Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ (partRatio_ne_zero hq ht m))

/-- Only zero is orthogonal to every monomial of its own support. -/
theorem eq_zero_of_pairing_eq_zero {q t : K} (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (ht : ∀ k : ℕ, 0 < k → t ^ k ≠ 1) {f : MvPolynomial ℕ K}
    (h : ∀ α ∈ f.support, pairing q t (monomial α 1) f = 0) : f = 0 := by
  refine MvPolynomial.ext _ _ fun α => ?_
  rw [coeff_zero]
  by_contra hα
  have := h α (mem_support_iff.2 hα)
  rw [pairing_monomial, one_mul] at this
  exact mul_ne_zero (pairingWeight_ne_zero hq ht α) hα this

end SkeinStructure.Macdonald
