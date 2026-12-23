import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Projection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The first fundamental theorem for tensor powers of the plane

A matrix on the tensor power commuting with all `a ⊗ ⋯ ⊗ a`, `a ∈ SL(2, ℂ)`, is a combination
of permutations of the factors. Invariant classes modulo an invariant subspace lift to such
combinations, the action being unitarisable.
-/

open Matrix MvPolynomial
open scoped MatrixGroups InnerProductSpace

namespace Canon.CharacterVariety.GroupSkein

variable {n : ℕ}

/-- How often each pair of basis vectors occurs in a pair of indices. -/
noncomputable def pairCount (y x : Fin n → Fin 2) : Fin 2 × Fin 2 →₀ ℕ :=
  ∑ i, Finsupp.single (y i, x i) 1

theorem pairCount_apply (y x : Fin n → Fin 2) (p : Fin 2 × Fin 2) :
    pairCount y x p = Fintype.card {i // (y i, x i) = p} := by
  classical
  simp [pairCount, Fintype.card_subtype, Finsupp.single_apply]

/-- Indices with the same pair counts differ by a permutation of the factors. -/
theorem exists_perm_of_pairCount_eq {y x y' x' : Fin n → Fin 2}
    (h : pairCount y x = pairCount y' x') :
    ∃ σ : Equiv.Perm (Fin n), y' ∘ σ = y ∧ x' ∘ σ = x := by
  classical
  have e : ∀ p, {i // (y i, x i) = p} ≃ {i // (y' i, x' i) = p} := fun p =>
    Fintype.equivOfCardEq (by rw [← pairCount_apply, ← pairCount_apply, h])
  refine ⟨Equiv.ofFiberEquiv e, funext fun i => ?_, funext fun i => ?_⟩
  · exact congrArg Prod.fst (Equiv.ofFiberEquiv_map e i)
  · exact congrArg Prod.snd (Equiv.ofFiberEquiv_map e i)

/-- The matrix with ones at the indices of one pair count. -/
noncomputable def orbitMatrix (n : ℕ) (μ : Fin 2 × Fin 2 →₀ ℕ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun y x => if pairCount y x = μ then 1 else 0

theorem monomial_pairCount (y x : Fin n → Fin 2) :
    monomial (pairCount y x) (1 : ℂ) = ∏ i, X (y i, x i) := by
  rw [pairCount, monomial_sum_one]
  rfl

/-- The polynomial giving an entry of the commutator with a tensor power. -/
noncomputable def commutatorPolynomial (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (y z : Fin n → Fin 2) : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  ∑ x, monomial (pairCount x z) (Z y x) - ∑ x, monomial (pairCount y x) (Z x z)

theorem eval_commutatorPolynomial (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (y z : Fin n → Fin 2) (v : Fin 2 × Fin 2 → ℂ) :
    eval v (commutatorPolynomial Z y z) =
      (Z * tensorPower n (Matrix.of fun i j => v (i, j)) -
        tensorPower n (Matrix.of fun i j => v (i, j)) * Z) y z := by
  have h : ∀ (y x : Fin n → Fin 2) (c : ℂ),
      eval v (monomial (pairCount y x) c) = c * ∏ i, v (y i, x i) := fun y x c => by
    rw [show monomial (pairCount y x) c = C c * monomial (pairCount y x) 1 by
      rw [C_mul_monomial, mul_one], monomial_pairCount]
    simp
  simp only [commutatorPolynomial, map_sub, map_sum, h, Matrix.sub_apply, Matrix.mul_apply,
    tensorPower_apply, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem tensorPower_smul {R : Type*} [CommRing R] (c : R) (a : Matrix (Fin 2) (Fin 2) R) :
    tensorPower n (c • a) = c ^ n • tensorPower n a := by
  ext y x
  simp [tensorPower_apply, Finset.prod_mul_distrib]

/-- Commuting with `SL(2, ℂ)` is commuting with every orbit matrix. -/
theorem commute_orbitMatrix {Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hZ : ∀ a : SL(2, ℂ), Commute (tensorPower n (a : Matrix (Fin 2) (Fin 2) ℂ)) Z)
    (μ : Fin 2 × Fin 2 →₀ ℕ) : Commute (orbitMatrix n μ) Z := by
  let d : MvPolynomial (Fin 2 × Fin 2) ℂ := X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)
  have hd : d ≠ 0 := fun h => by
    have := congrArg (eval fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (1 : ℂ) else 0) h
    simp [d] at this
  have key : ∀ y z, commutatorPolynomial Z y z = 0 := fun y z => by
    refine (mul_eq_zero.1 (?_ : d * commutatorPolynomial Z y z = 0)).resolve_left hd
    refine MvPolynomial.funext fun v => ?_
    rw [map_mul, map_zero, eval_commutatorPolynomial]
    by_cases hdet : eval v d = 0
    · rw [hdet, zero_mul]
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (eval v d) two_pos
    have hs0 : s ≠ 0 := fun h => hdet (by rw [← hs, h]; simp)
    let a : SL(2, ℂ) := ⟨s⁻¹ • Matrix.of fun i j => v (i, j), by
      rw [det_smul, det_fin_two, Fintype.card_fin]
      simp [d] at hs ⊢
      rw [← hs, inv_mul_cancel₀ (pow_ne_zero 2 hs0)]⟩
    have hv : Matrix.of (fun i j => v (i, j)) = s • (a : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [show (a : Matrix (Fin 2) (Fin 2) ℂ) = s⁻¹ • Matrix.of fun i j => v (i, j) from rfl,
        smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [hv, tensorPower_smul, mul_smul_comm, smul_mul_assoc, (hZ a).eq, sub_self,
      Matrix.zero_apply, mul_zero]
  ext y z
  have := congrArg (coeff μ) (key y z)
  simp only [commutatorPolynomial, coeff_sub, coeff_sum, coeff_monomial, coeff_zero,
    sub_eq_zero] at this
  simp only [Matrix.mul_apply, orbitMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero]
  exact this.symm

/-- A matrix commuting with the permutations is a combination of orbit matrices. -/
theorem exists_eq_sum_orbitMatrix {Q : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hQ : ∀ σ, Commute (permMatrix σ) Q) :
    ∃ (s : Finset (Fin 2 × Fin 2 →₀ ℕ)) (c : (Fin 2 × Fin 2 →₀ ℕ) → ℂ),
      Q = ∑ μ ∈ s, c μ • orbitMatrix n μ := by
  classical
  let f : (Fin n → Fin 2) × (Fin n → Fin 2) → Fin 2 × Fin 2 →₀ ℕ := fun p => pairCount p.1 p.2
  have hinv : ∀ (σ : Equiv.Perm (Fin n)) y x, Q (y ∘ σ) (x ∘ σ) = Q y x := fun σ y x => by
    have h := congrFun (congrFun (hQ σ).eq (y ∘ σ)) x
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single y (fun w _ hw => by
        rw [permMatrix_apply, if_neg fun e => hw ?_, zero_mul]
        · exact (σ.surjective.injective_comp_right e).symm)
        (by simp),
      Finset.sum_eq_single (x ∘ σ) (fun w _ hw => by
        rw [permMatrix_apply, if_neg hw, mul_zero]) (by simp)] at h
    simpa [permMatrix_apply] using h.symm
  refine ⟨Finset.univ.image f, fun μ => if h : ∃ p, f p = μ then Q h.choose.1 h.choose.2 else 0, ?_⟩
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, orbitMatrix, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  have hex : ∃ p, f p = pairCount y x := ⟨(y, x), rfl⟩
  rw [if_pos (Finset.mem_image.2 ⟨(y, x), Finset.mem_univ _, rfl⟩), dif_pos hex]
  obtain ⟨σ, h1, h2⟩ := exists_perm_of_pairCount_eq hex.choose_spec
  rw [← h1, ← h2, hinv]

theorem mem_permSpan_of_forall_commute {Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hZ : ∀ a : SL(2, ℂ), Commute (tensorPower n (a : Matrix (Fin 2) (Fin 2) ℂ)) Z) :
    Z ∈ permSpan n := by
  classical
  have hcomm : ∀ Q, (∀ σ, Commute (permMatrix σ) Q) → Commute Z Q := fun Q hQ => by
    obtain ⟨s, c, rfl⟩ := exists_eq_sum_orbitMatrix hQ
    exact Commute.sum_right _ _ _ fun μ _ => ((commute_orbitMatrix hZ μ).symm).smul_right _
  let P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := (permSpan n).subtype.comp (projection n)
  let B : (Fin n → Fin 2) → (Fin n → Fin 2) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun k l => Matrix.of fun y x => P (Matrix.single x k 1) y l
  have hB : ∀ M y l, P M y l = ∑ k, (B k l * M) y k := fun M y l => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, Matrix.sum_apply, Matrix.mul_apply, B, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
    rw [show Matrix.single x k (M x k) = M x k • Matrix.single x k 1 by simp, map_smul,
      Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hBσ : ∀ k l σ, Commute (permMatrix σ) (B k l) := fun k l σ => by
    ext y x
    have h1 := hB (permMatrix σ * Matrix.single x k 1) y l
    rw [show P (permMatrix σ * Matrix.single x k 1) = permMatrix σ * P (Matrix.single x k 1) from
      projection_permMatrix_mul σ _, Finset.sum_eq_single k (fun j _ hj => by
        rw [← mul_assoc, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]) (by simp)] at h1
    rw [← mul_assoc, Matrix.mul_single_apply_same, mul_one] at h1
    rw [← h1, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hone : P 1 = 1 := by
    have h1 : (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) ∈ permSpan n :=
      permMatrix_one (n := n) ▸ permMatrix_mem_permSpan 1
    exact congrArg Subtype.val (projection_apply_of_mem ⟨1, h1⟩)
  have hPZ : P Z = Z := by
    ext y l
    calc P Z y l = ∑ k, (B k l * Z) y k := hB Z y l
      _ = ∑ k, ∑ x, Z y x * B k l x k := Finset.sum_congr rfl fun k _ => by
        rw [← (hcomm _ (hBσ k l)).eq, Matrix.mul_apply]
      _ = ∑ x, Z y x * P 1 x l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hB 1 x l, Finset.mul_sum]
        simp
      _ = Z y l := by rw [hone, ← Matrix.mul_apply, mul_one]
  rw [← hPZ]
  exact (projection n Z).2

theorem exists_sub_mem_forall_mem_permSpan {κ : Type*} [Fintype κ] (n : κ → ℕ)
    (K : Submodule ℂ (∀ k, Matrix (Fin (n k) → Fin 2) (Fin (n k) → Fin 2) ℂ))
    (hK : ∀ a : SL(2, ℂ), ∀ Z ∈ K,
      (fun k => tensorPower (n k) a.1 * Z k * tensorPower (n k) (a⁻¹ : SL(2, ℂ)).1) ∈ K)
    (Z : ∀ k, Matrix (Fin (n k) → Fin 2) (Fin (n k) → Fin 2) ℂ)
    (hZ : ∀ a : SL(2, ℂ),
      (fun k => tensorPower (n k) a.1 * Z k * tensorPower (n k) (a⁻¹ : SL(2, ℂ)).1) - Z ∈ K) :
    ∃ W, Z - W ∈ K ∧ ∀ k, W k ∈ permSpan (n k) := by
  let e : (∀ k, Matrix (Fin (n k) → Fin 2) (Fin (n k) → Fin 2) ℂ) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Σ k, (Fin (n k) → Fin 2) × (Fin (n k) → Fin 2)) :=
    { toFun := fun Y => WithLp.toLp 2 fun p => Y p.1 p.2.1 p.2.2
      invFun := fun v k => Matrix.of fun y x => v ⟨k, y, x⟩
      left_inv := fun Y => rfl
      right_inv := fun v => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : ∀ A B, ⟪e A, e B⟫_ℂ = ∑ k, ((A k)ᴴ * B k).trace := fun A B => by
    simp only [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_sigma, Fintype.sum_prod_type,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    rfl
  let conj : SL(2, ℂ) → (∀ k, Matrix (Fin (n k) → Fin 2) (Fin (n k) → Fin 2) ℂ) →
      ∀ k, Matrix (Fin (n k) → Fin 2) (Fin (n k) → Fin 2) ℂ :=
    fun a Y k => tensorPower (n k) a.1 * Y k * tensorPower (n k) (a⁻¹ : SL(2, ℂ)).1
  let K' := K.map e.toLinearMap
  let W := e.symm (e Z - K'.starProjection (e Z))
  have hWK : Z - W ∈ K := by
    obtain ⟨k, hk, hk'⟩ := Submodule.mem_map.1 (K'.starProjection_apply_mem (e Z))
    have : Z - W = k := e.injective (by simp [W, ← hk'])
    rwa [this]
  have hWo : ∀ Y ∈ K, ⟪e Y, e W⟫_ℂ = 0 := fun Y hY => by
    rw [show e W = e Z - K'.starProjection (e Z) by simp [W]]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hY)
      (K'.sub_starProjection_mem_orthogonal _)
  refine ⟨W, hWK, fun k => mem_permSpan_of_forall_commute fun a => ?_⟩
  have hconjW : conj a W - W ∈ K := by
    have h := sub_mem (hZ a) (sub_mem (hK a _ hWK) hWK)
    convert h using 1
    funext j
    simp only [conj, Pi.sub_apply, mul_sub, sub_mul]
    abel
  have hoW : ∀ Y ∈ K, ⟪e Y, e (conj a W)⟫_ℂ = 0 := fun Y hY => by
    let a' : SL(2, ℂ) := ⟨(a : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, by
      rw [det_conjTranspose, a.2, star_one]⟩
    have h1 : a'⁻¹ = ⟨((a⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, by
        rw [det_conjTranspose, (a⁻¹ : SL(2, ℂ)).2, star_one]⟩ := by
      refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
      show (a : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * _ᴴ = 1
      rw [← conjTranspose_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, conjTranspose_one]
    rw [← hWo _ (hK a' Y hY), he, he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1]
    simp only [conj, conjTranspose_mul, conjTranspose_tensorPower, conjTranspose_conjTranspose, a']
    rw [← mul_assoc ((Y j)ᴴ), trace_mul_comm]
    simp only [mul_assoc]
  have hzero : conj a W - W = 0 := by
    refine e.injective ((map_zero e).symm ▸ inner_self_eq_zero (𝕜 := ℂ).1 ?_)
    rw [map_sub e (conj a W) W, inner_sub_right, ← map_sub, hoW _ hconjW, hWo _ hconjW, sub_zero]
  have hk := congrFun (sub_eq_zero.1 hzero) k
  simp only [conj] at hk
  have hinv : tensorPower (n k) (a⁻¹ : SL(2, ℂ)).1 * tensorPower (n k) a.1 = 1 := by
    rw [← tensorPower_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, tensorPower_one]
  show tensorPower (n k) a.1 * W k = W k * tensorPower (n k) a.1
  conv_rhs => rw [← hk, mul_assoc, hinv, mul_one]

end Canon.CharacterVariety.GroupSkein
