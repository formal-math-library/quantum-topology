/-
The braiding of a module of a quantum group at the negative of the parameter.
-/
import Canon.Lemmas.QuantumInvariant.SignTwist.Module
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.QuantumInvariant.TensorGeneration

/-!
# The braiding at the negative of the parameter

Let `ρ` be a sum of highest weight modules at the parameter `v = s ^ D`, in a basis of weight
vectors, and `ρ'` the module at the parameter `v'` of `ζ * s` that arises from it by signs
(`QuantumInvariant.SignTwist.IsSignTwist`).  The braiding of `ρ'` arises from the one of `ρ` by
conjugation with a diagonal matrix of signs and multiplication by powers of `ζ` that depend on the
colours only.

## Main definitions

* `QuantumInvariant.SignTwist.pairSign`: the signs.
* `QuantumInvariant.SignTwist.twistBraiding`: the matrix with the signs and the powers of `ζ`.

## Main results

* `QuantumInvariant.SignTwist.IsSignTwist.braiding_eq`: it is the braiding of the module `ρ'`.
-/

open scoped Kronecker

namespace QuantumInvariant

namespace SignTwist

open QuantumGroup IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign at a pair of basis vectors. -/
noncomputable def pairSign (ζ : Kˣ) (col β : ι → I → ℤ) (a b : ι) : Kˣ :=
  (ζ ^ C.index) ^ (C.halfForm (β a) (β b) + C.form (β b) (col a))

/-- The matrix `c` of a braiding, conjugated with the signs of the pairs of basis vectors and
multiplied by the powers `ζ ^ (D (λ, μ))` at the pairs of colours `λ`, `μ`. -/
noncomputable def twistBraiding (ζ : Kˣ) (col β : ι → I → ℤ) (c : Matrix (ι × ι) (ι × ι) K) :
    Matrix (ι × ι) (ι × ι) K :=
  Matrix.of fun p q => (((pairSign C ζ col β p.1 p.2)⁻¹ *
    ζ ^ C.scaledWeightForm (col q.1) (col q.2) * pairSign C ζ col β q.1 q.2 : Kˣ) : K) * c p q

variable {C} {ζ : Kˣ} {col β : ι → I → ℤ}

omit [DecidableEq ι] in
/-- If a matrix `T` preserves the colours and commutes with `c`, then the matrix with the signs of
the pairs of basis vectors and further factors `τ` commutes with the twist of `c`, when `c`
preserves `τ`. -/
theorem twistBraiding_mul_comm {c T T' : Matrix (ι × ι) (ι × ι) K} (hcT : c * T = T * c)
    {τ : ι × ι → Kˣ} (hτ : ∀ p q, c p q ≠ 0 → τ p = τ q)
    (hT : ∀ p q, T p q ≠ 0 → col p.1 = col q.1 ∧ col p.2 = col q.2)
    (hT' : ∀ p q, T' p q =
      (((pairSign C ζ col β p.1 p.2)⁻¹ * τ q * pairSign C ζ col β q.1 q.2 : Kˣ) : K) * T p q) :
    twistBraiding C ζ col β c * T' = T' * twistBraiding C ζ col β c := by
  ext p q
  have h1 : (twistBraiding C ζ col β c * T') p q =
      (((pairSign C ζ col β p.1 p.2)⁻¹ * τ q * pairSign C ζ col β q.1 q.2 *
        ζ ^ C.scaledWeightForm (col q.1) (col q.2) : Kˣ) : K) * (c * T) p q := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hT', twistBraiding, Matrix.of_apply]
    by_cases h : T r q = 0
    · rw [h, mul_zero, mul_zero, mul_zero, mul_zero]
    · rw [(hT r q h).1, (hT r q h).2, mul_mul_mul_comm, ← Units.val_mul]
      congr 2
      rw [mul_assoc _ (τ q), ← mul_assoc _ _ (τ q * _), mul_inv_cancel_right]
      ac_rfl
  have h2 : (T' * twistBraiding C ζ col β c) p q =
      (((pairSign C ζ col β p.1 p.2)⁻¹ * τ q * pairSign C ζ col β q.1 q.2 *
        ζ ^ C.scaledWeightForm (col q.1) (col q.2) : Kˣ) : K) * (T * c) p q := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hT', twistBraiding, Matrix.of_apply]
    by_cases h : c r q = 0
    · rw [h, mul_zero, mul_zero, mul_zero, mul_zero]
    · rw [hτ r q h, mul_mul_mul_comm, ← Units.val_mul]
      congr 2
      rw [mul_assoc _⁻¹ (_ ^ _), ← mul_assoc _ _ (_ ^ _ * _), mul_inv_cancel_right]
      ac_rfl
  rw [h1, h2, hcT]

/-- In a basis of weight vectors `K_i` acts on the tensor square by a diagonal matrix. -/
theorem tensorK_single_eq {s : Kˣ}
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K} {wt : ι → I → ℤ}
    (hK : IsWeightBasis C s ρ wt) (γ : I →₀ ℤ) :
    tensorK C s ρ γ = Matrix.diagonal fun p =>
      (((s ^ C.index) ^ (∑ i, γ i * (C.d i * (wt p.1 i + wt p.2 i))) : Kˣ) : K) := by
  rw [tensorK, hK.map_K, Matrix.diagonal_kronecker_diagonal]
  refine congrArg _ (funext fun p => ?_)
  rw [← Units.val_mul, ← zpow_add, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

section Twist

variable {s : Kˣ} {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq K ((ζ * s) ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  (h : IsSignTwist ρ col β ζ ρ') (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1)
  (hρ : ∀ u a b, col a ≠ col b → ρ u a b = 0)
  (hK : IsWeightBasis C s ρ fun a => col a - C.toWeight (β a))

include h hC hq hζ hρ hK

/-- The action of `E_i` on the tensor square of the module at `v'`. -/
theorem IsSignTwist.tensorE_apply (i : I) (p q : ι × ι) :
    tensorE C (ζ * s) ρ' i p q = (((pairSign C ζ col β p.1 p.2)⁻¹ *
      (ζ ^ C.index) ^ C.halfForm (Pi.single i 1) (β q.1 + β q.2) * pairSign C ζ col β q.1 q.2 :
        Kˣ) : K) * tensorE C s ρ i p q := by
  rw [tensorE, tensorE, Matrix.add_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, mul_add,
    h.map_E, Matrix.mul_diagonal, Matrix.mul_diagonal, h.isWeightBasis i, hK i, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  congr 1
  · by_cases h0 : ρ (Uq.E K _ _ i) p.1 q.1 = 0
    · rw [h0]; ring
    · by_cases h1 : p.2 = q.2
      · obtain ⟨h2, h3⟩ := eq_of_E_ne_zero hC hq hρ hK h0
        rw [if_pos h1, mul_one, mul_one, mul_comm]
        congr 2
        rw [raiseSign, pairSign, pairSign, ← zpow_neg, ← zpow_add, ← zpow_add, h1, h2, h3]
        refine zpow_eq_zpow_of_even hζ (Int.even_iff.2 ?_)
        simp only [C.halfForm_add_left, C.halfForm_add_right]
        omega
      · rw [if_neg h1, mul_zero, mul_zero, mul_zero]
  · by_cases h0 : ρ (Uq.E K _ _ i) p.2 q.2 = 0
    · rw [h0]; ring
    · by_cases h1 : p.1 = q.1
      · obtain ⟨h2, h3⟩ := eq_of_E_ne_zero hC hq hρ hK h0
        have key : (pairSign C ζ col β p.1 p.2)⁻¹ *
            (ζ ^ C.index) ^ C.halfForm (Pi.single i 1) (β q.1 + β q.2) *
              pairSign C ζ col β q.1 q.2 =
            (ζ ^ C.index) ^ ((C.d i : ℤ) * (col p.1 - C.toWeight (β p.1)) i) *
              raiseSign C ζ β i q.2 := by
          have h4 := C.halfForm_add_swap (Pi.single i 1) (β q.1)
          rw [C.form_single_left] at h4
          rw [raiseSign, pairSign, pairSign, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add, h1, h3]
          refine zpow_eq_zpow_of_even hζ (Int.even_iff.2 ?_)
          simp only [C.halfForm_add_right, C.form_add_left, C.form_single_left, Pi.sub_apply,
            mul_sub]
          omega
        rw [if_pos h1, if_pos h1, key, mul_zpow, mul_zpow, Units.val_mul, Units.val_mul]
        ring
      · rw [if_neg h1, if_neg h1, zero_mul, zero_mul, mul_zero]

/-- The action of `F_i` on the tensor square of the module at `v'`. -/
theorem IsSignTwist.tensorF_apply (i : I) (p q : ι × ι) :
    tensorF C (ζ * s) ρ' i p q = (((pairSign C ζ col β p.1 p.2)⁻¹ *
      (ζ ^ C.index) ^ (C.halfForm (β q.1 + β q.2) (Pi.single i 1) +
        C.form (Pi.single i 1) (col q.1 + col q.2)) * pairSign C ζ col β q.1 q.2 : Kˣ) : K) *
          tensorF C s ρ i p q := by
  have hneg : ∀ f : I → ℤ, ∑ j, (-Finsupp.single i (1 : ℤ)) j * f j = -f i := fun f => by
    simp [Finsupp.single_apply]
  rw [tensorF, tensorF, Matrix.add_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, mul_add,
    h.map_F, Matrix.mul_diagonal, Matrix.mul_diagonal, h.isWeightBasis.map_K, hK.map_K,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, hneg]
  congr 1
  · by_cases h0 : ρ (Uq.F K _ _ i) p.1 q.1 = 0
    · rw [h0]; ring
    · by_cases h1 : p.2 = q.2
      · obtain ⟨h2, h3⟩ := eq_of_F_ne_zero hC hq hρ hK h0
        have key : (pairSign C ζ col β p.1 p.2)⁻¹ *
            (ζ ^ C.index) ^ (C.halfForm (β q.1 + β q.2) (Pi.single i 1) +
              C.form (Pi.single i 1) (col q.1 + col q.2)) * pairSign C ζ col β q.1 q.2 =
            (ζ ^ C.index) ^ (-((C.d i : ℤ) * (col p.2 - C.toWeight (β p.2)) i)) *
              lowerSign C ζ col β i q.1 := by
          have h4 := C.halfForm_add_swap (Pi.single i 1) (β q.2)
          rw [C.form_single_left] at h4
          rw [lowerSign, pairSign, pairSign, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add, h1, h2,
            h3]
          refine zpow_eq_zpow_of_even hζ (Int.even_iff.2 ?_)
          simp only [C.halfForm_add_left, C.form_add_right, C.form_single_left, Pi.sub_apply,
            mul_sub]
          omega
        rw [if_pos h1, if_pos h1, key, mul_zpow, mul_zpow, Units.val_mul, Units.val_mul]
        ring
      · rw [if_neg h1, if_neg h1, mul_zero, mul_zero, mul_zero]
  · by_cases h0 : ρ (Uq.F K _ _ i) p.2 q.2 = 0
    · rw [h0]; ring
    · by_cases h1 : p.1 = q.1
      · obtain ⟨h2, h3⟩ := eq_of_F_ne_zero hC hq hρ hK h0
        rw [if_pos h1, one_mul, one_mul, mul_comm]
        congr 2
        rw [lowerSign, pairSign, pairSign, ← zpow_neg, ← zpow_add, ← zpow_add, h1, h3]
        refine zpow_eq_zpow_of_even hζ (Int.even_iff.2 ?_)
        simp only [C.halfForm_add_left, C.halfForm_add_right, C.form_add_left, C.form_add_right,
          C.form_single_left]
        omega
      · rw [if_neg h1, zero_mul, zero_mul, mul_zero]

omit h hζ hρ in
/-- A matrix that commutes with the torus and exchanges the colours, such as the braiding, preserves
the sum of the elements of the root lattice of a pair of basis vectors. -/
theorem add_eq_of_ne_zero {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ γ, c * tensorK C s ρ γ = tensorK C s ρ γ * c)
    (hexch : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) {p q : ι × ι}
    (hpq : c p q ≠ 0) : β p.1 + β p.2 = β q.1 + β q.2 := by
  refine hC.toWeight_injective ?_
  have hw : (fun i => (col p.1 - C.toWeight (β p.1)) i + (col p.2 - C.toWeight (β p.2)) i) =
      fun i => (col q.1 - C.toWeight (β q.1)) i + (col q.2 - C.toWeight (β q.2)) i := by
    funext i
    have h1 := congrFun (congrFun (hc (Finsupp.single i 1)) p) q
    rw [tensorK_single_eq hK, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h1
    have h2 := zpow_injective_of_not_root hq (Units.ext (mul_right_cancel₀ hpq h1))
    have h3 : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
    simp only [Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h2
    exact (mul_left_cancel₀ h3 h2).symm
  funext i
  have h1 := congrFun hw i
  have h2 := congrFun (hexch p q hpq).1 i
  have h3 := congrFun (hexch p q hpq).2 i
  simp only [Pi.sub_apply] at h1
  rw [C.toWeight_add, C.toWeight_add, Pi.add_apply, Pi.add_apply]
  omega

omit hζ in
/-- A vector of one weight that is singular for the module at `v'` is singular for the one at
`v`. -/
theorem IsSignTwist.isSingular {ν : I → ℤ} {y : ι → K}
    (hy : ∀ a, y a ≠ 0 → col a - C.toWeight (β a) = ν) (hys : IsSingular C (ζ * s) ρ' y) :
    IsSingular C s ρ y := by
  intro i
  funext a
  by_contra hne
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hcol : ∀ b, ρ (Uq.E K _ _ i) a b * y b ≠ 0 → β b = β b₀ := fun b hb => by
    refine hC.toWeight_injective ?_
    have h1 := hy b (right_ne_zero_of_mul hb)
    have h2 := hy b₀ (right_ne_zero_of_mul hb₀)
    rw [← (eq_of_E_ne_zero hC hq hρ hK (left_ne_zero_of_mul hb)).1] at h1
    rw [← (eq_of_E_ne_zero hC hq hρ hK (left_ne_zero_of_mul hb₀)).1] at h2
    exact sub_right_inj.1 (h1.trans h2.symm)
  have h1 : (ρ' (Uq.E K _ _ i)).mulVec y a =
      (raiseSign C ζ β i b₀ : K) * (ρ (Uq.E K _ _ i)).mulVec y a := by
    rw [h.map_E, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_diagonal]
    by_cases hb : ρ (Uq.E K _ _ i) a b * y b = 0
    · rw [hb, mul_right_comm, hb, zero_mul, mul_zero]
    · rw [raiseSign, raiseSign, hcol b hb]
      ring
  rw [hys i, Pi.zero_apply] at h1
  exact (mul_ne_zero (Units.ne_zero _) hne) h1.symm

/-- **The braiding at `v'`**: the matrix with the signs and the powers of `ζ` has the two properties
of the braiding of the module at `v'`. -/
theorem IsSignTwist.isBraiding {c : Matrix (ι × ι) (ι × ι) K} (hc : IsBraiding C s ρ c)
    (hexch : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) :
    IsBraiding C (ζ * s) ρ' (twistBraiding C ζ col β c) := by
  have hβ := fun p q => add_eq_of_ne_zero (p := p) (q := q) hC hq hK hc.2.2.1 hexch
  have hblock : ∀ {T : Matrix (ι × ι) (ι × ι) K},
      T ∈ blockSubring (fun p : ι × ι => (col p.1, col p.2)) → ∀ p q, T p q ≠ 0 →
        col p.1 = col q.1 ∧ col p.2 = col q.2 := fun hT p q hpq => by
    have h1 := not_imp_comm.1 (hT p q) hpq
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  refine ⟨fun i => ?_, fun i => ?_, fun γ => ?_, fun κ ν z y hz hy hys => ?_⟩
  · refine twistBraiding_mul_comm (hc.1 i) (fun p q hpq => ?_)
      (hblock (tensorE_mem_blockSubring C s ρ hρ i)) (h.tensorE_apply hC hq hζ hρ hK i)
    rw [hβ p q hpq]
  · refine twistBraiding_mul_comm (hc.2.1 i) (fun p q hpq => ?_)
      (hblock (tensorF_mem_blockSubring C s ρ hρ i)) (h.tensorF_apply hC hq hζ hρ hK i)
    rw [hβ p q hpq, (hexch p q hpq).1, (hexch p q hpq).2, add_comm (col q.2)]
  · rw [tensorK_single_eq h.isWeightBasis]
    ext p q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, twistBraiding, Matrix.of_apply]
    by_cases hpq : c p q = 0
    · rw [hpq, mul_zero, zero_mul, mul_zero]
    · have hsum : ∑ i, γ i * (C.d i * ((col q.1 - C.toWeight (β q.1)) i +
          (col q.2 - C.toWeight (β q.2)) i)) =
          ∑ i, γ i * (C.d i * ((col p.1 - C.toWeight (β p.1)) i +
            (col p.2 - C.toWeight (β p.2)) i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 := congrFun (congrArg C.toWeight (hβ p q hpq)) i
        have h2 := congrFun (hexch p q hpq).1 i
        have h3 := congrFun (hexch p q hpq).2 i
        simp only [C.toWeight_add, Pi.add_apply, Pi.sub_apply] at h1 ⊢
        congr 2
        omega
      rw [hsum, mul_comm]
  · have hz' := (h.isWeightBasis.isWeightVector_iff (twist_pow_ne_one hq hζ)).1 hz
    have hy' := (h.isWeightBasis.isWeightVector_iff (twist_pow_ne_one hq hζ)).1 hy
    have hval := hc.2.2.2 κ ν z y ((hK.isWeightVector_iff hq).2 hz')
      ((hK.isWeightVector_iff hq).2 hy') (h.isSingular hC hq hρ hK hy' hys)
    funext p
    have hp := congrFun hval p
    rw [Pi.smul_apply, smul_eq_mul] at hp ⊢
    by_cases hne : ∃ q, c p q * (z q.1 * y q.2) ≠ 0
    · obtain ⟨q₀, hq₀⟩ := hne
      have hconst : ∀ q, c p q * (z q.1 * y q.2) ≠ 0 → col q.1 = col p.2 ∧ col q.2 = col p.1 ∧
          C.toWeight (β q.1) = col p.2 - κ ∧ C.toWeight (β q.2) = col p.1 - ν := fun q hq => by
        obtain ⟨h1, h2⟩ := hexch p q (left_ne_zero_of_mul hq)
        have h3 := hz' q.1 (left_ne_zero_of_mul (right_ne_zero_of_mul hq))
        have h4 := hy' q.2 (right_ne_zero_of_mul (right_ne_zero_of_mul hq))
        exact ⟨h2.symm, h1.symm, by rw [← h3, h2, sub_sub_cancel], by rw [← h4, h1, sub_sub_cancel]⟩
      have hsum : (twistBraiding C ζ col β c).mulVec (fun q => z q.1 * y q.2) p =
          (((pairSign C ζ col β p.1 p.2)⁻¹ * ζ ^ C.scaledWeightForm (col q₀.1) (col q₀.2) *
            pairSign C ζ col β q₀.1 q₀.2 : Kˣ) : K) * c.mulVec (fun q => z q.1 * y q.2) p := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [twistBraiding, Matrix.of_apply, mul_assoc]
        by_cases hq : c p q * (z q.1 * y q.2) = 0
        · rw [hq, mul_zero, mul_zero]
        · obtain ⟨h1, h2, h3, h4⟩ := hconst q hq
          obtain ⟨h5, h6, h7, h8⟩ := hconst q₀ hq₀
          rw [pairSign, pairSign, pairSign, h1, h2, h5, h6,
            hC.toWeight_injective (h3.trans h7.symm), hC.toWeight_injective (h4.trans h8.symm)]
      rw [hsum, hp, ← mul_assoc]
      by_cases hyz : y p.1 * z p.2 = 0
      · rw [hyz, mul_zero, mul_zero]
      · congr 1
        rw [← Units.val_mul]
        congr 1
        obtain ⟨h1, h2, h3, h4⟩ := hconst q₀ hq₀
        have h5 : β p.1 = β q₀.2 := hC.toWeight_injective (by
          rw [h4, ← hy' p.1 (left_ne_zero_of_mul hyz), sub_sub_cancel])
        have h6 : β p.2 = β q₀.1 := hC.toWeight_injective (by
          rw [h3, ← hz' p.2 (right_ne_zero_of_mul hyz), sub_sub_cancel])
        have h7 : col p.2 = κ + C.toWeight (β q₀.1) := by rw [h3, add_sub_cancel]
        have h8 : col p.1 = ν + C.toWeight (β q₀.2) := by rw [h4, add_sub_cancel]
        have h9 : ζ ^ C.scaledWeightForm (col q₀.1) (col q₀.2) = ζ ^ C.scaledWeightForm κ ν *
            (ζ ^ C.index) ^ (C.form (β q₀.1) ν + C.form (β q₀.2) κ +
              C.form (β q₀.1) (C.toWeight (β q₀.2))) := by
          rw [h1, h2, h7, h8, C.scaledWeightForm_add_left, C.scaledWeightForm_add_right,
            C.scaledWeightForm_add_right, C.scaledWeightForm_toWeight_left,
            C.scaledWeightForm_toWeight_left, C.scaledWeightForm_comm κ (C.toWeight _),
            C.scaledWeightForm_toWeight_left, ← zpow_mul, ← zpow_add]
          congr 1
          ring
        have h10 : (pairSign C ζ col β p.1 p.2)⁻¹ * (ζ ^ C.index) ^ (C.form (β q₀.1) ν +
            C.form (β q₀.2) κ + C.form (β q₀.1) (C.toWeight (β q₀.2))) *
              pairSign C ζ col β q₀.1 q₀.2 = 1 := by
          have h11 := C.halfForm_add_swap (β q₀.1) (β q₀.2)
          have h12 := C.form_toWeight_comm (β q₀.1) (β q₀.2)
          rw [pairSign, pairSign, h5, h6, h1, h7, h8, ← zpow_neg, ← zpow_add, ← zpow_add,
            C.form_add_right, C.form_add_right, ← zpow_zero (ζ ^ C.index)]
          exact zpow_eq_zpow_of_even hζ (Int.even_iff.2 (by omega))
        rw [h9, mul_zpow ζ s]
        refine Eq.trans ?_ (one_mul _)
        rw [← h10]
        ac_rfl
    · push Not at hne
      have h1 : ∀ M : Matrix (ι × ι) (ι × ι) K, (∀ q, c p q = 0 → M p q = 0) →
          M.mulVec (fun q => z q.1 * y q.2) p = 0 := fun M hM => by
        refine Finset.sum_eq_zero fun q _ => ?_
        rcases mul_eq_zero.1 (hne q) with h | h
        · exact mul_eq_zero_of_left (hM q h) _
        · exact mul_eq_zero_of_right _ h
      rw [h1 c fun q hq => hq] at hp
      rw [h1 _ fun q hq => by rw [twistBraiding, Matrix.of_apply, hq, mul_zero],
        (mul_eq_zero.1 hp.symm).resolve_left (Units.ne_zero _), mul_zero]

end Twist

/-- **The braiding of the module at `v'`**, along a reduced word of the longest element of the Weyl
group. -/
theorem IsSignTwist.braiding_eq {s : Kˣ}
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
    {ρ' : Uq K ((ζ * s) ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
    (h : IsSignTwist ρ col β ζ ρ') (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1) (hρ : IsHighestWeightSum C s ρ col)
    (hK : IsWeightBasis C s ρ fun a => col a - C.toWeight (β a)) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) :
    braiding C (ζ * s) ρ' ρ' w₀ = twistBraiding C ζ col β (braiding C s ρ ρ w₀) := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hρ' := h.isHighestWeightSum hC hq hζ hρ hK
  exact IsBraiding.unique C _ ρ' (twist_pow_ne_one hq hζ) col hρ'
    (isBraiding_braiding C _ (twist_pow_ne_one hq hζ) ρ' col hρ' w₀ hw₀)
    (h.isBraiding hC hq hζ hρ.1 hK (isBraiding_braiding C s hq ρ col hρ w₀ hw₀)
      (braiding_exchange_and_isUnit C s ρ hq hρ w₀ hw₀).1)

end SignTwist

end QuantumInvariant
