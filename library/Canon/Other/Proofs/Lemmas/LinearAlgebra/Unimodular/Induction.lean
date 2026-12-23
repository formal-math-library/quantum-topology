import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Ring

/-!
# Elementary matrices generate the integral general linear group

Every integer matrix with unit determinant is reached from the identity by left multiplications
with transvections `1 ± E_ij` and with sign changes of one coordinate. So a property of symmetric
integer matrices stable under the congruences by these matrices is stable under every congruence.

The proof is Euclid's algorithm on one column at a time, within the rows not yet finished.

## Main results

* `Canon.unimodular_induction`
* `Canon.congruence_induction`
-/

namespace Canon

open Matrix Finset

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The matrix that changes the sign of the coordinate `i`. -/
def negCoordinate (i : m) : Matrix m m ℤ := diagonal (Function.update 1 i (-1))

lemma negCoordinate_mul_apply (i : m) (M : Matrix m m ℤ) (a b : m) :
    (negCoordinate i * M) a b = if a = i then -M a b else M a b := by
  rw [negCoordinate, diagonal_mul]
  split_ifs with h <;> simp [h]

lemma negCoordinate_mul_self (i : m) : negCoordinate i * negCoordinate i = 1 := by
  rw [negCoordinate, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext a
  by_cases h : a = i <;> simp [h]

lemma det_negCoordinate (i : m) : (negCoordinate i).det = -1 := by
  rw [negCoordinate, det_diagonal, prod_update_of_mem (mem_univ i)]
  simp

variable {motive : Matrix m m ℤ → Prop}

/-- With the transvections `1 ± E_ij` come those by every integer. -/
private lemma motive_transvection_mul
    (transvection : ∀ i j, i ≠ j → ∀ σ : ℤˣ, ∀ M,
      motive M → motive (Matrix.transvection i j (σ : ℤ) * M))
    {i j : m} (h : i ≠ j) (c : ℤ) : ∀ M, motive M → motive (Matrix.transvection i j c * M) := by
  induction c using Int.induction_on with
  | zero => intro M hM; rwa [transvection_zero, one_mul]
  | succ c ih =>
    intro M hM
    rw [← transvection_mul_transvection_same _ _ h, Matrix.mul_assoc]
    exact ih _ (by simpa using transvection i j h 1 M hM)
  | pred c ih =>
    intro M hM
    rw [sub_eq_add_neg, ← transvection_mul_transvection_same _ _ h, Matrix.mul_assoc]
    exact ih _ (by simpa using transvection i j h (-1) M hM)

/-- Induction on the invertible integer matrices. -/
theorem unimodular_induction (one : motive 1)
    (transvection : ∀ i j, i ≠ j → ∀ σ : ℤˣ, ∀ M,
      motive M → motive (Matrix.transvection i j (σ : ℤ) * M))
    (sign : ∀ i M, motive M → motive (negCoordinate i * M))
    (P : Matrix m m ℤ) (hP : IsUnit P.det) : motive P := by
  -- it suffices to reach `1` from `P`
  have back : ∀ {i j : m}, i ≠ j → ∀ (c : ℤ) M,
      motive (Matrix.transvection i j c * M) → motive M := fun {i j} h c M hM => by
    have := motive_transvection_mul transvection h (-c) _ hM
    rwa [← Matrix.mul_assoc, transvection_mul_transvection_same _ _ h, neg_add_cancel,
      transvection_zero, one_mul] at this
  have hdet : ∀ {i j : m}, i ≠ j → ∀ (c : ℤ) M, IsUnit (Matrix.det M) →
      IsUnit (Matrix.det (Matrix.transvection i j c * M)) := fun {i j} h c M hM => by
    rwa [det_mul, det_transvection_of_ne _ _ h, one_mul]
  suffices H : ∀ (U : Finset m) (M : Matrix m m ℤ), IsUnit M.det →
      (∀ k ∉ U, ∀ i, M i k = (1 : Matrix m m ℤ) i k) → motive M from
    H univ P hP fun k hk => absurd (mem_univ k) hk
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro M _ hM
    rwa [show M = 1 from Matrix.ext fun i k => hM k (notMem_empty k) i]
  | insert j U hjU ih =>
    intro M hM hfix
    -- the column `j` is made to be a unit vector, first inside the rows of `insert j U`
    have clear : ∀ (n : ℕ) (M : Matrix m m ℤ), IsUnit M.det →
        (∀ k ∉ insert j U, ∀ i, M i k = (1 : Matrix m m ℤ) i k) →
        (∀ i ∈ U, M i j = 0) → M j j = 1 →
        ((univ.erase j).filter fun k => M k j ≠ 0).card = n → motive M := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro M hM hfix hU hj hn
        by_cases hex : ∃ k, k ≠ j ∧ M k j ≠ 0
        · obtain ⟨k, hkj, hk⟩ := hex
          have hkU : k ∉ insert j U := fun h => hk (hU k ((mem_insert.1 h).resolve_left hkj))
          refine back hkj (-M k j) M (ihn _ ?_ _ (hdet hkj _ M hM) (fun l hl i => ?_)
            (fun i hi => ?_) ?_ rfl)
          · rw [← hn]
            refine card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
            · rw [mem_filter] at hl ⊢
              refine ⟨hl.1, ?_⟩
              rcases eq_or_ne l k with rfl | hlk
              · exact hk
              · simpa [transvection_mul_apply_of_ne _ _ _ _ hlk] using hl.2
            · have := hsub (mem_filter.2 ⟨mem_erase.2 ⟨hkj, mem_univ k⟩, hk⟩)
              simp [hj] at this
          · rcases eq_or_ne i k with rfl | hik
            · rw [transvection_mul_apply_same, hfix l hl j,
                one_apply_ne fun e : j = l => hl (e ▸ mem_insert_self j U),
                  mul_zero, add_zero, hfix l hl]
            · rw [transvection_mul_apply_of_ne _ _ _ _ hik, hfix l hl]
          · rw [transvection_mul_apply_of_ne _ _ _ _ fun e : i = k =>
              hkU (e ▸ mem_insert_of_mem hi), hU i hi]
          · rw [transvection_mul_apply_of_ne _ _ _ _ hkj.symm, hj]
        · push Not at hex
          refine ih M hM fun k hk i => ?_
          rcases eq_or_ne k j with rfl | hkj
          · rcases eq_or_ne i k with rfl | hik
            · rw [hj, one_apply_eq]
            · rw [hex i hik, one_apply_ne hik]
          · exact hfix k (by simp [hkj, hk]) i
    have euclid : ∀ (n : ℕ) (M : Matrix m m ℤ), IsUnit M.det →
        (∀ k ∉ insert j U, ∀ i, M i k = (1 : Matrix m m ℤ) i k) →
        (∑ i ∈ insert j U, (M i j).natAbs) = n → motive M := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro M hM hfix hn
        have hrow : ∀ {a b : m}, a ∈ insert j U → b ∈ insert j U → a ≠ b → ∀ (c : ℤ),
            ∀ k ∉ insert j U, ∀ i,
              (Matrix.transvection a b c * M) i k = (1 : Matrix m m ℤ) i k := by
          intro a b _ hb _ c k hk i
          rcases eq_or_ne i a with rfl | hia
          · rw [transvection_mul_apply_same, hfix k hk b, one_apply_ne fun e : b = k => hk (e ▸ hb),
              mul_zero, add_zero, hfix k hk]
          · rw [transvection_mul_apply_of_ne _ _ _ _ hia, hfix k hk]
        by_cases htwo : ∃ a ∈ insert j U, ∃ b ∈ insert j U, a ≠ b ∧ M b j ≠ 0 ∧
            (M b j).natAbs ≤ (M a j).natAbs
        · obtain ⟨a, ha, b, hb, hab, hb0, hle⟩ := htwo
          obtain ⟨c, hc⟩ : ∃ c : ℤ, (M a j + c * M b j).natAbs < (M a j).natAbs := by
            rcases le_or_gt 0 (M a j * M b j) with h | h
            · refine ⟨-1, ?_⟩
              rcases le_or_gt 0 (M b j) with hb' | hb'
              · have : 0 ≤ M a j := nonneg_of_mul_nonneg_left h (lt_of_le_of_ne hb' hb0.symm)
                omega
              · have : M a j ≤ 0 := nonpos_of_mul_nonneg_left h hb'
                omega
            · refine ⟨1, ?_⟩
              rcases mul_neg_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
          refine back hab c M (ihn _ ?_ _ (hdet hab c M hM) (hrow ha hb hab c) rfl)
          rw [← hn, ← add_sum_erase _ _ ha, ← add_sum_erase _ _ ha, transvection_mul_apply_same,
            sum_congr rfl fun i hi => by
              rw [transvection_mul_apply_of_ne _ _ _ _ (mem_erase.1 hi).1]]
          omega
        · push Not at htwo
          -- at most one entry is nonzero, and it is a unit
          have hunit : ∀ a ∈ insert j U, (∀ i ∈ insert j U, i ≠ a → M i j = 0) →
              IsUnit (M a j) := by
            intro a ha h0
            have hN : M⁻¹ * M = 1 := nonsing_inv_mul M hM
            have hcol : ∀ k ∉ insert j U, M⁻¹ j k = 0 := fun k hk => by
              have h := congrFun (congrFun hN j) k
              rw [Matrix.mul_apply, sum_eq_single k, hfix k hk k, one_apply_eq, mul_one,
                one_apply_ne fun e : j = k => hk (e ▸ mem_insert_self j U)] at h
              · exact h
              · exact fun i _ hi => by rw [hfix k hk i, one_apply_ne hi, mul_zero]
              · simp
            have h := congrFun (congrFun hN j) j
            rw [Matrix.mul_apply, one_apply_eq, sum_eq_single a] at h
            · exact IsUnit.of_mul_eq_one_right _ h
            · intro i _ hi
              by_cases hiU : i ∈ insert j U
              · rw [h0 i hiU hi, mul_zero]
              · rw [hcol i hiU, zero_mul]
            · simp
          by_cases hex : ∃ a ∈ insert j U, a ≠ j ∧ M a j ≠ 0
          · obtain ⟨a, ha, haj, ha0⟩ := hex
            -- a single entry outside the diagonal is moved onto it in two steps
            have h0 : ∀ i ∈ insert j U, i ≠ a → M i j = 0 := by
              intro i hi hia
              by_contra hne
              have h₁ := htwo i hi a ha hia ha0
              have h₂ := htwo a ha i hi hia.symm hne
              omega
            have hu := hunit a ha h0
            have hjj : M j j = 0 := h0 j (mem_insert_self _ _) haj.symm
            let M₁ := Matrix.transvection a j (-1 : ℤ) * (Matrix.transvection j a (1 : ℤ) * M)
            have hM₁ : IsUnit M₁.det := hdet haj _ _ (hdet haj.symm _ _ hM)
            have hfix₁ : ∀ k ∉ insert j U, ∀ i, M₁ i k = (1 : Matrix m m ℤ) i k := by
              intro k hk i
              simp only [M₁]
              have h₁ := hrow (mem_insert_self j U) ha haj.symm 1 k hk
              rcases eq_or_ne i a with rfl | hia
              · rw [transvection_mul_apply_same, h₁, h₁,
                  one_apply_ne fun e : j = k => hk (e ▸ mem_insert_self j U), mul_zero, add_zero]
              · rw [transvection_mul_apply_of_ne _ _ _ _ hia, h₁]
            have hcol₁ : ∀ i ∈ insert j U, M₁ i j = if i = j then M a j else 0 := by
              intro i hi
              simp only [M₁]
              rcases eq_or_ne i a with rfl | hia
              · simp [transvection_mul_apply_of_ne _ _ _ _ haj, hjj, haj]
              · rw [transvection_mul_apply_of_ne _ _ _ _ hia]
                rcases eq_or_ne i j with rfl | hij
                · simp [hjj]
                · rw [transvection_mul_apply_of_ne _ _ _ _ hij, if_neg hij, h0 i hi hia]
            refine back haj.symm 1 M (back haj (-1) _ ?_)
            rcases Int.isUnit_iff.1 hu with h1 | h1
            · exact clear _ M₁ hM₁ hfix₁ (fun i hi => by
                rw [hcol₁ i (mem_insert_of_mem hi), if_neg fun e : i = j => hjU (e ▸ hi)])
                (by rw [hcol₁ j (mem_insert_self _ _), if_pos rfl, h1]) rfl
            · have := sign j (negCoordinate j * M₁) (clear _ _
                (by rw [det_mul, det_negCoordinate]; exact isUnit_one.neg.mul hM₁)
                (fun k hk i => ?_) (fun i hi => ?_) ?_ rfl)
              · rwa [← Matrix.mul_assoc, negCoordinate_mul_self, one_mul] at this
              · rw [negCoordinate_mul_apply]
                split_ifs with h
                · rw [hfix₁ k hk, h, one_apply_ne fun e : j = k => hk (e ▸ mem_insert_self j U),
                    neg_zero]
                · exact hfix₁ k hk i
              · rw [negCoordinate_mul_apply, if_neg fun e : i = j => hjU (e ▸ hi),
                  hcol₁ i (mem_insert_of_mem hi), if_neg fun e : i = j => hjU (e ▸ hi)]
              · rw [negCoordinate_mul_apply, if_pos rfl, hcol₁ j (mem_insert_self _ _), if_pos rfl,
                  h1, neg_neg]
          · push Not at hex
            have hzero : ∀ i ∈ U, M i j = 0 := fun i hi =>
              hex i (mem_insert_of_mem hi) fun e : i = j => hjU (e ▸ hi)
            rcases Int.isUnit_iff.1 (hunit j (mem_insert_self _ _) hex) with h1 | h1
            · exact clear _ M hM hfix hzero h1 rfl
            · have := sign j (negCoordinate j * M) (clear _ _
                (by rw [det_mul, det_negCoordinate]; exact isUnit_one.neg.mul hM)
                (fun k hk i => ?_) (fun i hi => ?_) ?_ rfl)
              · rwa [← Matrix.mul_assoc, negCoordinate_mul_self, one_mul] at this
              · rw [negCoordinate_mul_apply]
                split_ifs with h
                · rw [hfix k hk, h, one_apply_ne fun e : j = k => hk (e ▸ mem_insert_self j U),
                    neg_zero]
                · exact hfix k hk i
              · rw [negCoordinate_mul_apply, if_neg fun e : i = j => hjU (e ▸ hi), hzero i hi]
              · rw [negCoordinate_mul_apply, if_pos rfl, h1, neg_neg]
    exact euclid _ M hM hfix rfl

/-- A property of matrices kept by the congruences by transvections `1 ± E_ij` and by sign changes
is kept by every congruence with an invertible integer matrix. -/
theorem congruence_induction {p : Matrix m m ℤ → Prop}
    (transvection : ∀ i j, i ≠ j → ∀ σ : ℤˣ, ∀ A, p A →
      p ((Matrix.transvection i j (σ : ℤ))ᵀ * A * Matrix.transvection i j (σ : ℤ)))
    (sign : ∀ i A, p A → p ((negCoordinate i)ᵀ * A * negCoordinate i))
    {A : Matrix m m ℤ} (hA : p A) (P : Matrix m m ℤ) (hP : IsUnit P.det) : p (Pᵀ * A * P) := by
  refine unimodular_induction (motive := fun P => ∀ B, p B → p (Pᵀ * B * P))
    (fun B hB => by simpa using hB) (fun i j h σ M hM B hB => ?_) (fun i M hM B hB => ?_)
    P hP A hA
  · simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hM _ (transvection i j h σ B hB)
  · simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hM _ (sign i B hB)

end Canon
