/-
The scalar product of Macdonald on Schur functions is generically nondegenerate.
-/
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Canon.Lemmas.Young.Covers
import Canon.SymmetricFunction.Macdonald
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The scalar product of Macdonald

## Main results

* `SymmetricFunction.schurPairing_self`: at `q = t` the Schur functions are orthonormal.
* `SymmetricFunction.existsUnique_isMacdonaldFunction`: for algebraically independent `q`, `t`
  every diagram has exactly one Macdonald function.
* `SymmetricFunction.isMacdonaldFunction_schur_self`: at `q = t` it is the Schur function.
-/

noncomputable section

open Finset MvPolynomial

namespace SymmetricFunction

/-- The Schur functions are orthonormal in the product with `⟨p_α, p_β⟩ = δ_(α,β) z_α`. -/
theorem sum_coeff_mul_coeff_mul_centralizer (A B : YoungDiagram) [Decidable (A = B)] :
    ∑ α ∈ (powerSumExpansion A).support,
        (powerSumExpansion A).coeff α * (powerSumExpansion B).coeff α * cycleTypeCentralizer α =
      if A = B then 1 else 0 := by
  classical
  have h : ∑ α ∈ (powerSumExpansion A).support,
      (powerSumExpansion A).coeff α • α.prod (fun j e => powerSum ℚ (j + 1) ^ e) =
        schur ℚ A := by
    have h1 : aeval (fun m => powerSum ℚ (m + 1)) (powerSumExpansion A) = schur ℚ A :=
      powerSumEquiv.symm_apply_apply (schur ℚ A)
    rw [aeval_def, eval₂_eq] at h1
    refine (Finset.sum_congr rfl fun α _ => ?_).trans h1
    rw [Algebra.smul_def]
    rfl
  have h2 := congrArg (fun P => (schurBasis ℚ).repr P B) h
  rw [← schurBasis_apply ℚ A, Module.Basis.repr_self, Finsupp.single_apply, map_sum,
    Finsupp.finsetSum_apply] at h2
  refine Eq.trans (Finset.sum_congr rfl fun α _ => ?_) (h2.trans (by congr 1))
  rw [map_smul, Finsupp.smul_apply, schurBasis_repr_prod_powerSum, symmetricCharacter,
    smul_eq_mul]
  ring

variable {K : Type*} [Field K] [CharZero K]

/-- At `q = t`, not a root of unity, the Schur functions are orthonormal. -/
theorem schurPairing_self {t : K} (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (A B : YoungDiagram)
    [Decidable (A = B)] : schurPairing t t A B = if A = B then 1 else 0 := by
  have h := congrArg (fun x : ℚ => (x : K)) (sum_coeff_mul_coeff_mul_centralizer A B)
  simp only [Rat.cast_sum] at h
  rw [schurPairing]
  refine Eq.trans (Finset.sum_congr rfl fun α _ => ?_) (h.trans (by split_ifs <;> simp))
  rw [show (α.prod fun m e => ((1 - t ^ (m + 1)) / (1 - t ^ (m + 1))) ^ e) = (1 : K) from
    Finset.prod_eq_one fun m _ => by
      simp only [div_self (sub_ne_zero.2 (ht m).symm), one_pow], mul_one]

open Classical in
/-- The diagrams strictly below `μ` in the dominance order. -/
def dominatedBy (μ : YoungDiagram) : Finset YoungDiagram :=
  (YoungDiagram.ofCard μ.card).filter fun ν => DominanceLE ν μ ∧ ν ≠ μ

/-- The diagrams strictly below `μ` are those of its finite set. -/
theorem mem_dominatedBy {μ ν : YoungDiagram} :
    ν ∈ dominatedBy μ ↔ DominanceLE ν μ ∧ ν ≠ μ := by
  simp only [dominatedBy, Finset.mem_filter, YoungDiagram.mem_ofCard]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

/-- The matrix of the scalar product below `μ`. -/
def pairingMatrix (q t : K) (μ : YoungDiagram) :
    Matrix (dominatedBy μ) (dominatedBy μ) K :=
  Matrix.of fun A B => schurPairing q t A B

open Classical in
/-- If the matrix below `μ` is regular, the conditions on the coefficients have one solution. -/
theorem existsUnique_isOrthogonalTriangular (q t : K) (μ : YoungDiagram)
    (h : (pairingMatrix q t μ).det ≠ 0) : ∃! c, IsOrthogonalTriangular q t μ c := by
  set G := pairingMatrix q t μ with hG
  set g : dominatedBy μ → K := fun B => schurPairing q t μ B with hg
  have hμ : μ ∉ dominatedBy μ := fun hm => (mem_dominatedBy.1 hm).2 rfl
  have key : ∀ c : YoungDiagram →₀ K, c μ = 1 → (∀ ν ∈ c.support, DominanceLE ν μ) →
      ∀ B : dominatedBy μ, c.sum (fun A a => a * schurPairing q t A B) =
        g B + Matrix.vecMul (fun A : dominatedBy μ => c A) G B := fun c h1 h2 B => by
    rw [Finsupp.sum_of_support_subset c (s := insert μ (dominatedBy μ))
      (fun ν hν => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun hne =>
        mem_dominatedBy.2 ⟨h2 ν hν, hne⟩)) _ (by simp), Finset.sum_insert hμ, h1, one_mul,
      ← Finset.sum_coe_sort]
    rfl
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 h
  set y := Matrix.vecMul (-g) G⁻¹ with hy
  have hyG : Matrix.vecMul y G = -g := by
    rw [hy, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  refine ⟨Finsupp.onFinset (insert μ (dominatedBy μ))
    (fun ν => if ν = μ then 1 else if hν : ν ∈ dominatedBy μ then y ⟨ν, hν⟩ else 0)
    (fun ν hν => ?_), ?_, fun c hc => ?_⟩
  · by_contra hn
    simp only [Finset.mem_insert, not_or] at hn
    simp [hn.1, hn.2] at hν
  · refine ⟨by simp, fun ν hν => ?_, fun ν hν hne => ?_⟩
    · rcases Finset.mem_insert.1 (Finsupp.support_onFinset_subset hν) with rfl | hm
      · exact ⟨rfl, fun _ => le_rfl⟩
      · exact (mem_dominatedBy.1 hm).1
    · rw [key _ (by simp) (fun A hA => ?_) ⟨ν, mem_dominatedBy.2 ⟨hν, hne⟩⟩]
      · have e : (fun A : dominatedBy μ => Finsupp.onFinset (insert μ (dominatedBy μ))
            (fun ν => if ν = μ then 1 else if hν : ν ∈ dominatedBy μ then y ⟨ν, hν⟩ else 0)
            (fun ν hν => by
              by_contra hn
              simp only [Finset.mem_insert, not_or] at hn
              simp [hn.1, hn.2] at hν) A) = y := funext fun A => by
          simp [(mem_dominatedBy.1 A.2).2]
        rw [e, hyG]
        simp
      · rcases Finset.mem_insert.1 (Finsupp.support_onFinset_subset hA) with rfl | hm
        · exact ⟨rfl, fun _ => le_rfl⟩
        · exact (mem_dominatedBy.1 hm).1
  · obtain ⟨h1, h2, h3⟩ := hc
    have hv : Matrix.vecMul (fun A : dominatedBy μ => c A) G = -g := funext fun B => by
      have h4 := key c h1 h2 B
      rw [h3 B (mem_dominatedBy.1 B.2).1 (mem_dominatedBy.1 B.2).2] at h4
      exact eq_neg_of_add_eq_zero_right h4.symm
    have hcy : (fun A : dominatedBy μ => c A) = y := by
      rw [hy, ← hv, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
    refine Finsupp.ext fun ν => ?_
    rw [Finsupp.onFinset_apply]
    split_ifs with h5 h6
    · rw [h5, h1]
    · exact congrFun hcy ⟨ν, h6⟩
    · exact Finsupp.notMem_support_iff.1 fun hm => h6 (mem_dominatedBy.2 ⟨h2 ν hm, h5⟩)

open Classical in
/-- A regular matrix below `μ` gives exactly one Macdonald function. -/
theorem existsUnique_isMacdonaldFunction_of_det_ne_zero (q t : K) (μ : YoungDiagram)
    (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (h : (pairingMatrix q t μ).det ≠ 0) :
    ∃! P, IsMacdonaldFunction q t μ P := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_isOrthogonalTriangular q t μ h
  refine ⟨_, ⟨‹_›, ht, c, hc, rfl, huniq⟩, ?_⟩
  rintro P ⟨_, _, c', hc', rfl, -⟩
  rw [huniq c' hc']

/-- The numerator of the scalar product over the common denominator `∏ (1 - t^(m+1))^n`. -/
def pairingNumerator (n : ℕ) (A B : YoungDiagram) : MvPolynomial (Fin 2) ℚ :=
  ∑ α ∈ (powerSumExpansion A).support,
    C ((powerSumExpansion A).coeff α * (powerSumExpansion B).coeff α * cycleTypeCentralizer α) *
      ∏ m ∈ range n, (1 - X 0 ^ (m + 1)) ^ α m * (1 - X 1 ^ (m + 1)) ^ (n - α m)

/-- The numerator gives the scalar product. -/
theorem aeval_pairingNumerator (q t : K) (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) {n : ℕ}
    {A : YoungDiagram} (hA : A.card = n) (B : YoungDiagram) :
    aeval ![q, t] (pairingNumerator n A B) =
      (∏ m ∈ range n, (1 - t ^ (m + 1)) ^ n) * schurPairing q t A B := by
  rw [pairingNumerator, map_sum, schurPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hw : ∀ m, α m * (m + 1) ≤ n := fun m => by
    have h1 := weight_eq_card_of_coeff_ne_zero (MvPolynomial.mem_support_iff.1 hα)
    rw [hA] at h1
    by_cases hm : α m = 0
    · simp [hm]
    · have := Finsupp.le_weight_of_ne_zero' partWeight hm
      rw [← h1, Finsupp.weight_apply, Finsupp.sum]
      exact Finset.single_le_sum (f := fun i => α i • partWeight i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hm)
  have hs : α.support ⊆ range n := fun m hm => Finset.mem_range.2 (by
    have := hw m
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hm)
    nlinarith)
  have e : ∀ m, (1 - t ^ (m + 1)) ^ n * ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) ^ α m =
      (1 - q ^ (m + 1)) ^ α m * (1 - t ^ (m + 1)) ^ (n - α m) := fun m => by
    have hd : (1 - t ^ (m + 1) : K) ≠ 0 := sub_ne_zero.2 (ht m).symm
    have hle : α m ≤ n := le_trans (Nat.le_mul_of_pos_right _ m.succ_pos) (hw m)
    rw [div_pow, mul_div_left_comm, pow_sub₀ _ hd hle, div_eq_mul_inv]
  rw [map_mul, aeval_C, map_prod, Finsupp.prod_of_support_subset α hs _ (fun _ _ => pow_zero _),
    mul_left_comm, ← Finset.prod_mul_distrib]
  simp [e, eq_ratCast]

open Classical in
/-- For algebraically independent parameters the matrix below a diagram is regular. -/
theorem det_pairingMatrix_ne_zero {q t : K} (hqt : AlgebraicIndependent ℚ ![q, t])
    (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (μ : YoungDiagram) :
    (pairingMatrix q t μ).det ≠ 0 := by
  set N : Matrix (dominatedBy μ) (dominatedBy μ) (MvPolynomial (Fin 2) ℚ) :=
    Matrix.of fun A B => pairingNumerator μ.card A B with hN
  have h0 : (aeval fun _ : Fin 2 => (0 : ℚ)).toRingHom.mapMatrix N = 1 := by
    ext A B
    simp only [hN, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, pairingNumerator,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_prod, map_pow, map_sub,
      map_one, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Matrix.one_apply, ← if_congr Subtype.coe_inj rfl rfl,
      ← sum_coeff_mul_coeff_mul_centralizer (A : YoungDiagram) B]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
  have hdet : N.det ≠ 0 := fun h => by
    have := congrArg Matrix.det h0
    rw [← RingHom.map_det, h, map_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have h1 : (aeval ![q, t]).toRingHom.mapMatrix N =
      (∏ m ∈ range μ.card, (1 - t ^ (m + 1)) ^ μ.card) • pairingMatrix q t μ := by
    ext A B
    simp only [hN, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
      pairingMatrix, smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_pairingNumerator q t ht (mem_dominatedBy.1 A.2).1.1 _
  intro h
  have h2 : aeval ![q, t] N.det = 0 := by
    have := congrArg Matrix.det h1
    rw [← RingHom.map_det, Matrix.det_smul, h, mul_zero] at this
    exact this
  exact hdet (hqt.eq_zero_of_aeval_eq_zero _ h2)

/-- **The Macdonald functions exist and are unique** for algebraically independent `q`, `t`. -/
theorem existsUnique_isMacdonaldFunction {q t : K} (hqt : AlgebraicIndependent ℚ ![q, t])
    (μ : YoungDiagram) : ∃! P, IsMacdonaldFunction q t μ P := by
  have ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1 := fun k h => by
    have h1 : (X 1 ^ (k + 1) - 1 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hqt.eq_zero_of_aeval_eq_zero _ (by simp [h])
    have h2 := congrArg (eval fun _ => (0 : ℚ)) h1
    simp at h2
  exact existsUnique_isMacdonaldFunction_of_det_ne_zero q t μ ht
    (det_pairingMatrix_ne_zero hqt ht μ)

/-- At `q = t` the Macdonald function is the Schur function. -/
theorem isMacdonaldFunction_schur_self {t : K} (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1)
    (μ : YoungDiagram) : IsMacdonaldFunction t t μ (schur K μ) := by
  classical
  have hsingle : IsOrthogonalTriangular t t μ (Finsupp.single μ 1) :=
    ⟨by simp, fun ν hν => by
      obtain rfl : ν = μ := by simpa using Finsupp.support_single_subset hν
      exact ⟨rfl, fun _ => le_rfl⟩,
    fun ν _ hne => by
      rw [Finsupp.sum_single_index (by simp), schurPairing_self ht, if_neg hne.symm, mul_zero]⟩
  have hdet : (pairingMatrix t t μ).det ≠ 0 := by
    rw [show pairingMatrix t t μ = 1 by
      ext A B
      rw [Matrix.one_apply, ← if_congr Subtype.coe_inj rfl rfl, pairingMatrix, Matrix.of_apply,
        schurPairing_self ht], Matrix.det_one]
    exact one_ne_zero
  exact ⟨‹_›, ht, _, hsingle, by simp, fun c hc =>
    (existsUnique_isOrthogonalTriangular t t μ hdet).unique hc hsingle⟩

end SymmetricFunction
