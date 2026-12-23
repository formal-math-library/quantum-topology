/-
The braiding of the module of dimension two of quantum `sl₂`, and state sums on two strands.
-/
import Canon.QuantumInvariant.RMatrixBraiding
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumInvariant.WeightProj
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The braiding of the standard module of quantum `sl₂`

The braiding `QuantumGroup.braiding` of a module is defined through the product formula for the
universal R-matrix, with weight projections and divided powers.  Here it is computed for the
module of dimension `2` of quantum `sl₂` (the Cartan datum `A₁`, `v = s ^ 2` not a root of
unity): it is the matrix of the source,
`e_0 ⊗ e_0 ↦ s e_0 ⊗ e_0`, `e_1 ⊗ e_1 ↦ s e_1 ⊗ e_1`, `e_1 ⊗ e_0 ↦ s⁻¹ e_0 ⊗ e_1`,
`e_0 ⊗ e_1 ↦ s⁻¹ e_1 ⊗ e_0 + (s - s⁻³) e_0 ⊗ e_1`.

* `QuantumGroup.weightProj_eq_diagonal`: in a module with a basis of weight vectors the weight
  projections are diagonal matrices.
* `QuantumGroup.rMatrix_one_letter`: the R-matrix along a word of one letter.
* `QuantumGroup.braiding_typeA_one_singleton` and `braiding_typeA_one_singleton_inv`: the
  braiding of the module of dimension `2` of quantum `sl₂` and its inverse.
* `QuantumInvariant.braidValue_two_strands_of_mk_eq`: the state sum of a word on two strands
  whose closure is a knot.
* `QuantumInvariant.braidValue_typeA_one_neg_cube` and its companions: the state sums of the
  words `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹`, `σ₀` and `σ₀⁻¹` for this module.
-/

open scoped Kronecker TensorProduct

namespace QuantumGroup

section Diagonal

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
variable {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- A module in which every basis vector is a weight vector is the sum of its weight spaces. -/
theorem iSup_weightVectors_eq_top_of_isWeightVector_single {wt : ι → I → ℤ}
    (hwt : ∀ a, IsWeightVector C s ρ (wt a) (Pi.single a 1)) :
    ⨆ μ, weightVectors C s ρ μ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ a, x a • (Pi.single a 1 : ι → K) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (wt a) (hwt a))

/-- In a module in which the basis vector `e_a` is a weight vector of weight `wt a`, the
projection onto the weight space of `μ` is the diagonal matrix with the entry `1` at the basis
vectors of weight `μ` and `0` at the others.  Here `v` is not a root of unity. -/
theorem weightProj_eq_diagonal (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {wt : ι → I → ℤ}
    (hwt : ∀ a, IsWeightVector C s ρ (wt a) (Pi.single a 1)) (μ : I → ℤ) :
    weightProj C s ρ μ = Matrix.diagonal fun a => if wt a = μ then 1 else 0 := by
  have hW := iSup_weightVectors_eq_top_of_isWeightVector_single hwt
  ext a b
  have h1 : (weightProj C s ρ μ).mulVec (Pi.single b 1) a = weightProj C s ρ μ a b := by simp
  rw [← h1]
  by_cases h : wt b = μ
  · have hb : (Pi.single b 1 : ι → K) ∈ weightVectors C s ρ μ := h ▸ hwt b
    rw [weightProj_mulVec_of_mem hq hW hb, Matrix.diagonal_apply, Pi.single_apply]
    by_cases hab : a = b
    · subst hab
      simp [h]
    · simp [hab]
  · have hb : (Pi.single b 1 : ι → K) ∈ weightVectors C s ρ (wt b) := hwt b
    rw [weightProj_mulVec_of_mem_of_ne hq hW hb h, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp [h]
    · simp [hab]

end Diagonal

section OneLetter

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {I : Type*}

/-- The R-matrix along a word of one letter `i`: the diagonal factor times
`∑_t c_t(v i) • E_i^(t) ⊗ F_i^(t)`, no braid element being involved. -/
theorem rMatrix_one_letter (χ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ) (e f : I → ℕ → A)
    (P : (I → ℤ) → A) (e' f' : I → ℕ → B) (P' : (I → ℤ) → B) (i : I) :
    rMatrixFormula χ v e f P e' f' P' [i] =
      (∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 • (P x.1 ⊗ₜ[k] P' x.2)) *
        ∑ᶠ t : ℕ, (((v i ^ (t * (t + 1) / 2) : kˣ) : k) *
          (1 - ((v i ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial (v i) t) •
            (e i t ⊗ₜ[k] f' i t) := by
  simp [rMatrixFormula, braidConj]

end OneLetter

section Sl2

open CartanDatum QuantumInvariant

variable {K : Type*} [Field K] (s : Kˣ)
  (ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K)

/-- The weights of the basis vectors of the module of dimension `2` of quantum `sl₂`: `e_0` has
the weight `1` and `e_1` the weight `-1`. -/
def sl2BasisWeight (a : Fin 2) : Fin 1 → ℤ := fun _ => if a = 0 then 1 else -1

/-- The basis vectors have different weights. -/
theorem sl2BasisWeight_injective : Function.Injective sl2BasisWeight := by
  intro a b h
  have h0 := congrFun h 0
  fin_cases a <;> fin_cases b <;> simp [sl2BasisWeight] at h0 ⊢

variable {s ρ}

/-- In a module of quantum `sl₂` in which `K_μ` acts by the diagonal matrix with the entries
`v ^ (μ 0)`, `v ^ (-μ 0)`, the basis vector `e_a` has the weight `sl2BasisWeight a`. -/
theorem isWeightVector_single_typeA_one
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (a : Fin 2) : IsWeightVector (typeA 1) s ρ (sl2BasisWeight a) (Pi.single a 1) := by
  intro i
  have hd : (typeA 1).d i = 1 := rfl
  have hi : (Finsupp.single i (1 : ℤ)) 0 = 1 := by
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  rw [hK, index_typeA_one, hd, hi]
  fin_cases a
  · funext b
    fin_cases b
    · simp [sl2BasisWeight, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [sl2BasisWeight, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · funext b
    fin_cases b
    · simp [sl2BasisWeight, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [sl2BasisWeight, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The diagonal factor of the R-matrix of the module of dimension `2` of quantum `sl₂`: the
sum over the pairs of basis vectors `e_a ⊗ e_b` of `s` to the product of their weights times the
projection onto `e_a ⊗ e_b`. -/
theorem finsum_weightProj_tmul_typeA_one
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (∑ᶠ x : (Fin 1 → ℤ) × (Fin 1 → ℤ), ((s ^ (typeA 1).scaledWeightForm x.1 x.2 : Kˣ) : K) •
      (weightProj (typeA 1) s ρ x.1 ⊗ₜ[K] weightProj (typeA 1) s ρ x.2)) =
    ∑ p : Fin 2 × Fin 2, ((s ^ ((sl2BasisWeight p.1 0) * (sl2BasisWeight p.2 0)) : Kˣ) : K) •
      ((Matrix.diagonal fun a => if a = p.1 then (1 : K) else 0) ⊗ₜ[K]
        (Matrix.diagonal fun a => if a = p.2 then (1 : K) else 0)) := by
  classical
  have hP := weightProj_eq_diagonal hq (isWeightVector_single_typeA_one hK)
  have hform : ∀ x y : Fin 1 → ℤ, (typeA 1).scaledWeightForm x y = x 0 * y 0 := by
    intro x y
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    simp [scaledWeightForm, hc, hd, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image
    fun p : Fin 2 × Fin 2 => (sl2BasisWeight p.1, sl2BasisWeight p.2))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hform, hP, hP]
      congr 3
      · funext a
        simp [sl2BasisWeight_injective.eq_iff]
      · funext a
        simp [sl2BasisWeight_injective.eq_iff]
    · intro p _ q _ h
      have h1 := sl2BasisWeight_injective (congrArg Prod.fst h)
      have h2 := sl2BasisWeight_injective (congrArg Prod.snd h)
      exact Prod.ext h1 h2
  · intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    by_contra hmem
    apply hx
    have hzero : ∀ μ : Fin 1 → ℤ, (∀ a, sl2BasisWeight a ≠ μ) →
        weightProj (typeA 1) s ρ μ = 0 := by
      intro μ hμ
      rw [hP]
      ext a b
      simp [Matrix.diagonal_apply, hμ a]
    have : weightProj (typeA 1) s ρ x.1 = 0 ∨ weightProj (typeA 1) s ρ x.2 = 0 := by
      by_contra hne
      rw [not_or] at hne
      apply hmem
      have h1 : ∃ a, sl2BasisWeight a = x.1 := by
        by_contra h
        exact hne.1 (hzero _ fun a ha => h ⟨a, ha⟩)
      have h2 : ∃ a, sl2BasisWeight a = x.2 := by
        by_contra h
        exact hne.2 (hzero _ fun a ha => h ⟨a, ha⟩)
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact ⟨(a, b), Prod.ext ha hb⟩
    rcases this with h | h
    · rw [h, TensorProduct.zero_tmul, smul_zero]
    · rw [h, TensorProduct.tmul_zero, smul_zero]

/-- The second factor of the R-matrix of the module of dimension `2` of quantum `sl₂` along the
word of one letter: `1 + (v - v⁻¹) E ⊗ F`, the divided powers of order at least `2` being
zero. -/
theorem finsum_dividedPower_tmul_typeA_one
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) =
      !![0, 0; 1, 0]) :
    (∑ᶠ t : ℕ, (((((s ^ (typeA 1).index) ^ (typeA 1).d 0) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - ((((s ^ (typeA 1).index) ^ (typeA 1).d 0) ^ (-2 : ℤ) : Kˣ) : K)) ^ t *
            qFactorial ((s ^ (typeA 1).index) ^ (typeA 1).d 0) t) •
        (ρ (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d 0)
            (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t) ⊗ₜ[K]
          ρ (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d 0)
            (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t))) =
      1 + (((s ^ (2 : ℤ) : Kˣ) : K) - ((s ^ (-2 : ℤ) : Kˣ) : K)) •
        ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) ⊗ₜ[K]
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) K)) := by
  have hzero : ∀ (t : ℕ) (v : Kˣ), 2 ≤ t → ρ (dividedPowerB v
      (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t) = 0 := by
    intro t v ht
    unfold dividedPowerB
    rw [map_smul, map_pow, hE]
    have h2 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) ^ 2 = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_eq_zero_of_le ht h2, smul_zero]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hv : (s ^ (typeA 1).index) ^ (typeA 1).d 0 = s ^ 2 := typeA_one_param s
    rw [hv]
    simp only [dividedPower_zero, dividedPower_one, map_one, hE, hF]
    have h0 : (0 * (0 + 1) / 2 : ℕ) = 0 := by norm_num
    have h1 : (1 * (1 + 1) / 2 : ℕ) = 1 := by norm_num
    have hf1 : qFactorial (s ^ 2 : Kˣ) 1 = (1 : K) := by simp [qFactorial, qInt_one]
    rw [h0, h1, qFactorial_zero, hf1, pow_zero, pow_zero, pow_one, pow_one, mul_one, mul_one,
      mul_one, Units.val_one, one_smul, Algebra.TensorProduct.one_def]
    congr 2
    have hs0 : (s : K) ≠ 0 := s.ne_zero
    have e1 : (((s ^ 2) ^ (-2 : ℤ) : Kˣ) : K) = ((s : K) ^ 4)⁻¹ := by
      rw [← zpow_natCast s 2, ← zpow_mul]
      norm_num [zpow_neg]
    have e2 : ((s ^ (-2 : ℤ) : Kˣ) : K) = ((s : K) ^ 2)⁻¹ := by
      norm_num [zpow_neg]
    have e3 : ((s ^ (2 : ℤ) : Kˣ) : K) = (s : K) ^ 2 := by norm_num
    rw [e1, e2, e3]
    push_cast
    field_simp
  · intro t ht
    rw [Function.mem_support] at ht
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply ht
    rw [hzero t _ (by omega), TensorProduct.zero_tmul, smul_zero]

/-- **The braiding of the module of dimension `2` of quantum `sl₂`**, along the longest word
`[0]`, in the basis `e_a ⊗ e_b` of the tensor square (`e_0` the highest weight vector), when
`v = s ^ 2` is not a root of unity: `e_0 ⊗ e_0 ↦ s e_0 ⊗ e_0`, `e_1 ⊗ e_1 ↦ s e_1 ⊗ e_1`,
`e_1 ⊗ e_0 ↦ s⁻¹ e_0 ⊗ e_1` and `e_0 ⊗ e_1 ↦ s⁻¹ e_1 ⊗ e_0 + (s - s⁻³) e_0 ⊗ e_1`.  The entry
at `p`, `q` is the coefficient of `e_p` in the image of `e_q`.  The module is given by the
matrices of its generators: `E e_1 = e_0`, `F e_0 = e_1`, `K_μ e_0 = v ^ (μ 0) e_0`,
`K_μ e_1 = v ^ (-μ 0) e_1`. -/
theorem braiding_typeA_one_singleton
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s ρ ρ [0] = Matrix.of fun p q : Fin 2 × Fin 2 =>
      if p = q then
        if p.1 = p.2 then (s : K)
        else if p.1 = 0 then (s : K) * (1 - ((s ^ (-4 : ℤ) : Kˣ) : K)) else 0
      else if p.1 = q.2 ∧ p.2 = q.1 then ((s ^ (-1 : ℤ) : Kˣ) : K) else 0 := by
  rw [braiding_of_isLongestWord isLongestWord_typeA_one, rMatrix_one_letter,
    finsum_weightProj_tmul_typeA_one hK hq,
    finsum_dividedPower_tmul_typeA_one hE hF]
  rw [map_mul, map_sum, map_add, map_one, map_smul]
  simp only [map_smul, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, sl2BasisWeight,
      Matrix.diagonal_apply, Matrix.one_apply, zpow_neg]
  field_simp

/-- The inverse of the braiding of the module of dimension `2` of quantum `sl₂`:
`e_0 ⊗ e_0 ↦ s⁻¹ e_0 ⊗ e_0`, `e_1 ⊗ e_1 ↦ s⁻¹ e_1 ⊗ e_1`, `e_0 ⊗ e_1 ↦ s e_1 ⊗ e_0` and
`e_1 ⊗ e_0 ↦ s e_0 ⊗ e_1 + (s⁻¹ - s³) e_1 ⊗ e_0`. -/
theorem braiding_typeA_one_singleton_inv
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (braiding (typeA 1) s ρ ρ [0])⁻¹ = Matrix.of fun p q : Fin 2 × Fin 2 =>
      if p = q then
        if p.1 = p.2 then ((s ^ (-1 : ℤ) : Kˣ) : K)
        else if p.1 = 1 then ((s ^ (-1 : ℤ) : Kˣ) : K) * (1 - ((s ^ (4 : ℤ) : Kˣ) : K)) else 0
      else if p.1 = q.2 ∧ p.2 = q.1 then (s : K) else 0 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braiding_typeA_one_singleton hE hF hK hq]
  refine Matrix.inv_eq_right_inv ?_
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  field_simp
  ring

end Sl2

end QuantumGroup

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

section TwoStrands

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- The endomorphism of the tensor square given by a braid word on two strands: the product of
the matrices of its letters, `c` for the letter and `c⁻¹` for its inverse, the first letter of
the word acting first. -/
noncomputable def twoStrandOp (c : Matrix (ι × ι) (ι × ι) K) :
    List (Fin (2 - 1) × Bool) → Matrix (ι × ι) (ι × ι) K
  | [] => 1
  | l :: w => twoStrandOp c w * (if l.2 then c else c⁻¹)

/-- On two strands the endomorphism `wordOp` of a braid word is the product of the matrices of
its letters, when the states `Fin 2 → ι` are read as pairs. -/
theorem wordOp_two_strands (c : Matrix (ι × ι) (ι × ι) K) (w : List (Fin (2 - 1) × Bool))
    (p q : ι × ι) :
    wordOp c w ((finTwoArrowEquiv ι).symm p) ((finTwoArrowEquiv ι).symm q) =
      twoStrandOp c w p q := by
  induction w generalizing p q with
  | nil =>
    simp only [wordOp, twoStrandOp, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  | cons l w ih =>
    simp only [wordOp, twoStrandOp, Matrix.mul_apply]
    rw [← (finTwoArrowEquiv ι).symm.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ih]
    congr 1
    have hl : l.1 = 0 := Fin.ext (by have := l.1.isLt; omega)
    rw [hl]
    simp [siteOp]

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : Kˣ)
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)

/-- The state sum of a word on two strands whose two slots lie on one component of the closure,
so that the closure is a knot: the trace of `(K_{-2ρ} ⊗ K_{-2ρ})` times the product of the
matrices of the letters over the tensor square, each basis vector `a ⊗ b` being weighted once,
by the coefficient of the colour of `a`. -/
theorem braidValue_two_strands_of_mk_eq (c : Matrix (ι × ι) (ι × ι) K)
    (w : List (Fin (2 - 1) × Bool))
    (hw : ReshetikhinTuraev.Component.mk w 1 = ReshetikhinTuraev.Component.mk w 0)
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) :
    braidValue C s ρ col c w ω =
      ∑ a, ∑ b, ω (ReshetikhinTuraev.Component.mk w 0) (col a) *
        ∑ a', ∑ b', ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) b b' *
            twoStrandOp c w (a', b') (a, b) := by
  rw [braidValue, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_two, Matrix.mul_apply, ← (finTwoArrowEquiv ι).symm.sum_comp,
    Fintype.sum_prod_type]
  rw [if_pos fun i => i.elim0, if_neg fun h => h ⟨0, Nat.one_pos⟩ hw.symm, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [wordOp_two_strands]
  simp [powOp, Fin.prod_univ_two]

end TwoStrands

section Sl2Values

variable {K : Type*} [Field K] {s : Kˣ}
  {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K}

/-- The state sum of the word `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` on two strands, whose closure is the left
trefoil with the framing `-3`, for the module of dimension `2` of quantum `sl₂` and its
braiding: `s⁻⁷ + s⁻³ + s - s⁹`.  With `s = q ^ (1 / 4)` this is the value
`q ^ (-7 / 4) + q ^ (-3 / 4) + q ^ (1 / 4) - q ^ (9 / 4)` of the framed quantum invariant of
the left trefoil. -/
theorem braidValue_typeA_one_neg_cube
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
    (ω : ReshetikhinTuraev.Component
      ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) → (Fin 1 → ℤ) → K)
    (hω : ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 1) = 1) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (braiding (typeA 1) s ρ ρ [0])
        ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) ω =
      ((s ^ (-7 : ℤ) : Kˣ) : K) + ((s ^ (-3 : ℤ) : Kˣ) : K) + (s : K) -
        ((s ^ (9 : ℤ) : Kˣ) : K) := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braidValue_two_strands_of_mk_eq _ _ _ _ _ _ (by decide), hω]
  simp only [twoStrandOp, Bool.false_eq_true, if_false, Matrix.one_mul]
  rw [braiding_typeA_one_singleton_inv hE hF hK hq, hK]
  simp [Fin.sum_univ_two, twoRho_typeA_one, Matrix.mul_apply, Fintype.sum_prod_type, zpow_neg]
  field_simp
  ring

/-- The state sum of the word `σ₀` on two strands, whose closure is the unknot with the framing
`1`, for the module of dimension `2` of quantum `sl₂` and its braiding: `s³ (v + v⁻¹)` with
`v = s ^ 2`, the value of the unknot times the kink factor `s³ = q ^ (3 / 4)`. -/
theorem braidValue_typeA_one_pos_kink
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
    (ω : ReshetikhinTuraev.Component ([(0, true)] : List (Fin (2 - 1) × Bool)) →
      (Fin 1 → ℤ) → K)
    (hω : ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 1) = 1) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (braiding (typeA 1) s ρ ρ [0])
        ([(0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ((s ^ (3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braidValue_two_strands_of_mk_eq _ _ _ _ _ _ (by decide), hω]
  simp only [twoStrandOp, if_true, Matrix.one_mul]
  rw [braiding_typeA_one_singleton hE hF hK hq, hK]
  simp [Fin.sum_univ_two, twoRho_typeA_one, zpow_neg]
  field_simp
  ring

/-- The state sum of the word `σ₀⁻¹` on two strands, whose closure is the unknot with the
framing `-1`, for the module of dimension `2` of quantum `sl₂` and its braiding:
`s⁻³ (v + v⁻¹)` with `v = s ^ 2`. -/
theorem braidValue_typeA_one_neg_kink
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
    (ω : ReshetikhinTuraev.Component ([(0, false)] : List (Fin (2 - 1) × Bool)) →
      (Fin 1 → ℤ) → K)
    (hω : ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 1) = 1) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (braiding (typeA 1) s ρ ρ [0])
        ([(0, false)] : List (Fin (2 - 1) × Bool)) ω =
      ((s ^ (-3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braidValue_two_strands_of_mk_eq _ _ _ _ _ _ (by decide), hω]
  simp only [twoStrandOp, Bool.false_eq_true, if_false, Matrix.one_mul]
  rw [braiding_typeA_one_singleton_inv hE hF hK hq, hK]
  simp [Fin.sum_univ_two, twoRho_typeA_one, zpow_neg]
  field_simp
  ring

end Sl2Values

end QuantumInvariant
