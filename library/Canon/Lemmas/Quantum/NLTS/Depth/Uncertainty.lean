import Canon.Lemmas.Quantum.NLTS.Depth.Variance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# An uncertainty relation between the computational and the Hadamard basis

On `n` chosen qubits of a register, the mass of a set `S` of outcomes in the computational basis
and that of a set `T` in the Hadamard basis add up to at most `1 + √(|S| |T| / 2 ^ n)`.
-/

namespace Quantum.NLTS

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Hadamard matrix. -/
noncomputable def hadamardBit : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ ((Real.sqrt 2)⁻¹ : ℂ) * if a = 1 ∧ b = 1 then -1 else 1

lemma hadamardBit_mem_unitary : hadamardBit ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  have h2 : ((Real.sqrt 2 : ℂ)) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  obtain rfl | rfl := bit_eq_zero_or_one a <;> obtain rfl | rfl := bit_eq_zero_or_one b <;>
    simp [hadamardBit, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      show (univ : Finset (ZMod 2)) = {0, 1} from by decide] <;>
    rw [← mul_inv, h2] <;> norm_num

/-- The one-qubit factors of the Hadamard transform of the qubits `v`. -/
noncomputable def hadamardFactors (v : κ ↪ ι) (i : ι) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  if i ∈ univ.map v then hadamardBit else 1

omit [Fintype ι] [DecidableEq κ] in
lemma hadamardFactors_mem_unitary (v : κ ↪ ι) (i : ι) :
    hadamardFactors v i ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  unfold hadamardFactors
  split_ifs
  · exact hadamardBit_mem_unitary
  · exact one_mem _

/-- The Hadamard transform of the qubits `v` of a register. -/
noncomputable def hadamardOn (v : κ ↪ ι) :
    unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  ⟨tensorOp (hadamardFactors v), tensorOp_mem_unitary (hadamardFactors_mem_unitary v)⟩

omit [DecidableEq κ] in
lemma hasCone_hadamardOn (v : κ ↪ ι) : HasCone (hadamardOn v) 1 :=
  hasCone_tensorOp (hadamardFactors_mem_unitary v)

omit [DecidableEq κ] in
/-- The entries of the Hadamard transform vanish off the fibres of the other qubits and all have
absolute value `2 ^ (-n / 2)` on them. -/
lemma norm_hadamard_entry (v : κ ↪ ι) (x y : ι → ZMod 2) :
    ‖∏ i, hadamardFactors v i (x i) (y i)‖ =
      if ∀ i, i ∉ univ.map v → x i = y i then (Real.sqrt 2)⁻¹ ^ Fintype.card κ else 0 := by
  rw [← prod_mul_prod_compl (univ.map v), norm_mul, norm_prod, norm_prod]
  have h₁ : ∏ i ∈ univ.map v, ‖hadamardFactors v i (x i) (y i)‖ =
      (Real.sqrt 2)⁻¹ ^ Fintype.card κ := by
    rw [prod_congr rfl (g := fun _ ↦ (Real.sqrt 2)⁻¹) fun i hi ↦ ?_, prod_const, card_map,
      card_univ]
    simp only [hadamardFactors, if_pos hi, hadamardBit, Matrix.of_apply, norm_mul]
    split_ifs <;> simp [Real.sqrt_nonneg, abs_of_nonneg]
  rw [h₁]
  split_ifs with h
  · rw [prod_eq_one fun i hi ↦ ?_, mul_one]
    have hi' := mem_compl.1 hi
    rw [hadamardFactors, if_neg hi', h i hi']
    simp
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    rw [prod_eq_zero (mem_compl.2 hi) (by rw [hadamardFactors, if_neg hi]; simp [hne]), mul_zero]

omit [DecidableEq κ] in
/-- A fibre of the other qubits meets a set of outcomes at most once for each of its elements. -/
lemma card_fibre_le (v : κ ↪ ι) (A : Finset (κ → ZMod 2)) (x : ι → ZMod 2) :
    (univ.filter fun y : ι → ZMod 2 ↦
      (fun j ↦ y (v j)) ∈ A ∧ ∀ i, i ∉ univ.map v → x i = y i).card ≤ A.card := by
  refine card_le_card_of_injOn (fun y j ↦ y (v j)) (fun y hy ↦ (mem_filter.1 hy).2.1) ?_
  intro y hy z hz hyz
  funext i
  by_cases hi : i ∈ univ.map v
  · obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact congrFun hyz j
  · exact ((mem_filter.1 hy).2.2 i hi).symm.trans ((mem_filter.1 hz).2.2 i hi)

omit [DecidableEq κ] in
/-- **Uncertainty relation.** -/
theorem outMass_add_le (v : κ ↪ ι) (ψ : QubitSpace ι) (hψ : ‖ψ‖ = 1)
    (S T : Finset (κ → ZMod 2)) :
    outMass ψ v S + outMass (((hadamardOn v : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
      QubitSpace ι →L[ℂ] QubitSpace ι) ψ) v T ≤
      1 + Real.sqrt ((S.card : ℝ) * T.card / 2 ^ Fintype.card κ) := by
  set W : QubitSpace ι →L[ℂ] QubitSpace ι :=
    ((hadamardOn v : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : QubitSpace ι →L[ℂ] QubitSpace ι)
    with hW
  have hWmem : W ∈ unitary (QubitSpace ι →L[ℂ] QubitSpace ι) := (hadamardOn v).2
  set p : (ι → ZMod 2) → (κ → ZMod 2) := fun x j ↦ x (v j) with hp
  set PS := diagOp (ι := ι) fun x ↦ if p x ∈ S then 1 else 0 with hPS
  set PT := diagOp (ι := ι) fun x ↦ if p x ∈ T then 1 else 0 with hPT
  set φ := W ψ with hφ
  have norm_P : ∀ (C : Finset (κ → ZMod 2)) (χ : QubitSpace ι),
      ‖diagOp (fun x ↦ if p x ∈ C then (1 : ℂ) else 0) χ‖ ^ 2 = outMass χ v C ∧
      (inner ℂ χ (diagOp (fun x ↦ if p x ∈ C then (1 : ℂ) else 0) χ)).re = outMass χ v C := by
    intro C χ
    constructor
    · rw [EuclideanSpace.norm_sq_eq, outMass, sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [diagOp_apply]
      split_ifs <;> simp_all
    · simp only [PiLp.inner_apply, diagOp_apply, RCLike.inner_apply, Complex.re_sum, outMass,
        sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp_all [Complex.mul_conj', ← Complex.ofReal_pow]
  set a := outMass ψ v S with ha
  set b := outMass φ v T with hb
  set e := Real.sqrt ((S.card : ℝ) * T.card / 2 ^ Fintype.card κ) with he
  have ha0 : 0 ≤ a := sum_nonneg fun x _ ↦ sq_nonneg _
  have hb0 : 0 ≤ b := sum_nonneg fun x _ ↦ sq_nonneg _
  -- The overlap of the two projections.
  have hover : ‖inner ℂ (W (PS ψ)) (PT φ)‖ ≤ e * Real.sqrt (a * b) := by
    set c : ℝ := (Real.sqrt 2)⁻¹ ^ Fintype.card κ with hc
    set M : (ι → ZMod 2) → (ι → ZMod 2) → ℝ := fun x y ↦
      if p x ∈ T ∧ p y ∈ S ∧ ∀ i, i ∉ univ.map v → x i = y i then c else 0 with hM
    have hc0 : 0 ≤ c := by positivity
    have hM0 : ∀ x y, 0 ≤ M x y := fun x y ↦ by simp only [hM]; split_ifs <;> simp [hc0]
    have h₁ : ‖inner ℂ (W (PS ψ)) (PT φ)‖ ≤
        ∑ x, ∑ y, M x y * (‖φ.ofLp x‖ * ‖ψ.ofLp y‖) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ ?_)
      rw [norm_mul, RCLike.norm_conj]
      simp only [hPT, diagOp_apply, hW, hadamardOn, tensorOp, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, Matrix.of_apply, norm_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ ↦ le_of_eq ?_
      rw [norm_mul, norm_hadamard_entry, hPS, diagOp_apply, norm_mul]
      by_cases hxT : p x ∈ T <;> by_cases hyS : p y ∈ S <;>
        by_cases hxy : ∀ i, i ∉ univ.map v → x i = y i <;>
        simp only [hM, hxT, hyS, hxy, ↓reduceIte, norm_one, norm_zero, and_self, true_and,
          false_and, and_false, hc] <;> ring
    have hrow : ∀ x, ∑ y, M x y ≤ (if p x ∈ T then c * S.card else 0) := fun x ↦ by
      simp only [hM, ite_and]
      split_ifs with hx
      · rw [← sum_filter, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
        gcongr
        exact card_fibre_le v S x
      · simp
    have hcol : ∀ y, ∑ x, M x y ≤ (if p y ∈ S then c * T.card else 0) := fun y ↦ by
      by_cases hy : p y ∈ S
      · rw [if_pos hy]
        simp only [hM]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        gcongr
        refine le_trans (card_le_card fun x hx ↦ ?_) (card_fibre_le v T y)
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, fun i hi ↦ (hx.2.2 i hi).symm⟩
      · rw [if_neg hy]
        exact le_of_eq (sum_eq_zero fun x _ ↦ by simp [hM, hy])
    have hA : ∑ x, ∑ y, M x y * ‖φ.ofLp x‖ ^ 2 ≤ c * S.card * b := by
      rw [hb, outMass, sum_filter, mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg _)).trans (le_of_eq ?_)
      split_ifs <;> simp_all
    have hB : ∑ x, ∑ y, M x y * ‖ψ.ofLp y‖ ^ 2 ≤ c * T.card * a := by
      rw [sum_comm, ha, outMass, sum_filter, mul_sum]
      refine sum_le_sum fun y _ ↦ ?_
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)).trans (le_of_eq ?_)
      split_ifs <;> simp_all
    have hcs : (∑ x, ∑ y, M x y * (‖φ.ofLp x‖ * ‖ψ.ofLp y‖)) ^ 2 ≤
        c ^ 2 * (S.card * T.card) * (a * b) := by
      rw [← sum_product']
      refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (f := fun q ↦ M q.1 q.2 * ‖φ.ofLp q.1‖ ^ 2) (g := fun q ↦ M q.1 q.2 * ‖ψ.ofLp q.2‖ ^ 2)
        (fun q _ ↦ mul_nonneg (hM0 _ _) (sq_nonneg _))
        (fun q _ ↦ mul_nonneg (hM0 _ _) (sq_nonneg _)) fun q _ ↦ le_of_eq (by ring)).trans ?_
      rw [sum_product, sum_product]
      refine (mul_le_mul hA hB (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
        mul_nonneg (hM0 _ _) (sq_nonneg _)) (by positivity)).trans (le_of_eq ?_)
      ring
    refine h₁.trans ((le_abs_self _).trans ((Real.abs_le_sqrt hcs).trans (le_of_eq ?_)))
    rw [Real.sqrt_mul (by positivity), he]
    congr 2
    rw [hc, inv_pow, inv_pow, ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by norm_num),
      ← div_eq_inv_mul]
  -- The two projections applied to the state.
  set χ := PS ψ + star W (PT φ) with hχ
  have hWn : ∀ z, ‖star W z‖ = ‖z‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hWmem)
  have hinner : ∀ z, inner ℂ z (star W (PT φ)) = inner ℂ (W z) (PT φ) := fun z ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hab : a + b ≤ ‖χ‖ := by
    have h₁ : (inner ℂ ψ χ).re = a + b := by
      rw [hχ, inner_add_right, hinner, Complex.add_re, hPS, hPT, (norm_P S ψ).2, (norm_P T φ).2]
    calc a + b = (inner ℂ ψ χ).re := h₁.symm
      _ ≤ ‖inner ℂ ψ χ‖ := Complex.re_le_norm _
      _ ≤ ‖ψ‖ * ‖χ‖ := norm_inner_le_norm _ _
      _ = ‖χ‖ := by rw [hψ, one_mul]
  have hχn : ‖χ‖ ^ 2 ≤ a + b + 2 * (e * Real.sqrt (a * b)) := by
    rw [hχ, norm_add_sq (𝕜 := ℂ), hinner, hWn, hPS, hPT, (norm_P S ψ).1, (norm_P T φ).1]
    have := (Complex.re_le_norm _).trans hover
    simp only [RCLike.re_to_complex]
    simp only [hPS, hPT] at this
    linarith
  have hsq : (a + b) ^ 2 ≤ (1 + e) * (a + b) := by
    have h₁ : (a + b) ^ 2 ≤ ‖χ‖ ^ 2 := pow_le_pow_left₀ (by linarith) hab 2
    have h₂ : 2 * Real.sqrt (a * b) ≤ a + b := by
      have := Real.sqrt_le_iff.2 ⟨(by linarith : 0 ≤ (a + b) / 2),
        (by nlinarith [sq_nonneg (a - b)] : a * b ≤ ((a + b) / 2) ^ 2)⟩
      linarith
    have he0 : 0 ≤ e := Real.sqrt_nonneg _
    nlinarith
  rcases (add_nonneg ha0 hb0).eq_or_lt with h | h
  · linarith [Real.sqrt_nonneg ((S.card : ℝ) * T.card / 2 ^ Fintype.card κ)]
  · exact le_of_mul_le_mul_right (by linarith) h

end Quantum.NLTS
