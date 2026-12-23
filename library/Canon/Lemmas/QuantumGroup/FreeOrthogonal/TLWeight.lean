import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TLPair
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Expectation

/-!
# The weight of the Temperley–Lieb operators and the expectation onto them

For a cup datum `D` the matrix `q = |β|⁻¹ Tᵀ conj T` is positive definite and fixes the cup
vector, so its tensor powers commute with all Temperley–Lieb operators. The weighted trace gives
the conditional expectation `tlExp` onto the Temperley–Lieb operators; it commutes with adding an
identity factor on the left, and it is linear over the Temperley–Lieb operators.
-/

noncomputable section

namespace FreeOrth

open Matrix CupData
open scoped ComplexOrder

variable {n k l m : ℕ}

/-- A matrix applied to every tensor factor. -/
def tensPow (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : TMat n k k :=
  Matrix.of fun I J => ∏ i, A (I i) (J i)

/-- Entries of a tensor power. -/
@[simp]
theorem tensPow_apply (A : Matrix (Fin n) (Fin n) ℂ) (I J : Fin k → Fin n) :
    tensPow A k I J = ∏ i, A (I i) (J i) := rfl

/-- Tensor powers are multiplicative. -/
theorem tensPow_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    tensPow A k * tensPow B k = tensPow (A * B) k := by
  ext I J
  simp only [Matrix.mul_apply, tensPow_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i x => A (I i) x * B x (J i)).symm

/-- The tensor power of the identity. -/
@[simp]
theorem tensPow_one : tensPow (1 : Matrix (Fin n) (Fin n) ℂ) k = 1 := by
  ext I J
  by_cases h : I = J
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [tensPow_apply, Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- Tensor powers respect adjoints. -/
theorem tensPow_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) :
    (tensPow A k)ᴴ = tensPow Aᴴ k := by
  ext I J
  simp

/-- A tensor power splits into tensor products of tensor powers. -/
theorem tens_tensPow (A : Matrix (Fin n) (Fin n) ℂ) :
    tens (tensPow A k) (tensPow A l) = tensPow A (k + l) := by
  ext I J
  simp [tens_apply, Fin.prod_univ_add]

/-- Tensor powers are compatible with transport. -/
@[simp]
theorem castM_tensPow (A : Matrix (Fin n) (Fin n) ℂ) (h h' : k = l) :
    castM h h' (tensPow A k) = tensPow A l := by
  subst h; rfl

namespace CupData

variable (D : CupData n)

/-- The one-site weight `|β|⁻¹ Tᵀ conj T`. -/
def weightMat : Matrix (Fin n) (Fin n) ℂ :=
  ((|D.beta|⁻¹ : ℝ) : ℂ) • (D.matᵀ * D.mat.map (starRingEnd ℂ))

/-- The weight on `k` tensor factors. -/
def weight (k : ℕ) : TMat n k k := tensPow D.weightMat k

/-- The transpose of `T` times its adjoint is the scalar `β`. -/
theorem transpose_mul_conjTranspose : D.matᵀ * D.matᴴ = (D.beta : ℂ) • 1 := by
  simpa [transpose_mul, conjTranspose, transpose_map] using congrArg Matrix.transpose D.conj_mul

/-- The one-site weight is `Bᴴ B` for an invertible `B`. -/
theorem exists_weightMat_eq :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, IsUnit B.det ∧ D.weightMat = Bᴴ * B := by
  have hb : (D.beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D.beta_ne
  have hs : (Real.sqrt |D.beta|⁻¹ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sqrt_pos.2 (inv_pos.2 (abs_pos.2 D.beta_ne))).ne'
  refine ⟨(Real.sqrt |D.beta|⁻¹ : ℂ) • D.mat.map (starRingEnd ℂ),
    Matrix.isUnit_det_of_right_inverse
      (B := (Real.sqrt |D.beta|⁻¹ : ℂ)⁻¹ • ((D.beta : ℂ)⁻¹ • D.mat)) ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, D.conj_mul, smul_smul, smul_smul,
      smul_smul, mul_assoc _ ((D.beta : ℂ))⁻¹, inv_mul_cancel₀ hb, mul_one, mul_inv_cancel₀ hs,
      one_smul]
  · have he : (D.mat.map (starRingEnd ℂ))ᴴ = D.matᵀ := by
      ext i j
      simp
    rw [weightMat, conjTranspose_smul, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.2 (abs_nonneg D.beta))]

/-- The weights are positive definite. -/
theorem weight_posDef (k : ℕ) : (D.weight k).PosDef := by
  obtain ⟨B, hB, h⟩ := D.exists_weightMat_eq
  have hu : IsUnit (tensPow B k) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_det_of_right_inverse (B := tensPow B⁻¹ k) ?_)
    rw [tensPow_mul, Matrix.mul_nonsing_inv _ hB, tensPow_one]
  rw [weight, h, ← tensPow_mul, ← tensPow_conjTranspose]
  exact PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit hu)

/-- The weight fixes the cup vector, as a matrix. -/
theorem weightMat_mul_mat_mul : D.weightMat * D.mat * D.weightMatᵀ = D.mat := by
  have hb : (D.beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D.beta_ne
  have ht : (D.mat.map (starRingEnd ℂ))ᵀ = D.matᴴ := rfl
  have hs : ((|D.beta|⁻¹ : ℝ) : ℂ) * ((|D.beta|⁻¹ : ℝ) : ℂ) * ((D.beta : ℂ) * (D.beta : ℂ)) =
      1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    rw [← abs_mul_abs_self D.beta]
    have := abs_pos.2 D.beta_ne
    field_simp
  rw [weightMat, transpose_smul, transpose_mul, transpose_transpose, ht, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc (D.matᵀ) _ D.mat, D.conj_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_assoc (D.matᵀ) D.matᴴ,
    D.transpose_mul_conjTranspose, Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul,
    mul_assoc _ (D.beta : ℂ), hs, one_smul]

/-- The weight fixes the cup vector. -/
theorem cupVec_weight : D.cupVec * D.weight 0 = D.weight 2 * D.cupVec := by
  ext I J
  simp only [Matrix.mul_apply, weight, tensPow_apply, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, cupVec, Matrix.of_apply,
    Fin.prod_univ_two]
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  conv_lhs => rw [← D.weightMat_mul_mat_mul]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The weights commute with the Temperley–Lieb operators. -/
theorem weight_comm {x : TMat n k l} (hx : x ∈ TL D k l) : x * D.weight k = D.weight l * x := by
  change TLPair D D x x at hx
  suffices H : ∀ {k l : ℕ} {x y : TMat n k l}, TLPair D D x y →
      x * D.weight k = D.weight l * x from H hx
  intro k l x y h
  induction h with
  | one k => simp
  | cup => exact D.cupVec_weight
  | @adjoint k l x y _ ih =>
    have h := congrArg conjTranspose ih
    rw [conjTranspose_mul, conjTranspose_mul, (D.weight_posDef k).1.eq,
      (D.weight_posDef l).1.eq] at h
    exact h.symm
  | comp _ _ ih ih' => rw [Matrix.mul_assoc, ih', ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  | tensor _ _ ih ih' =>
    simp only [weight] at ih ih' ⊢
    rw [← tens_tensPow, ← tens_tensPow, tens_mul, tens_mul, ih, ih']
  | cast h h' _ ih =>
    subst h h'
    simpa using ih
  | zero k l => simp
  | add _ _ ih ih' => rw [Matrix.add_mul, Matrix.mul_add, ih, ih']
  | smul z _ ih => rw [Matrix.smul_mul, Matrix.mul_smul, ih]

end CupData

/-- The Temperley–Lieb operators of a cup datum, with their weights, as a weighted family. -/
def tlFamily (D : CupData n) : WeightedStarFamily (fun k : ℕ => Fin k → Fin n) where
  space a b := TL D b a
  weight := D.weight
  mul_mem hx hy := TLPair.comp hx hy
  conjTranspose_mem hx := TLPair.adjoint hx
  one_mem a := TLPair.one a
  weight_posDef := D.weight_posDef
  weight_comm hy := D.weight_comm hy

/-- An identity factor added on the left. -/
def lft (x : TMat n k l) : TMat n (k + 1) (l + 1) :=
  Matrix.of fun I J => if I 0 = J 0 then x (Fin.tail I) (Fin.tail J) else 0

/-- Entries of an operator with an identity factor added on the left. -/
@[simp]
theorem lft_cons (x : TMat n k l) (a b : Fin n) (I : Fin l → Fin n) (J : Fin k → Fin n) :
    lft x (Fin.cons a I) (Fin.cons b J) = if a = b then x I J else 0 := by
  simp [lft]

/-- An identity factor on the left is a tensor product with an identity. -/
theorem lft_eq_castM_tens (x : TMat n k l) :
    lft x = castM (Nat.add_comm 1 k) (Nat.add_comm 1 l) (tens (1 : TMat n 1 1) x) := by
  ext I J
  have h0 : ∀ {p : ℕ} (I : Fin (p + 1) → Fin n),
      (fun i : Fin 1 => I (Fin.cast (Nat.add_comm 1 p) (Fin.castAdd p i))) = fun _ => I 0 :=
    fun I => funext fun i => congrArg I (Fin.ext (by simp))
  have hs : ∀ {p : ℕ} (I : Fin (p + 1) → Fin n),
      (fun i : Fin p => I (Fin.cast (Nat.add_comm 1 p) (Fin.natAdd 1 i))) = Fin.tail I :=
    fun I => funext fun i => congrArg I (Fin.ext (by simp))
  rw [castM_apply, tens_apply, h0, h0, hs, hs, Matrix.one_apply]
  simp [lft, funext_iff, ite_mul]

/-- An identity factor on the left preserves Temperley–Lieb operators. -/
theorem lft_mem_TL {D : CupData n} {x : TMat n k l} (hx : x ∈ TL D k l) :
    lft x ∈ TL D (k + 1) (l + 1) := by
  rw [lft_eq_castM_tens]
  exact ((TLPair.one 1).tensor hx).cast _ _

/-- A sum over multi-indices of positive length, split at the first entry. -/
theorem sum_cons {M : Type*} [AddCommMonoid M] (f : (Fin (k + 1) → Fin n) → M) :
    ∑ I, f I = ∑ a : Fin n, ∑ I : Fin k → Fin n, f (Fin.cons a I) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Fin n) _ _ fun _ => rfl).symm

namespace CupData

variable (D : CupData n)

/-- The weighted partial trace over the first factor, as a Temperley–Lieb expression. -/
def leftTrace (z : TMat n (k + 1) (l + 1)) : TMat n k l :=
  ((|D.beta|⁻¹ : ℝ) : ℂ) •
    ((D.cupAt (0 : Fin (l + 1)))ᴴ * lft z * D.cupAt (0 : Fin (k + 1)))

/-- The weighted partial trace preserves Temperley–Lieb operators. -/
theorem leftTrace_mem_TL {z : TMat n (k + 1) (l + 1)} (hz : z ∈ TL D (k + 1) (l + 1)) :
    D.leftTrace z ∈ TL D k l :=
  ((((cupAt_mem_TL D (0 : Fin (l + 1))).adjoint).comp (lft_mem_TL hz)).comp
    (cupAt_mem_TL D (0 : Fin (k + 1)))).smul _

/-- An insertion at the start, at entries given by their first two values. -/
theorem cupAt_zero_cons (a b : Fin n) (I J : Fin k → Fin n) :
    D.cupAt (0 : Fin (k + 1)) (Fin.cons a (Fin.cons b I)) J =
      if I = J then D.mat a b else 0 := by
  have h : ∀ p : Fin k, skip (0 : ℕ) p = p.succ.succ := fun p => rfl
  simp only [cupAt, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  simp [funext_iff, h]

/-- Entries of the weighted partial trace. -/
theorem leftTrace_apply (z : TMat n (k + 1) (l + 1)) (I : Fin l → Fin n) (J : Fin k → Fin n) :
    D.leftTrace z I J = ∑ a, ∑ b, D.weightMat b a * z (Fin.cons a I) (Fin.cons b J) := by
  have h1 : ∀ (Y : TMat n (k + 2) (l + 2)), (D.cupAt (0 : Fin (l + 1)))ᴴ * Y *
      D.cupAt (0 : Fin (k + 1)) = Matrix.of fun I J => ∑ d, ∑ b, ∑ c, ∑ a,
        star (D.mat c a) * Y (Fin.cons c (Fin.cons a I)) (Fin.cons d (Fin.cons b J)) *
          D.mat d b := by
    intro Y
    ext I J
    simp only [Matrix.mul_apply, conjTranspose_apply, sum_cons (M := ℂ), cupAt_zero_cons,
      apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.of_apply, Finset.sum_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
  rw [leftTrace, h1]
  simp only [Matrix.smul_apply, Matrix.of_apply, lft_cons, mul_ite, ite_mul, mul_zero, zero_mul,
    smul_eq_mul, Finset.mul_sum, weightMat, Matrix.mul_apply, transpose_apply, map_apply,
    Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [starRingEnd_apply]
  ring

end CupData

/-- The conditional expectation onto the Temperley–Lieb operators from `k` to `l` factors. -/
def tlExp (D : CupData n) (k l : ℕ) : TMat n k l →ₗ[ℂ] TMat n k l :=
  (tlFamily D).expectation l k

variable (D : CupData n)

/-- The expectation takes values in the Temperley–Lieb operators. -/
theorem tlExp_mem (x : TMat n k l) : tlExp D k l x ∈ TL D k l :=
  (tlFamily D).expectation_mem l k x

/-- The expectation fixes the Temperley–Lieb operators. -/
theorem tlExp_of_mem {x : TMat n k l} (hx : x ∈ TL D k l) : tlExp D k l x = x :=
  (tlFamily D).expectation_of_mem hx

/-- The expectation commutes with Temperley–Lieb operators on the left. -/
theorem tlExp_mul_left {y : TMat n l m} (hy : y ∈ TL D l m) (x : TMat n k l) :
    tlExp D k m (y * x) = y * tlExp D k l x := by
  simpa [tlExp] using (tlFamily D).expectation_mul_mul (d := k) hy x ((tlFamily D).one_mem k)

/-- The expectation commutes with Temperley–Lieb operators on the right. -/
theorem tlExp_mul_right (x : TMat n l m) {z : TMat n k l} (hz : z ∈ TL D k l) :
    tlExp D k m (x * z) = tlExp D l m x * z := by
  simpa [tlExp] using (tlFamily D).expectation_mul_mul (a := m) ((tlFamily D).one_mem m) x hz

/-- The expectation commutes with adjoints. -/
theorem tlExp_conjTranspose (x : TMat n k l) :
    tlExp D l k xᴴ = (tlExp D k l x)ᴴ :=
  (tlFamily D).expectation_conjTranspose l k x

/-- The expectation commutes with an identity factor on the left. -/
theorem tlExp_lft (x : TMat n k l) :
    tlExp D (k + 1) (l + 1) (lft x) = lft (tlExp D k l x) := by
  refine (tlFamily D).expectation_eq (lft_mem_TL (tlExp_mem D x)) fun z hz => ?_
  have key : ∀ y : TMat n k l, Matrix.trace (z * lft y * D.weight (k + 1)) =
      Matrix.trace (D.leftTrace z * y * D.weight k) := by
    intro y
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_cons (M := ℂ), D.leftTrace_apply,
      lft_cons,
      CupData.weight, tensPow_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_mul, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun p => (p.2.1, p.2.2.2.1, p.2.2.2.2, p.1, p.2.2.1)
        invFun := fun q => (q.2.2.2.1, q.1, q.2.2.2.2, q.2.1, q.2.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun p => ?_
    simp only [Equiv.coe_fn_mk]
    ring
  exact (key _).trans (((tlFamily D).trace_expectation x (D.leftTrace_mem_TL hz)).trans
    (key x).symm)

end FreeOrth
