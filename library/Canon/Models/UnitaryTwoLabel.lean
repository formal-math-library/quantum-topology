import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

noncomputable section

namespace Canon.Models.UnitaryTwoLabel

open scoped ComplexConjugate InnerProductSpace

/-- The space `ℂ²` with its standard Hermitian inner product. -/
abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)

/-- Coordinatewise complex conjugation on `ℂ²`, a conjugate-linear map. -/
def conjMap : E2 →ₗ⋆[ℂ] E2 where
  toFun x := WithLp.toLp 2 fun k => conj (x k)
  map_add' x y := by ext k; simp only [PiLp.add_apply, map_add]
  map_smul' c x := by ext k; simp only [PiLp.smul_apply, smul_eq_mul, map_mul]

/-- Conjugation acts on coordinates. -/
theorem conjMap_apply (x : E2) (k : Fin 2) : conjMap x k = conj (x k) := rfl

/-- Conjugation is an involution. -/
theorem conjMap_conjMap (x : E2) : conjMap (conjMap x) = x := by
  ext k; simp [conjMap_apply]

/-- The pairing `⟪x̄, y⟫` is the coordinate dot product `x₀ y₀ + x₁ y₁`. -/
theorem inner_conjMap (x y : E2) : ⟪conjMap x, y⟫_ℂ = ∑ k, x k * y k := by
  simp [PiLp.inner_apply, conjMap_apply, mul_comm]

/-- The pairing `⟪x̄, y⟫` is symmetric. -/
theorem inner_conjMap_comm (x y : E2) : ⟪conjMap x, y⟫_ℂ = ⟪conjMap y, x⟫_ℂ := by
  rw [inner_conjMap, inner_conjMap]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- A vector is fixed by conjugation iff its coordinates are real. -/
theorem conjMap_eq_self_iff (x : E2) : conjMap x = x ↔ ∀ k, (x k).im = 0 := by
  refine ⟨fun h k => Complex.conj_eq_iff_im.mp (congrArg (· k) h), fun h => ?_⟩
  ext k; exact Complex.conj_eq_iff_im.mpr (h k)

/-- A skewed swap `x ↦ (2 x̄₁, x̄₀ / 2)`: a conjugate-linear involution of `ℂ²`. -/
def skewMap : E2 →ₗ⋆[ℂ] E2 where
  toFun x := WithLp.toLp 2 ![2 * conj (x 1), conj (x 0) / 2]
  map_add' x y := by
    ext k; fin_cases k <;>
      simp only [Fin.isValue, PiLp.add_apply, map_add, Fin.zero_eta, Matrix.cons_val_zero,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
  map_smul' c x := by
    ext k; fin_cases k <;>
      simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, map_mul, Fin.zero_eta,
        Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring

/-- The skewed swap is an involution. -/
theorem skewMap_skewMap (x : E2) : skewMap (skewMap x) = x := by
  ext k; fin_cases k
  · simp [skewMap, map_ofNat]; field_simp
  · simp [skewMap, map_ofNat]

/-- For the skewed swap, `⟪x*, y⟫` is not symmetric: `⟪e₀*, e₁⟫ = 1/2` but `⟪e₁*, e₀⟫ = 2`. -/
theorem skewMap_not_symm :
    ⟪skewMap (EuclideanSpace.single 0 1), EuclideanSpace.single 1 1⟫_ℂ ≠
      ⟪skewMap (EuclideanSpace.single 1 1), EuclideanSpace.single 0 1⟫_ℂ := by
  simp [skewMap, PiLp.inner_apply, map_ofNat]
  norm_num

/-- The standard basis vector `eᵢ` of `ℂ²`. -/
abbrev e (i : Fin 2) : E2 := EuclideanSpace.single i 1

/-- The amplitude `wⁿ (w²)^{g-1}` of one label of weight `w`. -/
def amp (w : ℝ) (g n : ℕ) : ℂ := (w : ℂ) ^ n * ((w : ℂ) ^ 2) ^ ((g : ℤ) - 1)

/-- The loop tensor `Z_{g,n} = ∑ᵢ wᵢⁿ (wᵢ²)^{g-1} eᵢ^{⊗n}`. -/
def loopTwo (w : Fin 2 → ℝ) (g n : ℕ) : PiTensorProduct ℂ fun _ : Fin n => E2 :=
  ∑ i, amp (w i) g n • PiTensorProduct.tprod ℂ fun _ : Fin n => e i

/-- The coefficient of a tensor at a multi-index in the product of an orthonormal basis. -/
abbrev coeff {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ E2) {n : ℕ}
    (t : PiTensorProduct ℂ fun _ : Fin n => E2) (p : Fin n → ι) : ℂ :=
  (Basis.piTensorProduct fun _ : Fin n => b.toBasis).repr t p

variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ E2)

/-- The coordinates of a conjugation-fixed vector are real. -/
theorem conj_coord {x : E2} (hx : conjMap x = x) (k : Fin 2) : conj (x k) = x k :=
  congrArg (· k) hx

/-- The coefficients of `Z_{g,n}` in a real orthonormal basis `{bₗ}`. -/
theorem coeff_loopTwo (hb : ∀ l, conjMap (b l) = b l) (w : Fin 2 → ℝ) (g n : ℕ)
    (p : Fin n → ι) : coeff b (loopTwo w g n) p = ∑ i, amp (w i) g n * ∏ m, b (p m) i := by
  simp only [coeff, loopTwo, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, conj_coord (hb _)]

/-- The columns of a real orthonormal basis are orthonormal: `∑ₗ bₗᵢ bₗⱼ = δᵢⱼ`. -/
theorem sum_col (hb : ∀ l, conjMap (b l) = b l) (i j : Fin 2) :
    ∑ l, b l i * b l j = if i = j then 1 else 0 := by
  have h := b.sum_inner_mul_inner (e i) (e j)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul, conj_coord (hb _), PiLp.single_apply] at h
  rw [h]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- The rows of a real orthonormal basis are orthonormal: `∑ₖ bᵢₖ bⱼₖ = δᵢⱼ`. -/
theorem sum_row [DecidableEq ι] (hb : ∀ l, conjMap (b l) = b l) (i j : ι) :
    ∑ k, b i k * b j k = if i = j then 1 else 0 := by
  rw [← b.inner_eq_ite i j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.inner_apply, conj_coord (hb i), mul_comm]

/-- Contracting two one-index vectors with the copairing `∑ₗ bₗ ⊗ bₗ`. -/
theorem sum_pair (hb : ∀ l, conjMap (b l) = b l) (X Y : Fin 2 → ℂ) :
    ∑ l, (∑ a, X a * b l a) * (∑ a, Y a * b l a) = ∑ a, X a * Y a := by
  calc ∑ l, (∑ a, X a * b l a) * (∑ a, Y a * b l a)
      = ∑ a, ∑ a', X a * Y a' * ∑ l, b l a * b l a' := by
        simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ a, X a * Y a := by simp [sum_col b hb, mul_ite]

/-- `Z_{g,n}` is invariant under permuting the tensor factors. -/
theorem reindex_loopTwo (w : Fin 2 → ℝ) (g n : ℕ) (σ : Equiv.Perm (Fin n)) :
    PiTensorProduct.reindex ℂ (fun _ => E2) σ (loopTwo w g n) = loopTwo w g n := by
  simp only [loopTwo, map_sum, map_smul, PiTensorProduct.reindex_tprod]

/-- The coefficients of `Z_{g,n}` in a real orthonormal basis are real. -/
theorem conj_coeff_loopTwo (w : Fin 2 → ℝ) (hb : ∀ l, conjMap (b l) = b l) (g n : ℕ)
    (p : Fin n → ι) : conj (coeff b (loopTwo w g n) p) = coeff b (loopTwo w g n) p := by
  rw [coeff_loopTwo b hb]
  simp only [map_sum, map_mul, map_prod, conj_coord (hb _), amp, map_pow, map_zpow₀,
    Complex.conj_ofReal]

/-- `Z_{g₁+g₂,m+k}` is `Z_{g₁,m+1}` glued to `Z_{g₂,k+1}` along one circle. -/
theorem glue_loopTwo (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) (hb : ∀ l, conjMap (b l) = b l)
    (g₁ g₂ m k : ℕ) (i : Fin m → ι) (j : Fin k → ι) :
    coeff b (loopTwo w (g₁ + g₂) (m + k)) (Fin.append i j) = ∑ l,
      coeff b (loopTwo w g₁ (m + 1)) (Fin.snoc (α := fun _ => ι) i l) *
        coeff b (loopTwo w g₂ (k + 1)) (Fin.cons l j) := by
  simp only [coeff_loopTwo b hb, Fin.prod_univ_add (a := m) (b := k), Fin.append_left,
    Fin.append_right, Fin.prod_univ_castSucc (n := m), Fin.snoc_castSucc, Fin.snoc_last,
    Fin.prod_univ_succ (n := k), Fin.cons_zero, Fin.cons_succ]
  rw [Eq.comm]
  calc _ = ∑ l, (∑ a, (amp (w a) g₁ (m + 1) * ∏ r, b (i r) a) * b l a) *
        (∑ a, (amp (w a) g₂ (k + 1) * ∏ r, b (j r) a) * b l a) :=
        Finset.sum_congr rfl fun l _ => by
          congr 1 <;> exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
        rw [sum_pair b hb]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hA : ((w a : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hw a)
        simp only [amp]
        rw [show ((g₁ + g₂ : ℕ) : ℤ) - 1 = ((g₁ : ℤ) - 1) + ((g₂ : ℤ) - 1) + 1 by push_cast; ring,
          zpow_add₀ hA, zpow_add₀ hA, zpow_one]
        ring

/-- `Z_{g+1,m}` is `Z_{g,m+2}` with its last two circles glued together. -/
theorem selfGlue_loopTwo (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) (hb : ∀ l, conjMap (b l) = b l)
    (g m : ℕ) (i : Fin m → ι) :
    coeff b (loopTwo w (g + 1) m) i = ∑ l, coeff b (loopTwo w g (m + 2))
      (Fin.snoc (α := fun _ => ι) (Fin.snoc (α := fun _ => ι) i l) l) := by
  simp only [coeff_loopTwo b hb, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  calc _ = ∑ a, amp (w a) g (m + 2) * (∏ r, b (i r) a) * ∑ l, b l a * b l a := by
        simp only [sum_col b hb, if_true, mul_one]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hA : ((w a : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hw a)
        simp only [amp]
        rw [show ((g + 1 : ℕ) : ℤ) - 1 = ((g : ℤ) - 1) + 1 by push_cast; ring, zpow_add₀ hA,
          zpow_one]
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring

/-- The cylinder `Z_{0,2}` has coefficients `δᵢⱼ` in a real orthonormal basis. -/
theorem cylinder_loopTwo (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) [DecidableEq ι]
    (hb : ∀ l, conjMap (b l) = b l) (i j : ι) :
    coeff b (loopTwo w 0 2) ![i, j] = if i = j then 1 else 0 := by
  rw [coeff_loopTwo b hb, ← sum_row b hb]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hA : ((w a : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hw a)
  simp only [amp, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
    zero_sub, zpow_neg, zpow_one, mul_inv_cancel₀ hA, one_mul]

/-- The standard basis of `ℂ²` is fixed by conjugation. -/
theorem conjMap_basisFun (l : Fin 2) :
    conjMap (EuclideanSpace.basisFun (Fin 2) ℂ l) = EuclideanSpace.basisFun (Fin 2) ℂ l := by
  ext k; simp [conjMap_apply, PiLp.single_apply, apply_ite]

/-- The unitary swap `e₀ ↔ e₁` of `ℂ²`. -/
def swapV : E2 ≃ₗᵢ[ℂ] E2 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap 0 1)

/-- The swap exchanges the standard basis vectors: `V e₀ = e₁`. -/
theorem swapV_e (i : Fin 2) : swapV (e i) = e (Equiv.swap 0 1 i) :=
  EuclideanSpace.piLpCongrLeft_single _ i 1

/-- The swap preserves the bilinear form `⟪x̄, y⟫`. -/
theorem inner_conjMap_swapV (x y : E2) :
    ⟪conjMap (swapV x), swapV y⟫_ℂ = ⟪conjMap x, y⟫_ℂ := by
  rw [inner_conjMap, inner_conjMap, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [swapV, LinearIsometryEquiv.piLpCongrLeft_apply]
  ring

/-- The weights `(1, 2)`. -/
def w12 : Fin 2 → ℝ := ![1, 2]

/-- The weights `(2, 1)`. -/
def w21 : Fin 2 → ℝ := ![2, 1]

/-- The weights `(1, 2)` are nonzero. -/
theorem w12_ne_zero (i : Fin 2) : w12 i ≠ 0 := by fin_cases i <;> norm_num [w12]

/-- The weights `(2, 1)` are nonzero. -/
theorem w21_ne_zero (i : Fin 2) : w21 i ≠ 0 := by fin_cases i <;> norm_num [w21]

/-- The swap carries `Z_{g,n}` of the weights `(1, 2)` to that of the weights `(2, 1)`. -/
theorem map_swapV_loopTwo (g n : ℕ) :
    PiTensorProduct.map (fun _ => swapV.toLinearEquiv.toLinearMap) (loopTwo w12 g n) =
      loopTwo w21 g n := by
  rw [loopTwo, loopTwo, map_sum]
  simp only [map_smul, PiTensorProduct.map_tprod]
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, swapV_e,
    Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, w12, w21]
  rw [add_comm]
  rfl

/-- The disc `Z_{0,1}` has coefficient `1/w₀` at `e₀`. -/
theorem coeff_loopTwo_disc (w : Fin 2 → ℝ) :
    coeff (EuclideanSpace.basisFun (Fin 2) ℂ) (loopTwo w 0 1) ![0] = (w 0 : ℂ) ^ 1 *
      ((w 0 : ℂ) ^ 2) ^ ((0 : ℤ) - 1) := by
  rw [coeff_loopTwo _ conjMap_basisFun, Fin.sum_univ_two]
  simp [amp]

/-- The identity does not carry `Z_{0,1}` of the weights `(1, 2)` to that of `(2, 1)`. -/
theorem loopTwo_disc_ne : loopTwo w12 0 1 ≠ loopTwo w21 0 1 := by
  intro h
  have h' := congrArg (fun t => coeff (EuclideanSpace.basisFun (Fin 2) ℂ) t ![0]) h
  simp only [coeff_loopTwo_disc, w12, w21] at h'
  norm_num at h'

/-- In the standard basis, `Z_{0,3}` has coefficient `wᵢ` at `(i, i, i)` and `0` elsewhere. -/
theorem coeff_basisFun_pants (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) (i j k : Fin 2) :
    coeff (EuclideanSpace.basisFun (Fin 2) ℂ) (loopTwo w 0 3) ![i, j, k] =
      if i = j ∧ i = k then (w i : ℂ) else 0 := by
  have h0 : (w 0 : ℂ) ≠ 0 := by exact_mod_cast hw 0
  have h1 : (w 1 : ℂ) ≠ 0 := by exact_mod_cast hw 1
  rw [coeff_loopTwo _ conjMap_basisFun]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, Fin.prod_univ_three, amp, PiLp.single_apply] <;> field_simp

/-- In the standard basis, `Z_{0,1}` has coefficient `wᵢ⁻¹` at `i`. -/
theorem coeff_basisFun_disc (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) (i : Fin 2) :
    coeff (EuclideanSpace.basisFun (Fin 2) ℂ) (loopTwo w 0 1) ![i] = (w i : ℂ)⁻¹ := by
  have h0 : (w 0 : ℂ) ≠ 0 := by exact_mod_cast hw 0
  have h1 : (w 1 : ℂ) ≠ 0 := by exact_mod_cast hw 1
  rw [coeff_loopTwo _ conjMap_basisFun]
  fin_cases i <;> simp [amp, PiLp.single_apply] <;> field_simp

/-- The swapped standard basis `(e₁, e₀)` of `ℂ²`: the image of the standard basis under the
swap. -/
def swapBasis : OrthonormalBasis (Fin 2) ℂ E2 := (EuclideanSpace.basisFun (Fin 2) ℂ).map swapV

/-- The swapped basis sends `i` to `e (swap i)`. -/
theorem swapBasis_apply (l : Fin 2) : swapBasis l = e (Equiv.swap 0 1 l) := by
  rw [swapBasis, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, swapV_e]

/-- The swapped basis is fixed by conjugation. -/
theorem conjMap_swapBasis (l : Fin 2) : conjMap (swapBasis l) = swapBasis l := by
  have h := conjMap_basisFun (Equiv.swap 0 1 l)
  rw [EuclideanSpace.basisFun_apply] at h
  rw [swapBasis_apply]
  exact h

/-- In the swapped basis, `Z_{0,3}` has coefficient `w_{swap i}` at `(i, i, i)`, `0` elsewhere. -/
theorem coeff_swapBasis_pants (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) (i j k : Fin 2) :
    coeff swapBasis (loopTwo w 0 3) ![i, j, k] =
      if i = j ∧ i = k then (w (Equiv.swap 0 1 i) : ℂ) else 0 := by
  have h0 : (w 0 : ℂ) ≠ 0 := by exact_mod_cast hw 0
  have h1 : (w 1 : ℂ) ≠ 0 := by exact_mod_cast hw 1
  rw [coeff_loopTwo _ conjMap_swapBasis]
  simp only [swapBasis_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.prod_univ_three, amp, PiLp.single_apply] <;> field_simp

/-- In the swapped basis, `Z_{0,1}` has coefficient `w_{swap i}⁻¹` at `i`. -/
theorem coeff_swapBasis_disc (w : Fin 2 → ℝ) (hw : ∀ i, w i ≠ 0) (i : Fin 2) :
    coeff swapBasis (loopTwo w 0 1) ![i] = (w (Equiv.swap 0 1 i) : ℂ)⁻¹ := by
  have h0 : (w 0 : ℂ) ≠ 0 := by exact_mod_cast hw 0
  have h1 : (w 1 : ℂ) ≠ 0 := by exact_mod_cast hw 1
  rw [coeff_loopTwo _ conjMap_swapBasis]
  simp only [swapBasis_apply]
  fin_cases i <;> simp [amp, PiLp.single_apply] <;> field_simp

/-- The entry `1/√2` of the basis rotated by `45°`. -/
def rc : ℝ := (√2)⁻¹

/-- `(1/√2)² = 1/2`. -/
theorem rc_mul_rc : (rc : ℂ) * rc = 1 / 2 := by
  rw [← Complex.ofReal_mul, rc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- The vectors `(1, 1)/√2` and `(1, -1)/√2` of the basis rotated by `45°`. -/
def rotVec (l : Fin 2) : E2 := WithLp.toLp 2 ![(rc : ℂ), if l = 0 then (rc : ℂ) else -(rc : ℂ)]

/-- The rotated vectors are orthonormal. -/
theorem rotVec_orthonormal : Orthonormal ℂ rotVec := by
  rw [orthonormal_iff_ite]
  intro i j
  have hrc : |rc| = rc := abs_of_nonneg (by rw [rc]; positivity)
  rw [rotVec, rotVec, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal, hrc] <;>
    first | linear_combination 2 * rc_mul_rc | ring

/-- The real orthonormal basis of `ℂ²` rotated by `45°`: `(1, 1)/√2`, `(1, -1)/√2`. -/
def rotBasis : OrthonormalBasis (Fin 2) ℂ E2 :=
  OrthonormalBasis.mk rotVec_orthonormal
    (rotVec_orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

/-- The rotated basis consists of the rotated vectors. -/
theorem rotBasis_apply (l : Fin 2) : rotBasis l = rotVec l := by
  rw [rotBasis, OrthonormalBasis.coe_mk]

/-- The rotated basis is fixed by conjugation. -/
theorem conjMap_rotBasis (l : Fin 2) : conjMap (rotBasis l) = rotBasis l := by
  rw [rotBasis_apply]
  ext k
  fin_cases l <;> fin_cases k <;> simp [conjMap_apply, rotVec, Complex.conj_ofReal]

/-- In the rotated basis, `Z_{0,3}` of the weights `(1, 2)` has a nonzero off-diagonal
coefficient at `(0, 0, 1)`: `(1 - 2)/(2√2)`. -/
theorem coeff_rotBasis_pants_ne :
    coeff rotBasis (loopTwo w12 0 3) ![0, 0, 1] ≠ 0 := by
  rw [coeff_loopTwo _ conjMap_rotBasis]
  simp only [rotBasis_apply]
  have h : (rc : ℂ) ≠ 0 := by
    rw [rc]
    push_cast
    exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne')
  simp [Fin.sum_univ_two, Fin.prod_univ_three, amp, rotVec, w12]
  norm_num
  intro h'
  exact h (pow_eq_zero_iff three_ne_zero |>.1 (by linear_combination -h'))

end Canon.Models.UnitaryTwoLabel
