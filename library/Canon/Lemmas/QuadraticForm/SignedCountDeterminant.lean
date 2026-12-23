import Canon.Lemmas.QuadraticForm.SignedCount
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# The form modulo `2` of an integer matrix with odd determinant

A square integer matrix `S` has the quadratic form `x ↦ xᵀ S x` over `ZMod 2`, which is
`Matrix.toQuadraticForm'` of the reduction of `S` modulo `2`. This file computes the signed count
of that form, the number of its zeros minus the number of its ones, when `det (S + Sᵀ)` is odd:

* `signedCount_toQuadraticForm'_of_odd_det`: the signed count is
  `χ₈ (det (S + Sᵀ)) * 2 ^ (n / 2)` for a matrix with `n` rows, where `χ₈` is `1` at the classes
  `± 1` modulo `8` and `-1` at the classes `± 3`.

So the form takes the value `0` more often than the value `1` exactly when `det (S + Sᵀ)` is
`± 1` modulo `8`. The proof is by induction on the number of rows. The form depends only on
`S + Sᵀ` (`toQuadraticForm'_map_intCast_congr`), and its signed count does not change under
`S ↦ Pᵀ S P` with `det P` odd (`signedCount_toQuadraticForm'_transpose_mul_mul`). Some entry of
`S + Sᵀ` off the diagonal is odd; a change of variables with odd determinant clears the rest of
its two rows and columns in `S + Sᵀ`, and the signed count is multiplicative on block sums
(`signedCount_toQuadraticForm'_fromBlocks`). The block with two rows is computed directly
(`signedCount_toQuadraticForm'_fin_two`).
-/

open Matrix

namespace QuadraticForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The form of a matrix over `ZMod 2` as a dot product. -/
theorem toQuadraticForm'_eq_dotProduct (M : Matrix ι ι (ZMod 2)) (x : ι → ZMod 2) :
    Matrix.toQuadraticForm' M x = x ⬝ᵥ M *ᵥ x := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- The value on a vector `x` of the form modulo `2` of an integer matrix `S`. -/
theorem toQuadraticForm'_map_intCast_apply (S : Matrix ι ι ℤ) (x : ι → ZMod 2) :
    Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) x =
      ∑ i, ∑ j, x i * (S i j : ZMod 2) * x j := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.map_apply, smul_eq_mul]
  ring

/-- The form modulo `2` of an integer matrix `S` on the reduction of an integer vector `y` is the
reduction of `yᵀ S y`. -/
theorem toQuadraticForm'_map_intCast_apply_intCast (S : Matrix ι ι ℤ) (y : ι → ℤ) :
    Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) (fun i => (y i : ZMod 2)) =
      ((y ⬝ᵥ S *ᵥ y : ℤ) : ZMod 2) := by
  rw [toQuadraticForm'_eq_dotProduct]
  have h1 := RingHom.map_dotProduct (Int.castRingHom (ZMod 2)) y (S *ᵥ y)
  have h2 : ⇑(Int.castRingHom (ZMod 2)) ∘ (S *ᵥ y) =
      S.map (Int.cast : ℤ → ZMod 2) *ᵥ fun i => (y i : ZMod 2) :=
    funext fun i => RingHom.map_mulVec (Int.castRingHom (ZMod 2)) S y i
  rw [h2] at h1
  exact h1.symm

/-- The form modulo `2` of an integer matrix `S` depends only on `S + Sᵀ`. -/
theorem toQuadraticForm'_map_intCast_congr {S T : Matrix ι ι ℤ} (h : S + Sᵀ = T + Tᵀ) :
    Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) =
      Matrix.toQuadraticForm' (T.map (Int.cast : ℤ → ZMod 2)) := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y : ι → ℤ, x = fun i => (y i : ZMod 2) :=
    ⟨fun i => ((x i).val : ℤ), by funext i; simp⟩
  have h2 : ∀ R : Matrix ι ι ℤ, y ⬝ᵥ (R + Rᵀ) *ᵥ y = 2 * (y ⬝ᵥ R *ᵥ y) := by
    intro R
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_mulVec y Rᵀ, Matrix.vecMul_transpose,
      dotProduct_comm (R *ᵥ y) y]
    ring
  rw [toQuadraticForm'_map_intCast_apply_intCast, toQuadraticForm'_map_intCast_apply_intCast]
  congr 1
  have hS := h2 S
  have hT := h2 T
  rw [h] at hS
  omega

/-- The reduction modulo `2` of an integer matrix with odd determinant is invertible. -/
theorem isUnit_map_intCast_of_odd_det {P : Matrix ι ι ℤ} (hP : Odd P.det) :
    IsUnit (P.map (Int.cast : ℤ → ZMod 2)) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h := (Int.castRingHom (ZMod 2)).map_det P
  have h1 : (P.map (Int.cast : ℤ → ZMod 2)).det = 1 := by
    rw [← ZMod.intCast_eq_one_iff_odd.2 hP]
    exact h.symm
  rw [h1]
  exact isUnit_one

/-- A change of variables with odd determinant does not change the signed count of the form
modulo `2` of an integer matrix. -/
theorem signedCount_toQuadraticForm'_transpose_mul_mul (S P : Matrix ι ι ℤ) (hP : Odd P.det) :
    signedCount (Matrix.toQuadraticForm' ((Pᵀ * S * P).map (Int.cast : ℤ → ZMod 2))) =
      signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) := by
  have hP' := isUnit_map_intCast_of_odd_det hP
  have hb : Function.Bijective fun v : ι → ZMod 2 => P.map (Int.cast : ℤ → ZMod 2) *ᵥ v :=
    ⟨Matrix.mulVec_injective_iff_isUnit.2 hP', Matrix.mulVec_surjective_iff_isUnit.2 hP'⟩
  refine signedCount_congr _ _ (Equiv.ofBijective _ hb) fun v => ?_
  have hmap : (Pᵀ * S * P).map (Int.cast : ℤ → ZMod 2) =
      (P.map (Int.cast : ℤ → ZMod 2))ᵀ * S.map (Int.cast : ℤ → ZMod 2) *
        P.map (Int.cast : ℤ → ZMod 2) := by
    have h := Matrix.map_mul (L := Pᵀ * S) (M := P) (f := Int.castRingHom (ZMod 2))
    have h2 := Matrix.map_mul (L := Pᵀ) (M := S) (f := Int.castRingHom (ZMod 2))
    rw [h2] at h
    exact h
  show Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))
    (P.map (Int.cast : ℤ → ZMod 2) *ᵥ v) = _
  rw [toQuadraticForm'_eq_dotProduct, toQuadraticForm'_eq_dotProduct, hmap,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
    Matrix.vecMul_transpose]

/-- Relabelling the indices does not change the signed count. -/
theorem signedCount_toQuadraticForm'_reindex (S : Matrix ι ι ℤ) (e : ι ≃ κ) :
    signedCount (Matrix.toQuadraticForm' ((S.reindex e e).map (Int.cast : ℤ → ZMod 2))) =
      signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) := by
  refine (signedCount_congr _ _ (Equiv.arrowCongr e (Equiv.refl (ZMod 2))) fun v => ?_).symm
  rw [toQuadraticForm'_map_intCast_apply, toQuadraticForm'_map_intCast_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Equiv.arrowCongr]

/-- The signed count of a block sum is the product of the signed counts of the blocks. -/
theorem signedCount_toQuadraticForm'_fromBlocks (S : Matrix ι ι ℤ) (T : Matrix κ κ ℤ) :
    signedCount (Matrix.toQuadraticForm'
        ((Matrix.fromBlocks S 0 0 T).map (Int.cast : ℤ → ZMod 2))) =
      signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) *
        signedCount (Matrix.toQuadraticForm' (T.map (Int.cast : ℤ → ZMod 2))) := by
  rw [← signedCount_prod]
  refine signedCount_congr _ _ (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)) fun v => ?_
  rw [QuadraticMap.prod_apply, toQuadraticForm'_map_intCast_apply,
    toQuadraticForm'_map_intCast_apply, toQuadraticForm'_map_intCast_apply]
  simp [Fintype.sum_sum_type, Equiv.sumArrowEquivProdArrow]

/-- The signed count of the form of a matrix without rows is `1`. -/
theorem signedCount_toQuadraticForm'_of_isEmpty [IsEmpty ι] (S : Matrix ι ι ℤ) :
    signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) = 1 := by
  have h : ∀ v : ι → ZMod 2,
      zmodTwoSign (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) v) = 1 := fun v => by
    rw [Subsingleton.elim v 0, map_zero, zmodTwoSign_zero]
  rw [signedCount, Fintype.sum_unique, h]

/-- The signed count of the form `a x² + (b + c) x y + d y²` over `ZMod 2` with `b + c = 1`. -/
theorem signedCount_toQuadraticForm'_fin_two_zmod (a b c d : ZMod 2) (h : b + c = 1) :
    signedCount (Matrix.toQuadraticForm' !![a, b; c, d]) = 2 * zmodTwoSign (a * d) := by
  revert a b c d
  decide

/-- The character `χ₈` at `4 a c - b ²` for odd `b` is the sign of `a c` modulo `2`. -/
theorem χ₈_four_mul_sub_sq (a b c : ZMod 8)
    (hb : ZMod.castHom (show 2 ∣ 8 by norm_num) (ZMod 2) b = 1) :
    ZMod.χ₈ ((a + a) * (c + c) - b * b) =
      zmodTwoSign (ZMod.castHom (show 2 ∣ 8 by norm_num) (ZMod 2) a *
        ZMod.castHom (show 2 ∣ 8 by norm_num) (ZMod 2) c) := by
  revert a b c
  decide

/-- The character `χ₈` has square `1` at the odd classes. -/
theorem χ₈_mul_self_of_odd (u : ZMod 8)
    (hu : ZMod.castHom (show 2 ∣ 8 by norm_num) (ZMod 2) u = 1) :
    ZMod.χ₈ u * ZMod.χ₈ u = 1 := by
  revert u
  decide

/-- The reduction modulo `2` of the reduction modulo `8` of an integer. -/
theorem castHom_intCast_zmod_eight (z : ℤ) :
    ZMod.castHom (show 2 ∣ 8 by norm_num) (ZMod 2) (z : ZMod 8) = (z : ZMod 2) :=
  map_intCast _ z

/-- The determinant of `S + Sᵀ` for a matrix `S` with two rows. -/
theorem det_add_transpose_fin_two (S : Matrix (Fin 2) (Fin 2) ℤ) :
    (S + Sᵀ).det = (S 0 0 + S 0 0) * (S 1 1 + S 1 1) - (S 0 1 + S 1 0) * (S 0 1 + S 1 0) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.transpose_apply]
  ring

/-- The signed count of the form modulo `2` of an integer matrix `S` with two rows such that
`S 0 1 + S 1 0` is odd. -/
theorem signedCount_toQuadraticForm'_fin_two (S : Matrix (Fin 2) (Fin 2) ℤ)
    (h : Odd (S 0 1 + S 1 0)) :
    signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) =
      ZMod.χ₈ (((S + Sᵀ).det : ℤ) : ZMod 8) * 2 := by
  have hS : S.map (Int.cast : ℤ → ZMod 2) =
      !![(S 0 0 : ZMod 2), (S 0 1 : ZMod 2); (S 1 0 : ZMod 2), (S 1 1 : ZMod 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h01 : ((S 0 1 : ℤ) : ZMod 2) + ((S 1 0 : ℤ) : ZMod 2) = 1 := by
    rw [← Int.cast_add]
    exact ZMod.intCast_eq_one_iff_odd.2 h
  rw [hS, signedCount_toQuadraticForm'_fin_two_zmod _ _ _ _ h01, det_add_transpose_fin_two]
  have h8 := χ₈_four_mul_sub_sq (S 0 0 : ZMod 8) ((S 0 1 + S 1 0 : ℤ) : ZMod 8) (S 1 1 : ZMod 8)
    (by rw [castHom_intCast_zmod_eight]; exact ZMod.intCast_eq_one_iff_odd.2 h)
  rw [castHom_intCast_zmod_eight, castHom_intCast_zmod_eight] at h8
  rw [← h8]
  push_cast
  ring

omit [Fintype ι] in
/-- Two distinct indices can be split off an index type. -/
theorem exists_equiv_fin_two_sum {i j : ι} (hij : i ≠ j) :
    ∃ e : ι ≃ Fin 2 ⊕ {k : ι // k ≠ i ∧ k ≠ j},
      e.symm (Sum.inl 0) = i ∧ e.symm (Sum.inl 1) = j := by
  refine ⟨{ toFun := fun k => if hi : k = i then Sum.inl 0 else
              if hj : k = j then Sum.inl 1 else Sum.inr ⟨k, hi, hj⟩
            invFun := Sum.elim ![i, j] Subtype.val
            left_inv := ?_
            right_inv := ?_ }, rfl, rfl⟩
  · intro k
    by_cases hi : k = i
    · simp [hi]
    · by_cases hj : k = j
      · simp [hj, hij.symm]
      · simp [hi, hj]
  · rintro (a | ⟨k, hi, hj⟩)
    · fin_cases a
      · simp
      · simp [hij.symm]
    · simp [hi, hj]

/-- The step of the induction: a matrix `S` indexed by `Fin 2 ⊕ κ` whose first two rows have
`S 0 1 + S 1 0` odd is, after a change of variables with odd determinant, a block sum up to a
matrix that does not change `S + Sᵀ`. -/
theorem signedCount_toQuadraticForm'_sum_two (S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℤ)
    (h01 : Odd (S (Sum.inl 0) (Sum.inl 1) + S (Sum.inl 1) (Sum.inl 0)))
    (hdet : Odd (S + Sᵀ).det)
    (ih : ∀ E : Matrix κ κ ℤ, Odd (E + Eᵀ).det →
      signedCount (Matrix.toQuadraticForm' (E.map (Int.cast : ℤ → ZMod 2))) =
        ZMod.χ₈ (((E + Eᵀ).det : ℤ) : ZMod 8) * 2 ^ (Fintype.card κ / 2)) :
    signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) =
      ZMod.χ₈ (((S + Sᵀ).det : ℤ) : ZMod 8) * 2 ^ (Fintype.card κ / 2 + 1) := by
  set S₁₁ : Matrix (Fin 2) (Fin 2) ℤ := S.toBlocks₁₁ with hS₁₁
  set A : Matrix (Fin 2) (Fin 2) ℤ := S₁₁ + S₁₁ᵀ with hA
  set C : Matrix (Fin 2) κ ℤ := S.toBlocks₁₂ + S.toBlocks₂₁ᵀ with hC
  set D : Matrix κ κ ℤ := S.toBlocks₂₂ + S.toBlocks₂₂ᵀ with hD
  set d : ℤ := A.det with hd
  have hB : S + Sᵀ = Matrix.fromBlocks A C Cᵀ D := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_add, hC, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm S.toBlocks₁₂ᵀ]
  have hAsymm : Aᵀ = A := by
    rw [hA, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have h01' : Odd (S₁₁ 0 1 + S₁₁ 1 0) := h01
  have hdodd : Odd d := by
    rw [hd, hA, det_add_transpose_fin_two]
    obtain ⟨k, hk⟩ := h01'
    rw [hk]
    exact ⟨(S₁₁ 0 0) * (S₁₁ 1 1) * 2 - 2 * k * k - 2 * k - 1, by ring⟩
  set Y : Matrix (Fin 2) κ ℤ := -(A.adjugate * C) with hY
  set P : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℤ :=
    Matrix.fromBlocks 1 Y 0 (d • (1 : Matrix κ κ ℤ)) with hP
  have hPodd : Odd P.det := by
    rw [hP, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_smul,
      Matrix.det_one, mul_one]
    exact hdodd.pow
  have hAY : A * Y + C * (d • (1 : Matrix κ κ ℤ)) = 0 := by
    rw [hY, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_adjugate, ← hd, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, neg_add_cancel]
  have hYA : Yᵀ * A + (d • (1 : Matrix κ κ ℤ)) * Cᵀ = 0 := by
    have h := congrArg Matrix.transpose hAY
    rwa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hAsymm,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero] at h
  obtain ⟨D', hD'⟩ : ∃ D' : Matrix κ κ ℤ,
      Pᵀ * (S + Sᵀ) * P = Matrix.fromBlocks A 0 0 D' := by
    refine ⟨(Yᵀ * C + (d • (1 : Matrix κ κ ℤ)) * D) * (d • (1 : Matrix κ κ ℤ)), ?_⟩
    rw [hB, hP, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_smul,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, hAY,
      hYA]
  set S₂ : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℤ := Pᵀ * S * P with hS₂
  have hS₂sum : S₂ + S₂ᵀ = Matrix.fromBlocks A 0 0 D' := by
    rw [← hD', hS₂, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Pᵀ Sᵀ P]
  set E : Matrix κ κ ℤ := S₂.toBlocks₂₂ with hE
  have hEsum : E + Eᵀ = D' := by
    have h := congrArg Matrix.toBlocks₂₂ hS₂sum
    rw [Matrix.toBlocks_fromBlocks₂₂] at h
    rw [← h]
    rfl
  have hT : S₂ + S₂ᵀ = Matrix.fromBlocks S₁₁ 0 0 E + (Matrix.fromBlocks S₁₁ 0 0 E)ᵀ := by
    rw [hS₂sum, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add, Matrix.transpose_zero,
      Matrix.transpose_zero, add_zero, add_zero, hEsum]
  have hdetrel : d * (E + Eᵀ).det = P.det * (S + Sᵀ).det * P.det := by
    have h1 : (Matrix.fromBlocks A 0 0 D').det = d * (E + Eᵀ).det := by
      rw [Matrix.det_fromBlocks_zero₂₁, hEsum]
    have h := congrArg Matrix.det hD'
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h1] at h
    exact h.symm
  have hEodd : Odd (E + Eᵀ).det := by
    have h : Odd (d * (E + Eᵀ).det) := by
      rw [hdetrel]
      exact (hPodd.mul hdet).mul hPodd
    exact (Int.odd_mul.1 h).2
  have hχ : ZMod.χ₈ ((d : ℤ) : ZMod 8) * ZMod.χ₈ (((E + Eᵀ).det : ℤ) : ZMod 8) =
      ZMod.χ₈ (((S + Sᵀ).det : ℤ) : ZMod 8) := by
    rw [← map_mul, ← Int.cast_mul, hdetrel, Int.cast_mul, Int.cast_mul, map_mul, map_mul,
      mul_comm (ZMod.χ₈ ((P.det : ℤ) : ZMod 8)), mul_assoc,
      χ₈_mul_self_of_odd _ (by
        rw [castHom_intCast_zmod_eight]; exact ZMod.intCast_eq_one_iff_odd.2 hPodd), mul_one]
  rw [← signedCount_toQuadraticForm'_transpose_mul_mul S P hPodd, ← hS₂,
    toQuadraticForm'_map_intCast_congr hT, signedCount_toQuadraticForm'_fromBlocks,
    signedCount_toQuadraticForm'_fin_two S₁₁ h01', ih E hEodd, ← hA, ← hd, ← hχ, pow_succ]
  ring

/-- **Theorem** (the signed count and the determinant). For a square integer matrix `S` such that
`det (S + Sᵀ)` is odd, the form `x ↦ xᵀ S x` modulo `2` takes the value `0` more often than the
value `1` exactly when `det (S + Sᵀ)` is `± 1` modulo `8`: the number of its zeros minus the number
of its ones is `χ₈ (det (S + Sᵀ)) * 2 ^ (n / 2)`, where `n` is the number of rows. -/
theorem signedCount_toQuadraticForm'_of_odd_det (S : Matrix ι ι ℤ) (h : Odd (S + Sᵀ).det) :
    signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) =
      ZMod.χ₈ (((S + Sᵀ).det : ℤ) : ZMod 8) * 2 ^ (Fintype.card ι / 2) := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    rcases isEmpty_or_nonempty ι with hι | hι
    · have h0 : n = 0 := by rw [← hn]; exact Fintype.card_eq_zero
      rw [signedCount_toQuadraticForm'_of_isEmpty, Matrix.det_isEmpty, h0]
      simp
    · obtain ⟨i, j, hij⟩ : ∃ i j, Odd ((S + Sᵀ) i j) := by
        by_contra hcon
        have h0 : (S + Sᵀ).map (Int.cast : ℤ → ZMod 2) = 0 := by
          ext a b
          rw [Matrix.map_apply, Matrix.zero_apply]
          exact ZMod.intCast_eq_zero_iff_even.2
            (Int.not_odd_iff_even.1 fun hab => hcon ⟨a, b, hab⟩)
        have h1 := (Int.castRingHom (ZMod 2)).map_det (S + Sᵀ)
        have h2 : (((S + Sᵀ).det : ℤ) : ZMod 2) = 0 := by
          refine h1.trans ?_
          show ((S + Sᵀ).map (Int.cast : ℤ → ZMod 2)).det = 0
          rw [h0, Matrix.det_zero]
        rw [ZMod.intCast_eq_one_iff_odd.2 h] at h2
        exact one_ne_zero h2
      have hne : i ≠ j := by
        rintro rfl
        rw [Matrix.add_apply, Matrix.transpose_apply] at hij
        exact Int.not_odd_iff_even.2 ⟨S i i, rfl⟩ hij
      obtain ⟨e, he0, he1⟩ := exists_equiv_fin_two_sum hne
      have hcard : Fintype.card ι = Fintype.card {k : ι // k ≠ i ∧ k ≠ j} + 2 := by
        rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, add_comm]
      have hsum : S.reindex e e + (S.reindex e e)ᵀ = (S + Sᵀ).reindex e e := rfl
      have key := signedCount_toQuadraticForm'_sum_two (S.reindex e e)
        (by
          show Odd (S (e.symm (Sum.inl 0)) (e.symm (Sum.inl 1)) +
            S (e.symm (Sum.inl 1)) (e.symm (Sum.inl 0)))
          rw [he0, he1]
          exact hij)
        (by rw [hsum, Matrix.det_reindex_self]; exact h)
        (fun E hE => ih _ (by omega) E hE rfl)
      rw [signedCount_toQuadraticForm'_reindex, hsum, Matrix.det_reindex_self] at key
      rw [key]
      congr 2
      omega

end QuadraticForm
