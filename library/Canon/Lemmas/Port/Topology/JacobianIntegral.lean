import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-!
# The integral of a Jacobian determinant depends only on the map near infinity

For a `C²` map `F` of `ι → ℝ` and a compactly supported `C²` map `H`, the integral of
`det D(F + H) - det DF` vanishes. The determinant is linear in each component; in each term one
integration by parts leaves second derivatives, which cancel in pairs under transpositions.
-/

noncomputable section

open MeasureTheory Finset Function

namespace Port

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Jacobian matrix of a family of real functions: the rows are the gradients. -/
def gradientMatrix (f : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  fun i k ↦ fderiv ℝ (f i) x (Pi.single k 1)

/-- The Jacobian is the determinant of the matrix of gradients. -/
lemma det_fderiv_eq_det_gradientMatrix {F : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ F x) :
    (fderiv ℝ F x).det = (gradientMatrix (fun i y ↦ F y i) x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1
  ext i k
  simp only [LinearMap.toMatrix'_apply, gradientMatrix, ContinuousLinearMap.coe_coe]
  rw [fderiv_apply hF i]
  simp

variable {f : ι → (ι → ℝ) → ℝ}

/-- The determinant of the matrix of gradients of twice differentiable functions is continuous. -/
lemma continuous_det_gradientMatrix (hf : ∀ i, ContDiff ℝ 2 (f i)) :
    Continuous fun x ↦ (gradientMatrix f x).det := by
  refine Continuous.matrix_det ?_
  exact continuous_matrix fun i k ↦ ((hf i).continuous_fderiv (by simp)).clm_apply continuous_const

/-- If one of the functions has compact support, the Jacobian determinant has integral zero. -/
theorem integral_det_gradientMatrix_eq_zero (hf : ∀ i, ContDiff ℝ 2 (f i)) (i₀ : ι)
    (h : HasCompactSupport (f i₀)) :
    ∫ x : ι → ℝ, (gradientMatrix f x).det = 0 := by
  set e : ι → ι → ℝ := fun k ↦ Pi.single k 1 with he
  set s := (univ : Finset ι).erase i₀ with hs
  let d : ι → ι → (ι → ℝ) → ℝ := fun i k x ↦ fderiv ℝ (f i) x (e k)
  let P : Equiv.Perm ι → (ι → ℝ) → ℝ := fun σ x ↦ ∏ i ∈ s, d i (σ i) x
  let b : Equiv.Perm ι → ι → (ι → ℝ) → ℝ := fun σ j x ↦
    (∏ i ∈ s.erase j, d i (σ i) x) * fderiv ℝ (fderiv ℝ (f j)) x (e (σ i₀)) (e (σ j))
  have hd : ∀ i k, ContDiff ℝ 1 (d i k) := fun i k ↦
    ((hf i).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hP : ∀ σ, ContDiff ℝ 1 (P σ) := fun σ ↦ contDiff_prod fun i _ ↦ hd i (σ i)
  have hPder : ∀ σ x, fderiv ℝ (P σ) x (e (σ i₀)) = ∑ j ∈ s, b σ j x := by
    intro σ x
    have := fderiv_finsetProd (u := s) (g := fun i ↦ d i (σ i))
      (fun i _ ↦ ((hd i (σ i)).differentiable (by simp)).differentiableAt (x := x))
    simp only [P]
    rw [this, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [d]
    rw [fderiv_clm_apply]
    · simp
    · exact (((hf j).fderiv_right (m := 1) (by norm_num)).differentiable (by simp)).differentiableAt
    · exact differentiableAt_const _
  have hsym : ∀ σ j x, j ∈ s → b (σ * Equiv.swap i₀ j) j x = b σ j x := by
    intro σ j x hj
    have hne : j ≠ i₀ := (mem_erase.1 hj).1
    simp only [b, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [mem_erase, hs] at hi
      rw [Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]
    · exact ((hf j).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hcancel : ∀ x, ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ j ∈ s, b σ j x = 0 := by
    intro x
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : i₀ ≠ j := ((mem_erase.1 hj).1).symm
    have := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i₀ j))
      (fun σ : Equiv.Perm ι ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * b σ j x)
    simp only [Equiv.coe_mulRight, map_mul, hsym _ j x hj, Equiv.Perm.sign_swap hne] at this
    simp only [mul_neg_one, Units.val_neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at this
    linarith
  have hcs : ∀ {g : (ι → ℝ) → ℝ}, Continuous g →
      (∀ k, Integrable fun x ↦ fderiv ℝ (f i₀) x (e k) * g x) ∧
        Integrable fun x ↦ f i₀ x * g x := by
    intro g hg
    refine ⟨fun k ↦ ?_, ?_⟩
    · exact Continuous.integrable_of_hasCompactSupport
        ((hd i₀ k).continuous.mul hg) ((h.fderiv_apply ℝ (e k)).mul_right)
    · exact Continuous.integrable_of_hasCompactSupport
        ((hf i₀).continuous.mul hg) h.mul_right
  have hPc : ∀ σ k, Continuous fun x ↦ fderiv ℝ (P σ) x (e k) := fun σ k ↦
    ((hP σ).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdet : ∀ x, (gradientMatrix f x).det = ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (fderiv ℝ (f i₀) x (e (σ i₀)) * P σ x) := by
    intro x
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase univ _ (mem_univ i₀)]
    rfl
  have hibp : ∀ σ, ∫ x, fderiv ℝ (f i₀) x (e (σ i₀)) * P σ x =
      - ∫ x, f i₀ x * ∑ j ∈ s, b σ j x := by
    intro σ
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e (σ i₀))
      ((hcs (hP σ).continuous).1 (σ i₀)) ((hcs (hPc σ (σ i₀))).2) ((hcs (hP σ).continuous).2)
      (fun x _ ↦ ((hf i₀).differentiable (by simp)).differentiableAt)
      (fun x _ ↦ ((hP σ).differentiable (by simp)).differentiableAt)
    simp only [hPder] at this
    rw [this, neg_neg]
  simp only [hdet]
  rw [integral_finsetSum _ fun σ _ ↦ ((hcs (hP σ).continuous).1 (σ i₀)).const_mul _]
  simp only [integral_const_mul, hibp, mul_neg, Finset.sum_neg_distrib]
  rw [neg_eq_zero]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum]
  · simp only [mul_left_comm _ (f i₀ _), ← Finset.mul_sum, hcancel, mul_zero, integral_zero]
  · intro σ _
    refine Integrable.const_mul ((hcs (g := fun x ↦ ∑ j ∈ s, b σ j x) ?_).2) _
    simpa only [← hPder] using hPc σ (σ i₀)

/-- A compactly supported perturbation leaves the integral of the Jacobian determinant unchanged. -/
theorem integral_det_fderiv_add_sub_eq_zero {F H : (ι → ℝ) → ι → ℝ} (hF : ContDiff ℝ 2 F)
    (hH : ContDiff ℝ 2 H) (hc : HasCompactSupport H) :
    ∫ x, ((fderiv ℝ (F + H) x).det - (fderiv ℝ F x).det) = 0 := by
  let g : Finset ι → ι → (ι → ℝ) → ℝ := fun t i y ↦ F y i + (if i ∈ t then H y i else 0)
  have hg : ∀ t i, ContDiff ℝ 2 (g t i) := by
    intro t i
    by_cases hi : i ∈ t <;> simp only [g, hi, if_true, if_false]
    · exact (contDiff_pi.1 hF i).add (contDiff_pi.1 hH i)
    · simpa using contDiff_pi.1 hF i
  have key : ∀ t, Integrable (fun x ↦ (gradientMatrix (g t) x).det - (gradientMatrix (g ∅) x).det)
      ∧ ∫ x, ((gradientMatrix (g t) x).det - (gradientMatrix (g ∅) x).det) = 0 := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      let k : ι → (ι → ℝ) → ℝ := Function.update (g t) a fun y ↦ H y a
      have hk : ∀ i, ContDiff ℝ 2 (k i) := by
        intro i
        by_cases hi : i = a
        · subst hi; simpa [k] using contDiff_pi.1 hH i
        · simpa [k, hi] using hg t i
      have hka : HasCompactSupport (k a) := by
        simpa [k, Function.comp_def] using hc.comp_left (g := fun v : ι → ℝ ↦ v a) rfl
      have hga : g (insert a t) a = g t a + k a := by
        ext y; simp [g, ha, k]
      have hrow : ∀ x, gradientMatrix (g (insert a t)) x =
          (gradientMatrix (g t) x).updateRow a
            (gradientMatrix (g t) x a + gradientMatrix k x a) := by
        intro x
        ext i j
        by_cases hi : i = a
        · subst hi
          simp only [Matrix.updateRow_self, Pi.add_apply, gradientMatrix, hga]
          rw [fderiv_add ((hg t i).differentiable (by simp)).differentiableAt
            ((hk i).differentiable (by simp)).differentiableAt]
          simp
        · simp [gradientMatrix, g, hi, Finset.mem_insert]
      have hkrow : ∀ x, gradientMatrix k x =
          (gradientMatrix (g t) x).updateRow a (gradientMatrix k x a) := by
        intro x
        ext i j
        by_cases hi : i = a
        · subst hi; simp
        · simp [gradientMatrix, k, hi]
      have hdet : ∀ x, (gradientMatrix (g (insert a t)) x).det - (gradientMatrix (g ∅) x).det =
          ((gradientMatrix (g t) x).det - (gradientMatrix (g ∅) x).det)
            + (gradientMatrix k x).det := by
        intro x
        rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, ← hkrow]
        ring
      have hint : Integrable fun x ↦ (gradientMatrix k x).det := by
        refine (continuous_det_gradientMatrix hk).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hka fun x hx ↦ ?_)
        refine Matrix.det_eq_zero_of_row_eq_zero a fun j ↦ ?_
        simp [gradientMatrix, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
      simp only [hdet]
      refine ⟨ih.1.add hint, ?_⟩
      rw [integral_add ih.1 hint, ih.2, integral_det_gradientMatrix_eq_zero hk a hka, add_zero]
  refine Eq.trans (integral_congr_ae (.of_forall fun x ↦ ?_)) (key univ).2
  have h₁ := det_fderiv_eq_det_gradientMatrix (F := F + H)
    ((hF.add hH).differentiable (by simp)).differentiableAt (x := x)
  have h₂ := det_fderiv_eq_det_gradientMatrix (hF.differentiable (by simp)).differentiableAt (x := x)
  simp only [h₁, h₂]
  simp [g]

end Port
