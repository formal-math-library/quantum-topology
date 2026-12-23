/-
The triple index of two graphs and the real subspace.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Cayley
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.Lemmas.LinearAlgebra.WallTripleIndexCocycle
import Canon.Lemmas.Goeritz.Signature
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The triple index of two graphs

On `ℂⁿ` with the form `Im (v̄ · w)` the real span of the rows of `S + i` is Lagrangian for
symmetric `S`.  If `a - b = Oᵀ d O` with `O` orthogonal and `d` diagonal, Wall's index of the
graphs of `a`, `b` and of `ℝⁿ` is minus the sum of the signs of the entries of `d`.
-/

noncomputable section

open Complex QuadraticMap
open scoped Matrix

namespace FarTopology.ConformalBlocks.FrameCocycle

variable {n : ℕ}

/-- The alternating form `Im (v̄ · w)` on `ℂⁿ`. -/
def imForm (n : ℕ) : LinearMap.BilinForm ℝ (Fin n → ℂ) :=
  LinearMap.mk₂ ℝ (fun v w => (star v ⬝ᵥ w).im)
    (fun v v' w => by rw [star_add, add_dotProduct, Complex.add_im])
    (fun c v w => by
      rw [star_smul, smul_dotProduct, star_trivial, Complex.smul_im, smul_eq_mul])
    (fun v w w' => by rw [dotProduct_add, Complex.add_im])
    (fun c v w => by rw [dotProduct_smul, Complex.smul_im, smul_eq_mul])

/-- The form `Im (v̄ · w)` is alternating. -/
theorem isAlt_imForm : (imForm n).IsAlt := by
  intro v
  show (star v ⬝ᵥ v).im = 0
  have h : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (Matrix.star_dotProduct v v).symm
  exact Complex.conj_eq_iff_im.1 h

/-- The combination of the rows of `P` with real coefficients. -/
def frameMap (P : Matrix (Fin n) (Fin n) ℂ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
  (P.vecMulLinear.restrictScalars ℝ) ∘ₗ
    LinearMap.pi fun k => Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj k

/-- The value of a combination of rows. -/
theorem frameMap_apply (P : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) :
    frameMap P x = (fun k => (x k : ℂ)) ᵥ* P :=
  rfl

/-- The real span of the rows of `P`. -/
def frameSpan (P : Matrix (Fin n) (Fin n) ℂ) : Submodule ℝ (Fin n → ℂ) :=
  LinearMap.range (frameMap P)

/-- The rows of `S + i` combined by `x` are `x S + i x`. -/
theorem frameMap_shift (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    frameMap (shift S) x = fun k => (((x ᵥ* S) k : ℝ) : ℂ) + I * (x k : ℂ) := by
  ext k
  rw [frameMap_apply, shift, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp [Matrix.vecMul, dotProduct, toComplex]

/-- The form on two vectors given by real and imaginary parts. -/
theorem imForm_apply (p q p' q' : Fin n → ℝ) :
    imForm n (fun k => (p k : ℂ) + I * (q k : ℂ)) (fun k => (p' k : ℂ) + I * (q' k : ℂ)) =
      p ⬝ᵥ q' - q ⬝ᵥ p' := by
  show (star (fun k => (p k : ℂ) + I * (q k : ℂ)) ⬝ᵥ fun k => (p' k : ℂ) + I * (q' k : ℂ)).im = _
  simp only [dotProduct, Complex.im_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp; ring

/-- A vector of `ℂⁿ` by its real and imaginary parts. -/
theorem re_add_I_mul_im (v : Fin n → ℂ) :
    v = fun k => ((v k).re : ℂ) + I * ((v k).im : ℂ) := by
  ext k
  rw [mul_comm, Complex.re_add_im]

/-- Transposing the vector with a symmetric matrix does not change the value. -/
theorem vecMul_dotProduct {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (x y : Fin n → ℝ) :
    (x ᵥ* S) ⬝ᵥ y = x ⬝ᵥ (y ᵥ* S) := by
  rw [← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose S y, hS.eq]

/-- The graph of a symmetric matrix consists of the vectors orthogonal to it. -/
theorem mem_frameSpan_shift_iff {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (v : Fin n → ℂ) :
    v ∈ frameSpan (shift S) ↔ ∀ w ∈ frameSpan (shift S), imForm n v w = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ w ⟨y, rfl⟩
    rw [frameMap_shift, frameMap_shift, imForm_apply, vecMul_dotProduct hS, sub_self]
  · intro h
    refine ⟨fun k => (v k).im, ?_⟩
    have e : ∀ x : Fin n → ℝ,
        ((fun k => (v k).re) - (fun k => (v k).im) ᵥ* S) ⬝ᵥ x = 0 := fun x => by
      have h' := h _ ⟨x, rfl⟩
      rw [frameMap_shift, re_add_I_mul_im v, imForm_apply] at h'
      rw [sub_dotProduct, vecMul_dotProduct hS]
      exact h'
    have e' := dotProduct_eq_zero_iff.1 e
    rw [frameMap_shift]
    conv_rhs => rw [re_add_I_mul_im v]
    ext k
    rw [← sub_eq_zero.1 e']

/-- The graph of a symmetric matrix is Lagrangian. -/
theorem isLagrangianB_frameSpan_shift {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    (imForm n).IsLagrangianB (frameSpan (shift S)) :=
  LinearMap.BilinForm.isLagrangian_of_forall_mem_iff (mem_frameSpan_shift_iff hS)

/-- The rows of the identity combined by `x` are `x`. -/
theorem frameMap_one (x : Fin n → ℝ) :
    frameMap 1 x = fun k => (x k : ℂ) + I * ((0 : ℝ) : ℂ) := by
  rw [frameMap_apply, Matrix.vecMul_one]
  simp

/-- The real subspace is Lagrangian. -/
theorem isLagrangianB_frameSpan_one : (imForm n).IsLagrangianB (frameSpan 1) := by
  refine LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun v => ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩ w ⟨y, rfl⟩
    rw [frameMap_one, frameMap_one, imForm_apply]
    simp [dotProduct]
  · refine ⟨fun k => (v k).re, ?_⟩
    have e : ∀ x : Fin n → ℝ, (fun k => (v k).im) ⬝ᵥ x = 0 := fun x => by
      have h' := h _ ⟨x, rfl⟩
      rw [frameMap_one, re_add_I_mul_im v, imForm_apply] at h'
      simpa [dotProduct] using h'
    have e' := dotProduct_eq_zero_iff.1 e
    rw [frameMap_one]
    conv_rhs => rw [re_add_I_mul_im v]
    ext k
    rw [show (v k).im = 0 from congrFun e' k]

/-- A real symmetric matrix is diagonal in an orthonormal basis. -/
theorem exists_orthogonal_diagonal {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.IsSymm) :
    ∃ (O : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧ N = Oᵀ * Matrix.diagonal d * O := by
  have hH : N.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hN
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU := hH.eigenvectorUnitary.2
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hU
  refine ⟨Uᵀ, hH.eigenvalues, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hU
  · rw [Matrix.transpose_transpose]
    exact hU
  · rw [Matrix.transpose_transpose]
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [U]

/-- The difference of the numbers of positive and negative entries is the sum of the signs. -/
theorem ncard_pos_sub_ncard_neg (d : Fin n → ℝ) :
    ({i | 0 < -d i}.ncard : ℤ) - ({i | -d i < 0}.ncard : ℤ) =
      -∑ i, (SignType.sign (d i) : ℤ) := by
  classical
  simp only [neg_pos, neg_lt_zero, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (d i) 0 with h | h | h
  · simp [h, lt_asymm h]
  · simp [h]
  · simp [h, lt_asymm h]

/-- **The triple index of two graphs and the real subspace.** -/
theorem wallTripleIndex_graphs {a b O : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (ha : a.IsSymm) (hO : O * Oᵀ = 1) (hO' : Oᵀ * O = 1)
    (hd : a - b = Oᵀ * Matrix.diagonal d * O)
    (hA : ∀ x ∈ frameSpan (shift a), ∀ y ∈ frameSpan (shift a), imForm n x y = 0)
    (hB : ∀ x ∈ frameSpan (shift b), ∀ y ∈ frameSpan (shift b), imForm n x y = 0)
    (hD : ∀ x ∈ frameSpan (1 : Matrix (Fin n) (Fin n) ℂ),
      ∀ y ∈ frameSpan (1 : Matrix (Fin n) (Fin n) ℂ), imForm n x y = 0) :
    LinearMap.BilinForm.wallTripleIndex (imForm n) hA hB hD =
      -∑ i, (SignType.sign (d i) : ℤ) := by
  have hsum : ∀ x : Fin n → ℝ, frameMap (shift a) x + -frameMap (shift b) x ∈ frameSpan 1 := by
    intro x
    refine ⟨x ᵥ* (a - b), ?_⟩
    rw [frameMap_one, frameMap_shift, frameMap_shift, Matrix.vecMul_sub]
    ext k
    simp [sub_eq_add_neg]
  let h : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) × (Fin n → ℂ) :=
    ((frameMap (shift a)).prod (-frameMap (shift b))) ∘ₗ O.vecMulLinear
  have hmem : ∀ y, h y ∈ LinearMap.BilinForm.wallSolutions (frameSpan (shift a))
      (frameSpan (shift b)) (frameSpan 1) := fun y =>
    LinearMap.BilinForm.mem_wallSolutions.2
      ⟨⟨_, rfl⟩, Submodule.neg_mem _ ⟨_, rfl⟩, hsum _⟩
  let g := LinearMap.BilinForm.wallClass (frameSpan (shift a)) (frameSpan (shift b))
    (frameSpan (1 : Matrix (Fin n) (Fin n) ℂ)) ∘ₗ h.codRestrict _ hmem
  have hg : Function.Surjective g := by
    intro u
    obtain ⟨p, rfl⟩ := LinearMap.BilinForm.wallClass_surjective _ _ _ u
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := LinearMap.BilinForm.mem_wallSolutions.1 p.2
    have hxy : y = -x := by
      ext k
      have e := congrArg Complex.im (congrFun hz k)
      rw [frameMap_one, Pi.add_apply, ← hx, ← hy, frameMap_shift, frameMap_shift] at e
      simp at e
      rw [Pi.neg_apply]
      linarith
    refine ⟨x ᵥ* Oᵀ, ?_⟩
    show LinearMap.BilinForm.wallClass _ _ _ (h.codRestrict _ hmem (x ᵥ* Oᵀ)) = _
    congr 1
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show frameMap (shift a) ((x ᵥ* Oᵀ) ᵥ* O) = _
      rw [Matrix.vecMul_vecMul, hO', Matrix.vecMul_one, hx]
    · show -frameMap (shift b) ((x ᵥ* Oᵀ) ᵥ* O) = _
      rw [Matrix.vecMul_vecMul, hO', Matrix.vecMul_one, ← hy, hxy, map_neg]
  have e : (LinearMap.BilinForm.wallForm (imForm n) hA hB hD).toQuadraticMap.comp g =
      weightedSumSquares ℝ (fun i => -d i) := by
    ext y
    show LinearMap.BilinForm.wallForm (imForm n) hA hB hD (g y) (g y) = _
    simp only [g, LinearMap.comp_apply, LinearMap.BilinForm.wallForm_wallClass]
    show imForm n (frameMap (shift a) (y ᵥ* O)) (-frameMap (shift b) (y ᵥ* O)) = _
    rw [map_neg, frameMap_shift, frameMap_shift, imForm_apply]
    have e1 : ((y ᵥ* O) ᵥ* a) ⬝ᵥ (y ᵥ* O) - (y ᵥ* O) ⬝ᵥ ((y ᵥ* O) ᵥ* b) =
        (y ᵥ* O) ⬝ᵥ ((y ᵥ* O) ᵥ* (a - b)) := by
      rw [Matrix.vecMul_sub, dotProduct_sub, vecMul_dotProduct ha]
    have e2 : (y ᵥ* O) ᵥ* (a - b) = (y ᵥ* Matrix.diagonal d) ᵥ* O := by
      rw [hd, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      congr 1
      rw [← mul_assoc, ← mul_assoc, hO, one_mul]
    rw [e1, e2, ← Matrix.dotProduct_mulVec]
    simp only [weightedSumSquares_apply]
    rw [show O *ᵥ ((y ᵥ* Matrix.diagonal d) ᵥ* O) = y ᵥ* Matrix.diagonal d by
      rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hO, Matrix.vecMul_one]]
    simp [dotProduct, Matrix.vecMul_diagonal, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold LinearMap.BilinForm.wallTripleIndex
  rw [← Goeritz.sigPos_comp_of_surjective _ g hg, ← Goeritz.sigNeg_comp_of_surjective _ g hg, e,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    ncard_pos_sub_ncard_neg]

end FarTopology.ConformalBlocks.FrameCocycle
