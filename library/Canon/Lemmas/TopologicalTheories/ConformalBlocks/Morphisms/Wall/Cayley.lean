/-
The spectrum of the ratio attached to two symmetric matrices.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Argument
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# The spectrum of `R⁻¹ R̄` for a ratio of Lagrangian frames

When the rows of `P` span an isotropic subspace for `Im (v̄ · w)`, that is when `P Pᴴ` is real, the
matrix `P⁻¹ P̄` is unitary.  So for two such matrices the eigenvalues of `R⁻¹ R̄`, `R = Q P⁻¹`, have
norm one, and the multiplicity of `1` is the corank of `Im (Q Pᴴ)`.  Hence the frame argument of
`Q P⁻¹` is continuous along families on which this pairing of the rows is constant.  The rows of
`S + i` for a symmetric `S` are such a frame.
-/

noncomputable section

open Complex Polynomial
open scoped Matrix ComplexOrder

namespace FarTopology.ConformalBlocks.FrameCocycle

variable {n : ℕ}

/-- The eigenvalues of a unitary matrix have norm one. -/
theorem norm_eq_one_of_mem_roots {V : Matrix (Fin n) (Fin n) ℂ} (hV : Vᴴ * V = 1) {z : ℂ}
    (hz : z ∈ V.charpoly.roots) : ‖z‖ = 1 := by
  have hroot : (Matrix.toLin' V).charpoly.IsRoot z := by
    rw [Matrix.charpoly_toLin']; exact isRoot_of_mem_roots hz
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly (Matrix.toLin' V) z).2 hroot).exists_hasEigenvector
  have hvz : V *ᵥ v = z • v := hv.apply_eq_smul
  have h : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  rw [hvz, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  have hne : star v ⬝ᵥ v ≠ 0 := fun e => hv.2 (dotProduct_star_self_eq_zero.1 e)
  have h1 : star z * z = 1 := mul_right_cancel₀ hne (h.trans (one_mul _).symm)
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_one] at h1
  rw [Complex.norm_def, h1, Real.sqrt_one]

/-- For a unitary matrix the algebraic multiplicity of the eigenvalue `1` is the geometric one. -/
theorem rootMultiplicity_one_add_rank {V : Matrix (Fin n) (Fin n) ℂ} (hV : Vᴴ * V = 1) :
    V.charpoly.rootMultiplicity 1 + (V - 1).rank = n := by
  let g : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (V - 1)
  have hg : Matrix.toLin' V - (1 : ℂ) • (1 : Module.End ℂ (Fin n → ℂ)) = g := by
    rw [one_smul]
    show _ = Matrix.toLin' (V - 1)
    rw [map_sub, Matrix.toLin'_one]
    rfl
  have hsq : ∀ x, g (g x) = 0 → g x = 0 := by
    intro x hx
    simp only [g, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec] at hx ⊢
    set w := V *ᵥ x - x
    have hw : V *ᵥ w = w := sub_eq_zero.1 hx
    have h : star w ⬝ᵥ (V *ᵥ x) = star w ⬝ᵥ x := by
      conv_lhs => rw [← hw]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV,
        Matrix.one_mulVec]
    have h0 : star w ⬝ᵥ w = 0 := by
      show star w ⬝ᵥ (V *ᵥ x - x) = 0
      rw [dotProduct_sub, h, sub_self]
    exact dotProduct_star_self_eq_zero.1 h0
  have hpow : ∀ k x, (g ^ k) x = 0 → g x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simp_all
    | succ j ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      exact hsq x (ih (g x) hx)
  have hmax : Module.End.maxGenEigenspace (Matrix.toLin' V) 1 = LinearMap.ker g := by
    ext x
    rw [Module.End.mem_maxGenEigenspace, hg, LinearMap.mem_ker]
    exact ⟨fun ⟨k, hk⟩ => hpow k x hk, fun h => ⟨1, by rwa [pow_one]⟩⟩
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hmax, Matrix.rank,
    show (V - 1).mulVecLin = g from (Matrix.toLin'_apply' _).symm, add_comm,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

/-- A real matrix as a complex one. -/
def toComplex (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix S

/-- The complex periods `S + i` of the graph of `S`. -/
def shift (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  toComplex S + I • 1

/-- The periods over the graph of `b` of the forms normalised on the graph of `a`. -/
def pairRatio (a b : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  shift b * (shift a)⁻¹

/-- A real matrix is its own conjugate. -/
theorem map_conj_toComplex (S : Matrix (Fin n) (Fin n) ℝ) :
    (toComplex S).map (starRingEnd ℂ) = toComplex S := by
  ext i j
  simp [toComplex]

/-- The adjoint of a real symmetric matrix is itself. -/
theorem conjTranspose_toComplex {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    (toComplex S)ᴴ = toComplex S := by
  ext i j
  simp [toComplex, hS.apply i j]

/-- The adjoint of `S + i` is `S - i`. -/
theorem conjTranspose_shift {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    (shift S)ᴴ = toComplex S - I • 1 := by
  rw [shift, Matrix.conjTranspose_add, conjTranspose_toComplex hS, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- For symmetric `S` the matrix `S + i` is invertible. -/
theorem det_shift_ne_zero {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) : (shift S).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h' : star v ⬝ᵥ (toComplex S *ᵥ v) = -(I * (star v ⬝ᵥ v)) := by
    have := congrArg (star v ⬝ᵥ ·) hv
    simp only [shift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_zero, smul_eq_mul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hre : star (star v ⬝ᵥ (toComplex S *ᵥ v)) = star v ⬝ᵥ (toComplex S *ᵥ v) := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, conjTranspose_toComplex hS,
      ← Matrix.dotProduct_mulVec]
  have hself : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (Matrix.star_dotProduct v v).symm
  rw [h', star_neg, star_mul, hself, Complex.star_def, Complex.conj_I] at hre
  have : I * (star v ⬝ᵥ v) = 0 := by linear_combination (1 / 2 : ℂ) * hre
  rcases mul_eq_zero.1 this with h0 | h0
  · exact Complex.I_ne_zero h0
  · exact hv0 (dotProduct_star_self_eq_zero.1 h0)

/-- The rows of `P` span an isotropic subspace for `Im (v̄ · w)`. -/
def HasRealGram (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (P * Pᴴ).map Complex.im = 0

/-- The pairing `Im (Q Pᴴ)` of the rows of two frames. -/
def crossMatrix (P Q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  (Q * Pᴴ).map Complex.im

/-- The conjugate of a product with an adjoint, less that product. -/
theorem map_conj_mul_sub (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Q.map (starRingEnd ℂ) * (P.map (starRingEnd ℂ))ᴴ - Q * Pᴴ =
      ((-2 * I) • (1 : Matrix (Fin n) (Fin n) ℂ)) * toComplex (crossMatrix P Q) := by
  have e : (P.map (starRingEnd ℂ))ᴴ = Pᴴ.map (starRingEnd ℂ) := by
    ext i j
    simp
  rw [e, ← Matrix.map_mul, smul_mul_assoc, one_mul]
  ext i j
  simp only [crossMatrix, toComplex, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
    RingHom.mapMatrix_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
  apply Complex.ext
  · simp
  · simp
    ring

/-- A real Gram matrix is the conjugate one. -/
theorem HasRealGram.map_conj_mul {P : Matrix (Fin n) (Fin n) ℂ} (h : HasRealGram P) :
    P.map (starRingEnd ℂ) * (P.map (starRingEnd ℂ))ᴴ = P * Pᴴ := by
  rw [← sub_eq_zero, map_conj_mul_sub, show crossMatrix P P = 0 from h, toComplex, map_zero,
    mul_zero]

/-- The matrix `P⁻¹ P̄` of an isotropic frame is unitary. -/
theorem HasRealGram.conjRatio_mul_conjTranspose {P : Matrix (Fin n) (Fin n) ℂ}
    (h : HasRealGram P) (hP : P.det ≠ 0) : conjRatio P * (conjRatio P)ᴴ = 1 := by
  have hu : IsUnit (Pᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact hP.isUnit.star
  rw [conjRatio, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
  calc P⁻¹ * P.map (starRingEnd ℂ) * ((P.map (starRingEnd ℂ))ᴴ * (Pᴴ)⁻¹)
      = P⁻¹ * (P.map (starRingEnd ℂ) * (P.map (starRingEnd ℂ))ᴴ) * (Pᴴ)⁻¹ := by noncomm_ring
    _ = (P⁻¹ * P) * (Pᴴ * (Pᴴ)⁻¹) := by rw [h.map_conj_mul]; noncomm_ring
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hP.isUnit, Matrix.mul_nonsing_inv _ hu, one_mul]

/-- The inverse of a conjugate matrix is the conjugate of the inverse. -/
theorem map_conj_inv {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.det ≠ 0) :
    M⁻¹.map (starRingEnd ℂ) = (M.map (starRingEnd ℂ))⁻¹ := by
  symm
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hM.isUnit,
    Matrix.map_one _ (map_zero _) (map_one _)]

variable {P Q : Matrix (Fin n) (Fin n) ℂ}

/-- The spectrum of `R⁻¹ R̄` for `R = Q P⁻¹`. -/
theorem charpoly_conjRatio_ratio (hP : P.det ≠ 0) (gP : HasRealGram P) :
    (conjRatio (Q * P⁻¹)).charpoly = (conjRatio Q * (conjRatio P)ᴴ).charpoly := by
  have hinv : (conjRatio P)ᴴ = (P.map (starRingEnd ℂ))⁻¹ * P := by
    rw [← Matrix.inv_eq_right_inv (gP.conjRatio_mul_conjTranspose hP), conjRatio,
      Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hP.isUnit]
  have e : conjRatio (Q * P⁻¹) = P * (conjRatio Q * (P.map (starRingEnd ℂ))⁻¹) := by
    rw [conjRatio, Matrix.map_mul, map_conj_inv hP, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hP.isUnit, conjRatio]
    noncomm_ring
  rw [e, Matrix.charpoly_mul_comm, hinv, mul_assoc]

/-- The product whose spectrum is that of the ratio of two frames is unitary. -/
theorem ratio_unitary (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) (gP : HasRealGram P)
    (gQ : HasRealGram Q) :
    (conjRatio Q * (conjRatio P)ᴴ)ᴴ * (conjRatio Q * (conjRatio P)ᴴ) = 1 := by
  have h := gQ.conjRatio_mul_conjTranspose hQ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc conjRatio P * (conjRatio Q)ᴴ * (conjRatio Q * (conjRatio P)ᴴ)
      = conjRatio P * ((conjRatio Q)ᴴ * conjRatio Q) * (conjRatio P)ᴴ := by noncomm_ring
    _ = 1 := by rw [mul_eq_one_comm.1 h, mul_one, gP.conjRatio_mul_conjTranspose hP]

/-- For a ratio `R = Q P⁻¹` of isotropic frames the eigenvalues of `R⁻¹ R̄` have norm one. -/
theorem norm_root_ratio (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) (gP : HasRealGram P)
    (gQ : HasRealGram Q) : ∀ z ∈ (conjRatio (Q * P⁻¹)).charpoly.roots, ‖z‖ = 1 := by
  intro z hz
  rw [charpoly_conjRatio_ratio hP gP] at hz
  exact norm_eq_one_of_mem_roots (ratio_unitary hP hQ gP gQ) hz

/-- For a ratio `R = Q P⁻¹` of isotropic frames the multiplicity of `1` is the corank of the
pairing of the rows. -/
theorem rootMultiplicity_ratio (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) (gP : HasRealGram P)
    (gQ : HasRealGram Q) :
    (conjRatio (Q * P⁻¹)).charpoly.rootMultiplicity 1 =
      n - (toComplex (crossMatrix P Q)).rank := by
  have h := rootMultiplicity_one_add_rank (ratio_unitary hP hQ gP gQ)
  rw [← charpoly_conjRatio_ratio hP gP] at h
  have hu : IsUnit (Pᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact hP.isUnit.star
  have e : conjRatio Q * (conjRatio P)ᴴ - 1 =
      Q⁻¹ * (((-2 * I) • (1 : Matrix (Fin n) (Fin n) ℂ)) * toComplex (crossMatrix P Q)) *
        (Pᴴ)⁻¹ := by
    rw [← map_conj_mul_sub, conjRatio, conjRatio, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, mul_sub, sub_mul]
    congr 1
    · noncomm_ring
    · rw [← mul_assoc, Matrix.nonsing_inv_mul _ hQ.isUnit, one_mul, Matrix.mul_nonsing_inv _ hu]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Pᴴ).isUnit_nonsing_inv_det hu),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Q.isUnit_nonsing_inv_det hQ.isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det] at h
  · exact Nat.le_antisymm (Nat.le_sub_of_add_le h.le) (Nat.sub_le_iff_le_add.2 h.ge)
  · rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.2 two_ne_zero) Complex.I_ne_zero)).isUnit

/-- Inverses of a continuous family of invertible matrices are continuous. -/
theorem continuous_inv_of_det_ne_zero {X : Type*} [TopologicalSpace X]
    {R : X → Matrix (Fin n) (Fin n) ℂ} (hR : Continuous R) (h : ∀ x, (R x).det ≠ 0) :
    Continuous fun x => (R x)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hR.matrix_det.inv₀ h).smul hR.matrix_adjugate

/-- **Continuity of the frame argument of a ratio of frames**: along continuous families of
isotropic frames `P`, `Q` on which `Im (Q Pᴴ)` is constant. -/
theorem continuous_frameArgument_ratio {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {P Q : X → Matrix (Fin n) (Fin n) ℂ} (cP : Continuous P) (cQ : Continuous Q)
    (hP : ∀ x, (P x).det ≠ 0) (hQ : ∀ x, (Q x).det ≠ 0) (gP : ∀ x, HasRealGram (P x))
    (gQ : ∀ x, HasRealGram (Q x)) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ x, crossMatrix (P x) (Q x) = C) :
    Continuous fun x => frameArgument (Q x * (P x)⁻¹) := by
  have hR : Continuous fun x => Q x * (P x)⁻¹ :=
    cQ.matrix_mul (continuous_inv_of_det_ne_zero cP hP)
  refine continuous_frameArgument (R := fun x => Q x * (P x)⁻¹) (k := n - (toComplex C).rank)
    ((continuous_inv_of_det_ne_zero hR fun x => ?_).matrix_mul
      (hR.matrix_map Complex.continuous_conj))
    (fun x => norm_root_ratio (hP x) (hQ x) (gP x) (gQ x))
    fun x => by rw [rootMultiplicity_ratio (hP x) (hQ x) (gP x) (gQ x), hC x]
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (hQ x) (inv_ne_zero (hP x))

/-- The pairing of the rows of `a + i` and `b + i`. -/
theorem crossMatrix_shift {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.IsSymm)
    (b : Matrix (Fin n) (Fin n) ℝ) : crossMatrix (shift a) (shift b) = a - b := by
  rw [crossMatrix, conjTranspose_shift ha, shift]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    show toComplex b * toComplex a = toComplex (b * a) from (map_mul _ b a).symm]
  generalize b * a = M
  ext i j
  by_cases h : i = j <;> simp [h, toComplex, sub_eq_add_neg, add_comm]

/-- The pairing of the rows of `a + i` and of the identity. -/
theorem crossMatrix_shift_one {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.IsSymm) :
    crossMatrix (shift a) 1 = -1 := by
  rw [crossMatrix, conjTranspose_shift ha, one_mul]
  ext i j
  by_cases h : i = j <;> simp [h, toComplex]

/-- The rows of `S + i` form an isotropic frame. -/
theorem hasRealGram_shift {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    HasRealGram (shift S) :=
  (crossMatrix_shift hS S).trans (sub_self S)

/-- The rows of the identity form an isotropic frame. -/
theorem hasRealGram_one : HasRealGram (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [HasRealGram, Matrix.conjTranspose_one, one_mul]
  ext i j
  by_cases h : i = j <;> simp [h]

end FarTopology.ConformalBlocks.FrameCocycle
