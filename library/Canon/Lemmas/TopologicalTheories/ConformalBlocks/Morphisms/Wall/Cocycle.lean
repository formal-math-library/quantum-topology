/-
The composition of frame exponents for three Lagrangian subspaces of `ℂⁿ`.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Defect

/-!
# The composition of frame exponents

For three bases `P`, `Q`, `R` of Lagrangian subspaces of `ℂⁿ`, written as the rows of matrices,
the exponents of `Q P⁻¹` and `R Q⁻¹` exceed that of `R P⁻¹` by `π i / 2` times Wall's index.  A
rotation makes the three subspaces transverse to `ℝⁿ`, so that they are graphs, and the cocycle
identity of Wall's index reduces the statement to the defects of the three pairs.
-/

noncomputable section

open Complex
open scoped Matrix

namespace FarTopology.ConformalBlocks.FrameCocycle

variable {n : ℕ}

/-- A real change of basis does not change the span. -/
theorem frameSpan_toComplex_mul {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0)
    (P : Matrix (Fin n) (Fin n) ℂ) : frameSpan (toComplex M * P) = frameSpan P := by
  have h : frameMap (toComplex M * P) = frameMap P ∘ₗ M.vecMulLinear := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, frameMap_apply, frameMap_apply, ← Matrix.vecMul_vecMul]
    congr 1
    ext k
    simp [Matrix.vecMul, dotProduct, toComplex]
  rw [frameSpan, frameSpan, h, LinearMap.range_comp]
  have hs : LinearMap.range M.vecMulLinear = ⊤ := LinearMap.range_eq_top.2 fun y =>
    ⟨y ᵥ* M⁻¹, by
      show y ᵥ* M⁻¹ ᵥ* M = y
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM),
        Matrix.vecMul_one]⟩
  rw [hs, Submodule.map_top]

/-- An isotropic span of rows transverse to the real subspace is the graph of a symmetric
matrix. -/
theorem exists_graph {P : Matrix (Fin n) (Fin n) ℂ} (hi : (P.map Complex.im).det ≠ 0)
    (hP : ∀ x ∈ frameSpan P, ∀ y ∈ frameSpan P, imForm n x y = 0) :
    ∃ M S : Matrix (Fin n) (Fin n) ℝ, M.det ≠ 0 ∧ S.IsSymm ∧ P = toComplex M * shift S := by
  refine ⟨P.map Complex.im, (P.map Complex.im)⁻¹ * P.map Complex.re, hi, ?_, ?_⟩
  · have e : P = toComplex (P.map Complex.im) *
        shift ((P.map Complex.im)⁻¹ * P.map Complex.re) := by
      rw [shift, mul_add, mul_smul_comm, mul_one, toComplex, toComplex, ← map_mul, ← mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hi), one_mul]
      ext i j
      simp [mul_comm I, Complex.re_add_im]
    rw [e, frameSpan_toComplex_mul hi] at hP
    refine Matrix.ext fun i j => ?_
    have h := hP _ ⟨Pi.single i 1, rfl⟩ _ ⟨Pi.single j 1, rfl⟩
    rw [frameMap_shift, frameMap_shift, imForm_apply] at h
    simp only [Matrix.single_one_vecMul, dotProduct_single_one, single_one_dotProduct,
      Matrix.row_apply] at h
    simp only [Matrix.transpose_apply]
    linarith
  · rw [shift, mul_add, mul_smul_comm, mul_one, toComplex, toComplex, ← map_mul, ← mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hi), one_mul]
    ext i j
    simp [mul_comm I, Complex.re_add_im]

/-- Finitely many invertible matrices become transverse to the real subspace after one
rotation. -/
theorem exists_rotation (s : List (Matrix (Fin n) (Fin n) ℂ)) (hs : ∀ P ∈ s, P.det ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ P ∈ s, ((z • P).map Complex.im).det ≠ 0 := by
  classical
  let f : Matrix (Fin n) (Fin n) ℂ → Polynomial ℝ := fun P =>
    ((P.map Complex.re).map (Polynomial.C : ℝ →+* Polynomial ℝ) +
      (Polynomial.X : Polynomial ℝ) • (P.map Complex.im).map (Polynomial.C : ℝ →+* Polynomial ℝ)).det
  have hf : ∀ P t, (f P).eval t = (P.map Complex.re + t • P.map Complex.im).det := fun P t => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
    ring
  have hne : ∀ P, P.det ≠ 0 → f P ≠ 0 := by
    intro P hP h
    have h0 : (f P).eval₂ Complex.ofRealHom I = 0 := by rw [h, Polynomial.eval₂_zero]
    rw [← Polynomial.coe_eval₂RingHom, RingHom.map_det] at h0
    refine hP (Eq.trans (congrArg Matrix.det ?_) h0)
    ext i j
    simp [Complex.re_add_im]
  have hfin : {t : ℝ | ∃ P ∈ s, (f P).eval t = 0}.Finite := by
    refine ((s.toFinset.finite_toSet).biUnion (t := fun P => {t : ℝ | P.det ≠ 0 ∧ (f P).eval t = 0})
      fun P _ => ?_).subset fun t ⟨P, hP, ht⟩ => Set.mem_biUnion (List.mem_toFinset.2 hP) ⟨hs P hP, ht⟩
    by_cases h : P.det = 0
    · simp [h]
    · exact (Polynomial.finite_setOfPred_isRoot (hne P h)).subset fun t ht => ht.2
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  have hw : (t : ℂ) + I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  refine ⟨((t : ℂ) + I) / (‖(t : ℂ) + I‖ : ℂ), by simp [hw], fun P hP => ?_⟩
  have e : ((((t : ℂ) + I) / (‖(t : ℂ) + I‖ : ℂ)) • P).map Complex.im =
      ‖(t : ℂ) + I‖⁻¹ • (P.map Complex.re + t • P.map Complex.im) := by
    ext i j
    simp [div_eq_mul_inv, ← Complex.ofReal_inv]
    ring
  rw [e, Matrix.det_smul, ← hf]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 hw)))
    fun h => ht ⟨P, hP, h⟩

/-- The frame argument of two bases of graphs. -/
theorem frameArgument_graphs {M M' a b : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0)
    (hM' : M'.det ≠ 0) :
    frameArgument ((toComplex M' * shift b) * (toComplex M * shift a)⁻¹) =
      frameArgument (pairRatio a b) := by
  have hinv : (toComplex M)⁻¹ = toComplex M⁻¹ := Matrix.inv_eq_left_inv (by
    rw [toComplex, toComplex, ← map_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), map_one])
  have hd : (M⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hM
  rw [Matrix.mul_inv_rev, hinv, ← frameArgument_toComplex_mul (pairRatio a b) hM' hd, pairRatio]
  congr 1
  noncomm_ring

/-- The additivity of the frame arguments of three graphs. -/
theorem frameArgument_add_sub_graphs {a b c : Matrix (Fin n) (Fin n) ℝ} (ha : a.IsSymm)
    (hb : b.IsSymm) (hc : c.IsSymm)
    (hA : ∀ x ∈ frameSpan (shift a), ∀ y ∈ frameSpan (shift a), imForm n x y = 0)
    (hB : ∀ x ∈ frameSpan (shift b), ∀ y ∈ frameSpan (shift b), imForm n x y = 0)
    (hC : ∀ x ∈ frameSpan (shift c), ∀ y ∈ frameSpan (shift c), imForm n x y = 0) :
    frameArgument (pairRatio a b) + frameArgument (pairRatio b c) -
        frameArgument (pairRatio a c) =
      Real.pi / 2 * (LinearMap.BilinForm.wallTripleIndex (imForm n) hA hB hC : ℝ) := by
  have hD : ∀ x ∈ frameSpan (1 : Matrix (Fin n) (Fin n) ℂ),
      ∀ y ∈ frameSpan (1 : Matrix (Fin n) (Fin n) ℂ), imForm n x y = 0 :=
    isLagrangianB_frameSpan_one.1
  have h1 := defect_eq_wallTripleIndex ha hb hA hB hD
  have h2 := defect_eq_wallTripleIndex hb hc hB hC hD
  have h3 := defect_eq_wallTripleIndex ha hc hA hC hD
  have hco := LinearMap.BilinForm.wallTripleIndex_cocycle isAlt_imForm
    (isLagrangianB_frameSpan_shift ha) (isLagrangianB_frameSpan_shift hb)
    (isLagrangianB_frameSpan_shift hc) isLagrangianB_frameSpan_one hA hB hC hD
  have hco' := congrArg (fun k : ℤ => (Real.pi / 2) * (k : ℝ)) hco
  simp only [Int.cast_sub, Int.cast_add, Int.cast_zero, mul_sub, mul_add, mul_zero] at hco'
  unfold defect at h1 h2 h3
  linarith

/-- Rotation of `ℂⁿ` by a number of norm one. -/
def rotate (z : ℂ) (hz : ‖z‖ = 1) : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ) :=
  (LinearEquiv.smulOfUnit (Units.mk0 z fun h => by simp [h] at hz)).restrictScalars ℝ

/-- A rotation preserves the form. -/
theorem imForm_rotate (z : ℂ) (hz : ‖z‖ = 1) (v w : Fin n → ℂ) :
    imForm n (rotate z hz v) (rotate z hz w) = imForm n v w := by
  show (star (z • v) ⬝ᵥ (z • w)).im = (star v ⬝ᵥ w).im
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  simp

/-- The span of a rotated basis is the rotated span. -/
theorem frameSpan_smul (z : ℂ) (hz : ‖z‖ = 1) (P : Matrix (Fin n) (Fin n) ℂ) :
    (frameSpan P).map (rotate (n := n) z hz).toLinearMap = frameSpan (z • P) := by
  rw [frameSpan, frameSpan, ← LinearMap.range_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  show z • frameMap P x = frameMap (z • P) x
  rw [frameMap_apply, frameMap_apply, Matrix.vecMul_smul]

/-- **The composition of frame exponents in coordinates.** -/
theorem frameExponent_add_sub {P Q R : Matrix (Fin n) (Fin n) ℂ} (hP0 : P.det ≠ 0)
    (hQ0 : Q.det ≠ 0) (hR0 : R.det ≠ 0)
    (hP : ∀ x ∈ frameSpan P, ∀ y ∈ frameSpan P, imForm n x y = 0)
    (hQ : ∀ x ∈ frameSpan Q, ∀ y ∈ frameSpan Q, imForm n x y = 0)
    (hR : ∀ x ∈ frameSpan R, ∀ y ∈ frameSpan R, imForm n x y = 0) :
    frameExponent (Q * P⁻¹) + frameExponent (R * Q⁻¹) - frameExponent (R * P⁻¹) =
      (Real.pi : ℂ) * I / 2 *
        (LinearMap.BilinForm.wallTripleIndex (imForm n) hP hQ hR : ℂ) := by
  obtain ⟨z, hz, hzz⟩ := exists_rotation [P, Q, R] (by simp [hP0, hQ0, hR0])
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have iso : ∀ {P : Matrix (Fin n) (Fin n) ℂ},
      (∀ x ∈ frameSpan P, ∀ y ∈ frameSpan P, imForm n x y = 0) →
      ∀ x ∈ frameSpan (z • P), ∀ y ∈ frameSpan (z • P), imForm n x y = 0 := by
    intro P h x hx y hy
    rw [← frameSpan_smul z hz, Submodule.mem_map] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact (imForm_rotate z hz x y).trans (h x hx y hy)
  obtain ⟨M, a, hM, ha, ea⟩ := exists_graph (hzz P (by simp)) (iso hP)
  obtain ⟨M', b, hM', hb, eb⟩ := exists_graph (hzz Q (by simp)) (iso hQ)
  obtain ⟨M'', c, hM'', hc, ec⟩ := exists_graph (hzz R (by simp)) (iso hR)
  have hratio : ∀ (A B : Matrix (Fin n) (Fin n) ℂ), A.det ≠ 0 →
      B * A⁻¹ = (z • B) * (z • A)⁻¹ := by
    intro A B hA
    have e : (z • A)⁻¹ = z⁻¹ • A⁻¹ := Matrix.inv_eq_left_inv (by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hz0, Matrix.nonsing_inv_mul _ hA.isUnit, one_smul])
    rw [e, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul]
  have spanP : frameSpan (z • P) = frameSpan (shift a) := by rw [ea, frameSpan_toComplex_mul hM]
  have spanQ : frameSpan (z • Q) = frameSpan (shift b) := by rw [eb, frameSpan_toComplex_mul hM']
  have spanR : frameSpan (z • R) = frameSpan (shift c) := by rw [ec, frameSpan_toComplex_mul hM'']
  have hw : LinearMap.BilinForm.wallTripleIndex (imForm n) hP hQ hR =
      LinearMap.BilinForm.wallTripleIndex (imForm n) (isLagrangianB_frameSpan_shift ha).1
        (isLagrangianB_frameSpan_shift hb).1 (isLagrangianB_frameSpan_shift hc).1 :=
    LinearMap.BilinForm.wallTripleIndex_eq_of_map_eq (rotate z hz) (imForm_rotate z hz)
      ((frameSpan_smul z hz P).trans spanP) ((frameSpan_smul z hz Q).trans spanQ)
      ((frameSpan_smul z hz R).trans spanR) hP hQ hR _ _ _
  have harg : frameArgument (Q * P⁻¹) + frameArgument (R * Q⁻¹) - frameArgument (R * P⁻¹) =
      Real.pi / 2 * (LinearMap.BilinForm.wallTripleIndex (imForm n) hP hQ hR : ℝ) := by
    rw [hratio P Q hP0, hratio Q R hQ0, hratio P R hP0, ea, eb, ec, frameArgument_graphs hM hM',
      frameArgument_graphs hM' hM'', frameArgument_graphs hM hM'', hw]
    exact frameArgument_add_sub_graphs ha hb hc _ _ _
  have hlog : ∀ {A B : Matrix (Fin n) (Fin n) ℂ}, A.det ≠ 0 → B.det ≠ 0 →
      Real.log ‖(B * A⁻¹).det‖ = Real.log ‖B.det‖ - Real.log ‖A.det‖ := by
    intro A B hA hB
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← div_eq_mul_inv, norm_div,
      Real.log_div (norm_ne_zero_iff.2 hB) (norm_ne_zero_iff.2 hA)]
  unfold frameExponent
  rw [hlog hP0 hQ0, hlog hQ0 hR0, hlog hP0 hR0]
  have h := congrArg (fun x : ℝ => (x : ℂ) * I) harg
  push_cast at h ⊢
  linear_combination h

end FarTopology.ConformalBlocks.FrameCocycle
