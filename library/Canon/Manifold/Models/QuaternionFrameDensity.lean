/-
The Pontryagin integrand of the cut-off flat connection of the quaternion framing.
-/
import Canon.Lemmas.Manifold.Pontryagin.Transform
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Algebra
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Manifold.Models.SphereFramingNumber

/-!
# The Pontryagin integrand of the quaternion framing

The trivialisation of `ℝ⁴ \ 0` by `|y| y` and `y i`, `y j`, `y k` has a flat connection `d + ω`
whose coefficients are constant in that trivialisation.  For a function `χ` the connection
`d + χ ω` has Pontryagin integrand `192 dχ(y) (χ² - χ) / |y|⁴` on the standard basis.

* `Manifold.localCurvature_flatForm`: the connection of a trivialisation is flat.
* `Manifold.pontryaginDensity_frameForm_quatFrame`: the integrand for the quaternion framing.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Flat

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem flatForm_apply (G : V → B →L[ℝ] V) (y w v : V) :
    flatForm G y w v = -fderiv ℝ G y w ((G y).inverse v) := rfl

set_option maxSynthPendingDepth 3 in
/-- The connection for which the fields of a trivialisation are parallel is flat. -/
theorem localCurvature_flatForm {G : V → B →L[ℝ] V} {y : V} (hG : ContDiffAt ℝ ∞ G y)
    (hy : (G y).IsInvertible) (a c : V) : localCurvature (flatForm G) univ y a c = 0 := by
  have hev : ∀ᶠ z in 𝓝 y, (G z).IsInvertible := by
    obtain ⟨e, he⟩ := hy
    have h : (range ((↑) : (B ≃L[ℝ] V) → B →L[ℝ] V)) ∈ 𝓝 (G y) := by
      rw [← he]; exact e.nhds
    exact (hG.continuousAt.eventually_mem h).mono fun z hz => hz
  have hθ : DifferentiableAt ℝ (flatForm G) y :=
    (contDiffAt_flatForm hG hy).differentiableAt (by simp)
  have hdG : DifferentiableAt ℝ (fderiv ℝ G) y :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ G y := hG.differentiableAt (by simp)
  have hsymm : ∀ p q, fderiv ℝ (fderiv ℝ G) y p q = fderiv ℝ (fderiv ℝ G) y q p :=
    fun p q => ((hG.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)).eq p q
  have key : ∀ (p q : V) (b : B), fderiv ℝ (flatForm G) y p q (G y b) +
      flatForm G y q (fderiv ℝ G y p b) = -fderiv ℝ (fderiv ℝ G) y p q b := by
    intro p q b
    have hl := (hθ.hasFDerivAt.clm_apply (hasFDerivAt_const q y)).clm_apply
      (hGd.hasFDerivAt.clm_apply (hasFDerivAt_const b y))
    have hr := ((hdG.hasFDerivAt.clm_apply (hasFDerivAt_const q y)).clm_apply
      (hasFDerivAt_const b y)).neg
    have heq : (fun z => flatForm G z q (G z b)) =ᶠ[𝓝 y] fun z => -(fderiv ℝ G z q b) :=
      hev.mono fun z hz => by simp only [flatForm_apply, hz.inverse_apply_self]
    have h := congrArg (fun T : V →L[ℝ] V => T p) (hl.unique (hr.congr_of_eventuallyEq heq))
    simpa [add_comm] using h
  rw [localCurvature, fderivWithin_univ]
  ext v
  obtain ⟨b, rfl⟩ : ∃ b, G y b = v := ⟨(G y).inverse v, hy.self_apply_inverse v⟩
  have h1 := key a c b
  have h2 := key c a b
  have e1 : ∀ p, fderiv ℝ G y p b = -flatForm G y p (G y b) := fun p => by
    rw [flatForm_apply, hy.inverse_apply_self, neg_neg]
  rw [e1 a, map_neg] at h1
  rw [e1 c, map_neg, hsymm c a] at h2
  simp only [add_apply, sub_apply, mul_apply_eq_comp, zero_apply]
  rw [eq_add_of_sub_eq (sub_eq_iff_eq_add.2 (show fderiv ℝ (flatForm G) y a c (G y b) =
    -fderiv ℝ (fderiv ℝ G) y a c b + flatForm G y c (flatForm G y a (G y b)) by
      rw [← h1]; abel)),
    show fderiv ℝ (flatForm G) y c a (G y b) =
    -fderiv ℝ (fderiv ℝ G) y a c b + flatForm G y a (flatForm G y c (G y b)) by
      rw [← h2]; abel]
  abel

end Flat

/-- The four vectors `y`, `y i`, `y j`, `y k`. -/
def quatVectors (y : EuclideanSpace ℝ (Fin 4)) : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  Fin.cons y fun i => quatMul y (EuclideanSpace.single i 1)

/-- The vector `y` of the frame. -/
theorem quatVectors_zero (y : EuclideanSpace ℝ (Fin 4)) : quatVectors y 0 = y := rfl

/-- The vector `y i` of the frame. -/
theorem quatVectors_one (y : EuclideanSpace ℝ (Fin 4)) :
    quatVectors y 1 = quatMul y (EuclideanSpace.single 0 1) := rfl

/-- The vector `y j` of the frame. -/
theorem quatVectors_two (y : EuclideanSpace ℝ (Fin 4)) :
    quatVectors y 2 = quatMul y (EuclideanSpace.single 1 1) := rfl

/-- The vector `y k` of the frame. -/
theorem quatVectors_three (y : EuclideanSpace ℝ (Fin 4)) :
    quatVectors y 3 = quatMul y (EuclideanSpace.single 2 1) := rfl

/-- The coefficients of the flat connection of the quaternion framing in the trivialisation. -/
def quatVectorCoeff : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![-2, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]],
    ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]],
    ![![0, 0, -1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, -1, 0, 0]],
    ![![0, 0, 0, -1], ![0, 0, -1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]]

/-- The product of a multiple with an imaginary quaternion. -/
theorem quatMul_smul_left (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 3)) :
    quatMul (c • x) a = c • quatMul x a := by
  ext i
  fin_cases i <;>
    simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three] <;> ring

/-- The radial frame of the quaternion framing. -/
theorem radialFrame_quatFrame {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) (b : BoundingModel) :
    radialFrame quatFrame y b = b.1 0 • (‖y‖ • y) + quatMulRight b.2 y := by
  rw [radialFrame_apply]
  congr 1
  show ‖y‖ • mvfderiv (𝓡 3) (Subtype.val : BordismB.Bounding.Sphere3 → _) _ (quatFrame _ b.2) =
    quatMul y b.2
  rw [mvfderiv_coe_quatFrame, Schoenflies.coe_sphereRetraction hy, quatMul_smul_left, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

set_option maxSynthPendingDepth 3 in
/-- The differential of the radial frame of the quaternion framing. -/
theorem fderiv_radialFrame_quatFrame {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0)
    (w : EuclideanSpace ℝ (Fin 4)) (b : BoundingModel) :
    fderiv ℝ (radialFrame quatFrame) y w b =
      b.1 0 • ((inner ℝ y w / ‖y‖) • y + ‖y‖ • w) + quatMulRight b.2 w := by
  have hd := ((contDiffAt_radialFrame isLocalFrameOn_quatFrame hy).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const b y)
  have hn : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    rw [two_smul, ← two_smul ℝ, smul_smul]
    congr 1
    field_simp
  have hf := ((hn.smul (hasFDerivAt_id y)).const_smul (b.1 0)).add (quatMulRight b.2).hasFDerivAt
  have he : (fun z => radialFrame quatFrame z b) =ᶠ[𝓝 y]
      fun z => b.1 0 • (‖z‖ • z) + quatMulRight b.2 z :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hy) fun z hz => radialFrame_quatFrame hz b
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => T w)
    (hd.unique (hf.congr_of_eventuallyEq he))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, smul_eq_mul] at h
  rw [h, div_eq_inv_mul]
  module

/-- The preimages of `y`, `y i`, `y j`, `y k` under the radial frame. -/
theorem inverse_radialFrame_quatVectors {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) (l : Fin 4) :
    (radialFrame quatFrame y).inverse (quatVectors y l) =
      Fin.cases (‖y‖⁻¹ • EuclideanSpace.single 0 1, 0)
        (fun i => (0, EuclideanSpace.single i 1)) l := by
  conv_lhs => rw [show quatVectors y l = radialFrame quatFrame y (Fin.cases (motive := fun _ => BoundingModel)
    (‖y‖⁻¹ • EuclideanSpace.single 0 1, 0) (fun i => (0, EuclideanSpace.single i 1)) l) by
      induction l using Fin.cases with
      | zero =>
        rw [radialFrame_quatFrame hy]
        simp [quatVectors, smul_smul, norm_ne_zero_iff.2 hy, quatMulRight,
          show quatMul y 0 = 0 from map_zero (quatMulₗ y)]
      | succ i =>
        rw [radialFrame_quatFrame hy]
        simp [quatVectors, quatMulRight]]
  exact (isInvertible_radialFrame hy).inverse_apply_self _

/-- The flat connection of the quaternion framing in its trivialisation. -/
theorem flatForm_quatVectors {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) (k l : Fin 4) :
    flatForm (radialFrame quatFrame) y (quatVectors y k) (quatVectors y l) =
      ∑ m, (quatVectorCoeff k l m : ℝ) • quatVectors y m := by
  rw [flatForm_apply, inverse_radialFrame_quatVectors hy]
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  induction l using Fin.cases with
  | zero =>
    rw [Fin.cases_zero, fderiv_radialFrame_quatFrame hy]
    simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one,
      show quatMulRight 0 (quatVectors y k) = 0 from map_zero (quatMulₗ _), add_zero]
    induction k using Fin.cases with
    | zero =>
      simp [quatVectors_zero, quatVectorCoeff, Fin.sum_univ_four]
      rw [show ‖y‖ ^ 2 / ‖y‖ = ‖y‖ by field_simp, smul_smul, inv_mul_cancel₀ hn]
      module
    | succ i =>
      fin_cases i <;>
        simp [quatVectors_zero, quatVectors_one, quatVectors_two, quatVectors_three, inner_quatMul_self, smul_smul, hn, quatVectorCoeff, Fin.sum_univ_four]
  | succ j =>
    rw [Fin.cases_succ, fderiv_radialFrame_quatFrame hy]
    simp only [PiLp.zero_apply, zero_smul, zero_add]
    show -quatMul (quatVectors y k) _ = _
    fin_cases k <;> fin_cases j <;> ext m <;> fin_cases m <;>
      simp [quatVectors_zero, quatVectors_one, quatVectors_two, quatVectors_three, quatVectorCoeff, Fin.sum_univ_four, quatMul_apply_zero, quatMul_apply_one,
        quatMul_apply_two, quatMul_apply_three]

/-- The determinant of `y`, `y i`, `y j`, `y k`. -/
theorem det_quatVectors (y : EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (quatVectors y) = ‖y‖ ^ 4 := by
  rw [Basis.det_apply, Matrix.det_succ_row_zero, show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring,
    EuclideanSpace.norm_sq_eq]
  simp [Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove, Basis.toMatrix_apply,
    quatVectors_zero, quatVectors_one, quatVectors_two, quatVectors_three,
    quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
  ring

/-- A product of two matrices, over the integers. -/
def quatProd (P Q : Fin 4 → Fin 4 → ℤ) (i j : Fin 4) : ℤ := ∑ m, P i m * Q m j

/-- The coefficients of `dχ ∧ ω`, for `dχ` equal to one on `y` and zero on the others. -/
def quatFirst (k l : Fin 4) (i j : Fin 4) : ℤ :=
  (if k = 0 then quatVectorCoeff l j i else 0) - (if l = 0 then quatVectorCoeff k j i else 0)

/-- The coefficients of `[ω, ω]`. -/
def quatSecond (k l : Fin 4) (i j : Fin 4) : ℤ :=
  quatProd (fun i j => quatVectorCoeff k j i) (fun i j => quatVectorCoeff l j i) i j -
    quatProd (fun i j => quatVectorCoeff l j i) (fun i j => quatVectorCoeff k j i) i j

/-- The three alternating sums of the coefficients. -/
theorem altSum_quatVectorCoeff :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
      ∑ i, quatProd (quatFirst (σ 0) (σ 1)) (quatFirst (σ 2) (σ 3)) i i) = 0 ∧
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
      ∑ i, (quatProd (quatFirst (σ 0) (σ 1)) (quatSecond (σ 2) (σ 3)) i i +
        quatProd (quatSecond (σ 0) (σ 1)) (quatFirst (σ 2) (σ 3)) i i)) = 192 ∧
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) *
      ∑ i, quatProd (quatSecond (σ 0) (σ 1)) (quatSecond (σ 2) (σ 3)) i i) = 0 := by
  decide +kernel

/-- **The Pontryagin integrand of the cut-off connection of the quaternion framing**, on the
standard basis of four-space. -/
theorem pontryaginDensity_frameForm_quatFrame {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) :
    pontryaginDensity (clmTrace (EuclideanSpace ℝ (Fin 4))) (frameForm quatFrame) univ
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis y =
      192 * fderiv ℝ ringCutoff y y * (ringCutoff y ^ 2 - ringCutoff y) / ‖y‖ ^ 4 := by
  have hG := contDiffAt_radialFrame isLocalFrameOn_quatFrame hy
  have hA : frameForm quatFrame = fun z => ringCutoff z • flatForm (radialFrame quatFrame) z := by
    funext z
    refine ContinuousLinearMap.ext fun w => ?_
    simp [frameForm]
  have hcut : ∀ z, HasFDerivAt ringCutoff
      (deriv Real.smoothTransition (16 * ‖z‖ ^ 2 - 4) • ((16 : ℝ) • (2 • innerSL ℝ z))) z := fun z =>
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      _).hasDerivAt.comp_hasFDerivAt z
        (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul 16).sub_const 4)
  have hperp : ∀ i : Fin 3, fderiv ℝ ringCutoff y (quatVectors y i.succ) = 0 := fun i => by
    rw [(hcut y).fderiv]
    simp [quatVectors, inner_quatMul_self]
  have hdet : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (quatVectors y) ≠ 0 := by
    rw [det_quatVectors]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hy)
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).2 (isUnit_iff_ne_zero.2 hdet)
  let b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := Basis.mk hli hsp.ge
  have hb : ⇑b = quatVectors y := Basis.coe_mk _ _
  set D := fderiv ℝ ringCutoff y y
  set q := ringCutoff y ^ 2 - ringCutoff y
  let P : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun k l => Matrix.of fun i j =>
    D * (quatFirst k l i j : ℝ) + q * (quatSecond k l i j : ℝ)
  have hθ : ∀ k, LinearMap.toMatrix b b (flatForm (radialFrame quatFrame) y (b k)).toLinearMap =
      Matrix.of fun i j => (quatVectorCoeff k j i : ℝ) := fun k => by
    ext i j
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, Matrix.of_apply, hb,
      flatForm_quatVectors hy, ← hb, b.repr_sum_self]
  have hd : ∀ k, fderiv ℝ ringCutoff y (b k) = if k = 0 then D else 0 := fun k => by
    rw [hb]
    induction k using Fin.cases with
    | zero => simp [quatVectors, D]
    | succ i => rw [hperp, if_neg (Fin.succ_ne_zero i)]
  have hF : ∀ k l, LinearMap.toMatrix b b
      (localCurvature (R := EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (frameForm quatFrame) univ y (b k) (b l)).toLinearMap = P k l := fun k l => by
    rw [hA, Manifold3.KKT.localCurvature_smul_flat uniqueDiffWithinAt_univ
      (hcut y).differentiableAt.differentiableWithinAt
      ((contDiffAt_flatForm hG (isInvertible_radialFrame hy)).differentiableAt
        (by simp)).differentiableWithinAt
      (localCurvature_flatForm hG (isInvertible_radialFrame hy)) (b k) (b l), fderivWithin_univ]
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_mul, map_add, map_sub,
      map_smul, LinearMap.toMatrix_mul, hθ, hd]
    ext i j
    simp only [P, quatFirst, quatSecond, quatProd, Matrix.add_apply, Matrix.sub_apply, q,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
    push_cast
    split_ifs <;> ring
  have key : pontryaginDensity (clmTrace (EuclideanSpace ℝ (Fin 4))) (frameForm quatFrame) univ
      b y = 192 * D * q := by
    unfold pontryaginDensity altSum
    simp only [clmTrace_apply, ContinuousLinearMap.toLinearMap_mul,
      LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_mul, hF]
    obtain ⟨h1, h2, h3⟩ := altSum_quatVectorCoeff
    have e : ∀ σ : Equiv.Perm (Fin 4), Matrix.trace (P (σ 0) (σ 1) * P (σ 2) (σ 3)) =
        D ^ 2 * ((∑ i, quatProd (quatFirst (σ 0) (σ 1)) (quatFirst (σ 2) (σ 3)) i i : ℤ) : ℝ) +
        D * q * ((∑ i, (quatProd (quatFirst (σ 0) (σ 1)) (quatSecond (σ 2) (σ 3)) i i +
          quatProd (quatSecond (σ 0) (σ 1)) (quatFirst (σ 2) (σ 3)) i i) : ℤ) : ℝ) +
        q ^ 2 * ((∑ i, quatProd (quatSecond (σ 0) (σ 1)) (quatSecond (σ 2) (σ 3)) i i : ℤ) : ℝ) := by
      intro σ
      simp only [Matrix.trace, Matrix.diag, P, Matrix.mul_apply, Matrix.of_apply, quatProd, Finset.mul_sum,
        Int.cast_sum, Int.cast_add, Int.cast_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    simp only [e, mul_add, Finset.sum_add_distrib, mul_left_comm _ (_ * q) _,
      mul_left_comm _ (D ^ 2) _, mul_left_comm _ (q ^ 2) _, ← Finset.mul_sum]
    have c : ∀ f : Equiv.Perm (Fin 4) → ℤ, (∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((f σ : ℤ) : ℝ)) =
        ((∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) * f σ : ℤ) : ℝ) := fun f => by
      push_cast; rfl
    simp only [Finset.sum_add_distrib] at h2
    rw [c, c, c, h1, h2, h3]
    push_cast
    ring
  rw [pontryaginDensity_eq_det _ _ _ (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hb,
    det_quatVectors] at key
  rw [eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.2 hy)), key]

end Manifold

end
