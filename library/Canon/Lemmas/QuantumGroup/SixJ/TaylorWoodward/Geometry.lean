import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Schlafli
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Spherical tetrahedra from Gram matrices

A positive definite Gram matrix belongs to a spherical tetrahedron, unique up to an isometry; its
exterior angles are those read off from the cofactors and its volume is the Gaussian volume.
-/

noncomputable section

open Matrix Tetrahedron MeasureTheory Set InnerProductGeometry
open scoped MatrixOrder

namespace QuantumGroup.SixJAsymptotic

/-- The ambient space of the three-sphere. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {p p' : Fin 4 → Metric.sphere (0 : E4) 1} {l : Fin 6 → ℝ}

theorem inner_eq_edgeGram (h : IsSphericalWith p l) (i j : Fin 4) :
    inner ℝ (p i : E4) (p j) = edgeGram l i j := by
  have hn : ∀ i, ‖(p i : E4)‖ = 1 := fun i => mem_sphere_zero_iff_norm.1 (p i).2
  have key : ∀ e, inner ℝ (p (edgeEnds e).1 : E4) (p (edgeEnds e).2) = Real.cos (l e) := fun e => by
    rw [← h.2 e, cos_angle, hn, hn, mul_one, div_one]
  have hsame : ∀ i, inner ℝ (p i : E4) (p i) = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h0 := key 0; have h1 := key 1; have h2 := key 2
  have h3 := key 3; have h4 := key 4; have h5 := key 5
  simp only [edgeEnds, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  fin_cases i <;> fin_cases j <;> simp [edgeGram, h0, h1, h2, h3, h4, h5] <;>
    (rw [real_inner_comm]; assumption)

/-- The linear map of the vertices, as a matrix with the vertices as columns. -/
def vertexMatrix (p : Fin 4 → Metric.sphere (0 : E4) 1) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k i => (p i : E4) k

theorem transpose_mul_vertexMatrix (h : IsSphericalWith p l) :
    (vertexMatrix p)ᵀ * vertexMatrix p = edgeGram l := by
  ext i j
  rw [← inner_eq_edgeGram h, PiLp.inner_apply, Matrix.mul_apply]
  simp [vertexMatrix, mul_comm]

theorem toLp_mulVec_vertexMatrix (p : Fin 4 → Metric.sphere (0 : E4) 1) (c : Fin 4 → ℝ) :
    WithLp.toLp 2 (vertexMatrix p *ᵥ c) = ∑ i, c i • (p i : E4) := by
  ext k
  simp [vertexMatrix, mulVec, dotProduct, mul_comm]

theorem posDef_edgeGram (h : IsSphericalWith p l) : (edgeGram l).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨edgeGram_isHermitian l, fun x hx => ?_⟩
  have e : star x ⬝ᵥ edgeGram l *ᵥ x = ‖∑ i, x i • (p i : E4)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, star_trivial, ← transpose_mul_vertexMatrix h,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← toLp_mulVec_vertexMatrix,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [e]
  exact pow_pos (norm_pos_iff.2 fun h0 => hx (funext (Fintype.linearIndependent_iff.1 h.1 x h0))) 2

theorem exists_isSphericalWith (hl : ∀ i, l i ∈ Ioo 0 Real.pi) (hG : (edgeGram l).PosDef) :
    ∃ p, IsSphericalWith p l := by
  set B := CFC.sqrt (edgeGram l) with hB
  have hBB : Bᵀ * B = edgeGram l := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (CFC.sqrt_nonneg (edgeGram l)).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ hG.posSemidef.nonneg]
  set v : Fin 4 → E4 := fun i => WithLp.toLp 2 fun k => B k i
  have hinner : ∀ i j, inner ℝ (v i) (v j) = edgeGram l i j := fun i j => by
    rw [← hBB, PiLp.inner_apply, Matrix.mul_apply]
    simp [v, mul_comm]
  have hn : ∀ i, ‖v i‖ = 1 := fun i => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, hinner]
    fin_cases i <;> simp [edgeGram]
  refine ⟨fun i => ⟨v i, mem_sphere_zero_iff_norm.2 (hn i)⟩,
    Fintype.linearIndependent_iff.2 fun g hg => ?_, fun e => ?_⟩
  · by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    have hgne : g ≠ 0 := fun hc => hi (by simp [hc])
    have := hG.dotProduct_mulVec_pos hgne
    have e : star g ⬝ᵥ edgeGram l *ᵥ g = inner ℝ (∑ i, g i • v i) (∑ j, g j • v j) := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hinner,
        star_trivial, dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, hg, inner_zero_left] at this
    exact lt_irrefl _ this
  · rw [InnerProductGeometry.angle, hn, hn, mul_one, div_one, hinner]
    have : edgeGram l (edgeEnds e).1 (edgeEnds e).2 = Real.cos (l e) := by
      fin_cases e <;> simp [edgeEnds, edgeGram]
    rw [this, Real.arccos_cos (hl e).1.le (hl e).2.le]

theorem exists_isometry (h : IsSphericalWith p l) (h' : IsSphericalWith p' l) :
    ∃ Φ : E4 ≃ₗᵢ[ℝ] E4, ∀ i, Φ (p i) = p' i := by
  set b := basisOfLinearIndependentOfCardEqFinrank h.1 (by simp)
  set b' := basisOfLinearIndependentOfCardEqFinrank h'.1 (by simp)
  have hb : ∀ i, b i = (p i : E4) := fun i => by simp [b]
  have hb' : ∀ i, b' i = (p' i : E4) := fun i => by simp [b']
  set f := b.equiv b' (Equiv.refl _)
  have hf : ∀ i, f (p i : E4) = p' i := fun i => by
    rw [← hb, Module.Basis.equiv_apply, Equiv.refl_apply, hb']
  refine ⟨f.isometryOfInner fun x y => ?_, hf⟩
  have key : ∀ c : Fin 4 → ℝ, f (∑ i, c i • b i) = ∑ i, c i • (p' i : E4) := fun c => by
    simp [hb, hf]
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y, key, key]
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hb,
    inner_eq_edgeGram h, inner_eq_edgeGram h']

/-- The exterior angle between two half-spaces at a plane through two unit vectors. -/
theorem pi_sub_dihedralAngle {x y u v : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hc : inner ℝ x y ^ 2 < 1) :
    Real.pi - dihedralAngle (Submodule.span ℝ {x, y}) u v = Real.arccos
      (-(inner ℝ u v * (1 - inner ℝ x y ^ 2) -
          (inner ℝ u x - inner ℝ x y * inner ℝ u y) * inner ℝ x v -
          (inner ℝ u y - inner ℝ x y * inner ℝ u x) * inner ℝ y v) /
        √(faceGram (inner ℝ x y) (inner ℝ u x) (inner ℝ u y) *
          faceGram (inner ℝ x y) (inner ℝ v x) (inner ℝ v y))) := by
  set c : ℝ := inner ℝ x y with hcdef
  have hd : 0 < 1 - c ^ 2 := by linarith
  have hxx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hyy : inner ℝ y y = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  set α := fun w : E4 => (inner ℝ w x - c * inner ℝ w y) / (1 - c ^ 2)
  set β := fun w : E4 => (inner ℝ w y - c * inner ℝ w x) / (1 - c ^ 2)
  set q := fun w : E4 => w - (α w • x + β w • y)
  have hqx : ∀ w, inner ℝ (q w) x = (0 : ℝ) := fun w => by
    simp only [q, α, β, inner_sub_left, inner_add_left, real_inner_smul_left, hxx,
      real_inner_comm x y, ← hcdef]
    field_simp
    ring
  have hqy : ∀ w, inner ℝ (q w) y = (0 : ℝ) := fun w => by
    simp only [q, α, β, inner_sub_left, inner_add_left, real_inner_smul_left, hyy, ← hcdef]
    field_simp
    ring
  have hproj : ∀ w, (Submodule.span ℝ {x, y})ᗮ.starProjection w = q w := fun w => by
    refine Submodule.eq_starProjection_of_mem_orthogonal (K := (Submodule.span ℝ {x, y})ᗮ) ?_ ?_
    · refine (Submodule.mem_orthogonal' _ _).2 fun z hz => ?_
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hz
      simp [inner_add_right, real_inner_smul_right, hqx, hqy]
    · refine Submodule.le_orthogonal_orthogonal (Submodule.span ℝ {x, y}) ?_
      rw [show w - q w = α w • x + β w • y by simp [q]]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hq : ∀ w z, inner ℝ (q w) (q z) = (inner ℝ w z * (1 - c ^ 2) -
      (inner ℝ w x - c * inner ℝ w y) * inner ℝ x z -
      (inner ℝ w y - c * inner ℝ w x) * inner ℝ y z) / (1 - c ^ 2) := fun w z => by
    rw [show q z = z - (α z • x + β z • y) from rfl, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hqx, hqy]
    simp only [mul_zero, add_zero, sub_zero, q, inner_sub_left, inner_add_left, real_inner_smul_left,
      α, β]
    field_simp
    ring
  have hnorm : ∀ w, ‖w‖ = 1 → ‖q w‖ = √(faceGram c (inner ℝ w x) (inner ℝ w y) / (1 - c ^ 2)) :=
    fun w hw => by
      rw [norm_eq_sqrt_real_inner, hq, real_inner_self_eq_norm_sq, hw, real_inner_comm w x,
        real_inner_comm w y, faceGram]
      ring_nf
  rw [dihedralAngle, hproj, hproj, InnerProductGeometry.angle, ← Real.arccos_neg, hq, hnorm u hu,
    hnorm v hv, Real.sqrt_div' _ hd.le, Real.sqrt_div' _ hd.le, div_mul_div_comm,
    ← Real.sqrt_mul' _ hd.le, Real.sqrt_mul_self hd.le, div_div_div_cancel_right₀ hd.ne', neg_div]
  congr 2
  by_cases hF : 0 ≤ faceGram c (inner ℝ v x) (inner ℝ v y)
  · rw [Real.sqrt_mul' _ hF]
  · have hn := hnorm v hv
    exfalso
    have h2 : 0 ≤ inner ℝ (q v) (q v) := real_inner_self_nonneg
    rw [hq, real_inner_self_eq_norm_sq, hv] at h2
    refine hF ?_
    rw [div_nonneg_iff] at h2
    rcases h2 with h2 | h2
    · rw [faceGram]
      rw [real_inner_comm v x, real_inner_comm v y] at h2
      linarith [h2.1]
    · linarith [h2.2]

/-- The exterior angles of the tetrahedron of a shape. -/
theorem sphericalExteriorAngle_eq {a : Fin 6 → ℝ} (ha : IsShape a)
    (h : IsSphericalWith p fun i => 2 * Real.pi * a i) (e : Fin 6) :
    sphericalExteriorAngle p e = edgeAngle (a ∘ edgeMove e) := by
  have hn : ∀ i, ‖(p i : E4)‖ = 1 := fun i => mem_sphere_zero_iff_norm.1 (p i).2
  have hlt : inner ℝ (p (edgeEnds e).1 : E4) (p (edgeEnds e).2) ^ 2 < (1 : ℝ) := by
    rw [sq_lt_one_iff_abs_lt_one, inner_eq_edgeGram h]
    have := ha.abs_cos_lt_one e
    fin_cases e <;> simpa [edgeEnds, edgeGram] using this
  rw [sphericalExteriorAngle, pi_sub_dihedralAngle (hn _) (hn _) (hn _) (hn _) hlt, edgeAngle]
  simp only [inner_eq_edgeGram h]
  refine congrArg Real.arccos (congrArg₂ (· / ·) ?_ (congrArg Real.sqrt ?_)) <;>
    fin_cases e <;> simp [edgeEnds, edgeGram, edgeMove, edgeCycle, edgeSwap, oppFace, oppCofactor,
      faceGram] <;> ring

/-- The radial integral. -/
theorem integral_cube_mul_exp :
    ∫ r in Ioi (0 : ℝ), r ^ 3 * Real.exp (-r ^ 2 / 2) = 2 := by
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => -(r ^ 2 + 2) * Real.exp (-r ^ 2 / 2))
      (r ^ 3 * Real.exp (-r ^ 2 / 2)) r := fun r _ =>
    ((((hasDerivAt_pow 2 r).add_const 2).neg).mul
      (((hasDerivAt_pow 2 r).neg.div_const 2).exp)).congr_deriv (by simp; ring)
  have hlim : Filter.Tendsto (fun r : ℝ => -(r ^ 2 + 2) * Real.exp (-r ^ 2 / 2)) Filter.atTop
      (nhds 0) := by
    have hu : Filter.Tendsto (fun r : ℝ => r ^ 2 / 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp hu
    have := (h1.const_mul (-2)).sub (h0.const_mul 2)
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun r => ?_
    simp only [Function.comp_apply, pow_one]
    rw [neg_div]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun r hr => mul_nonneg (pow_nonneg (le_of_lt hr) 3) (Real.exp_pos _).le) hlim]
  simp

/-- **The volume of a spherical tetrahedron.** -/
theorem sphericalVolume_eq (h : IsSphericalWith p l) :
    sphericalVolume p = gaussVolume (edgeGram l) := by
  set M := vertexMatrix p
  have hMM : Mᵀ * M = edgeGram l := transpose_mul_vertexMatrix h
  have hdet : M.det ^ 2 = (edgeGram l).det := by rw [← hMM, det_mul, det_transpose, sq]
  have hM0 : M.det ≠ 0 := fun hc => (posDef_edgeGram h).det_pos.ne' (by simp [← hdet, hc])
  set K : Set E4 := {x | ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • (p i : E4)}
  set L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  have hLapply : ∀ c, L c = M *ᵥ c := fun c => rfl
  have hinj : Function.Injective L := fun c d hcd =>
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det M).2
      (isUnit_iff_ne_zero.2 hM0)) hcd
  have himg : K = WithLp.toLp 2 '' (L '' orthant 4) := by
    ext x
    simp only [K, Set.mem_ofPred, mem_image, exists_exists_and_eq_and, hLapply,
      toLp_mulVec_vertexMatrix, M, orthant]
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, hc, hx.symm⟩, fun ⟨c, hc, hx⟩ => ⟨c, hc, hx.symm⟩⟩
  have hmeasL : MeasurableSet (L '' orthant 4) :=
    measurableSet_orthant.image_of_continuousOn_injOn L.continuous.continuousOn hinj.injOn
  have hKmeas : MeasurableSet K := himg ▸
    hmeasL.image_of_continuousOn_injOn (PiLp.continuous_toLp 2 _).continuousOn
      (WithLp.toLp_injective 2).injOn
  -- the Gaussian integral over the cone in Cartesian coordinates
  have hcart : ∫ x in K, Real.exp (-‖x‖ ^ 2 / 2) = √(edgeGram l).det * orthantMass (edgeGram l) := by
    rw [himg, (PiLp.volume_preserving_toLp (Fin 4)).setIntegral_image_emb
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding,
      integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_orthant
        (fun c _ => L.hasFDerivWithinAt) hinj.injOn]
    rw [← hdet, Real.sqrt_sq_eq_abs, orthantMass, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_orthant fun c _ => ?_
    rw [show ContinuousLinearMap.det L = M.det from LinearMap.det_toLin' M, smul_eq_mul, quadGauss,
      hLapply, ← hMM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  -- and in polar coordinates
  set s : Set (Metric.sphere (0 : E4) 1) := {x | (x : E4) ∈ K}
  have hs : MeasurableSet s := measurable_subtype_coe hKmeas
  have hscale : ∀ x : E4, x ≠ 0 → (‖x‖⁻¹ • x ∈ K ↔ x ∈ K) := fun x hx => by
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine ⟨fun ⟨c, hc, e⟩ => ⟨fun i => ‖x‖ * c i, fun i => mul_nonneg hn.le (hc i), ?_⟩,
      fun ⟨c, hc, e⟩ => ⟨fun i => ‖x‖⁻¹ * c i, fun i => mul_nonneg (inv_nonneg.2 hn.le) (hc i), ?_⟩⟩
    · simp only [mul_smul, ← Finset.smul_sum, ← e, smul_inv_smul₀ hn.ne']
    · simp only [mul_smul, ← Finset.smul_sum, ← e]
  have hpolar : ∫ x in K, Real.exp (-‖x‖ ^ 2 / 2) =
      ((volume : Measure E4).toSphere s).toReal * 2 := by
    have hmp := (volume : Measure E4).measurePreserving_homeomorphUnitSphereProd
    have hrad : ∫ r : Ioi (0 : ℝ), Real.exp (-(r : ℝ) ^ 2 / 2) ∂Measure.volumeIoiPow 3 = 2 := by
      rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun r => ENNReal.ofReal_lt_top)]
      refine Eq.trans ?_ ((integral_subtype_comap measurableSet_Ioi
        fun r : ℝ => r ^ 3 * Real.exp (-r ^ 2 / 2)).trans integral_cube_mul_exp)
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      simp [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) 3)]
    rw [← integral_indicator hKmeas, ← setIntegral_univ,
      ← setIntegral_congr_set (s := ({0}ᶜ : Set E4)) (by
        rw [Filter.eventuallyEq_set]
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E4))] with x hx
        simpa using hx),
      ← integral_subtype_comap (measurableSet_singleton _).compl]
    rw [show (fun x : ({0}ᶜ : Set E4) => K.indicator (fun x => Real.exp (-‖x‖ ^ 2 / 2)) (x : E4)) =
      fun x => (fun q : Metric.sphere (0 : E4) 1 × Ioi (0 : ℝ) =>
        s.indicator (fun _ => (1 : ℝ)) q.1 * Real.exp (-(q.2 : ℝ) ^ 2 / 2))
        (homeomorphUnitSphereProd E4 x) by
        funext ⟨x, hx⟩
        by_cases hK : x ∈ K
        · simp [hK, s, hscale x hx]
        · simp [hK, s, hscale x hx],
      hmp.integral_comp (Homeomorph.measurableEmbedding _) (fun q : _ × Ioi (0 : ℝ) =>
        s.indicator (fun _ => (1 : ℝ)) q.1 * Real.exp (-(q.2 : ℝ) ^ 2 / 2))]
    rw [integral_prod_mul (fun x => s.indicator (fun _ => (1 : ℝ)) x)
      (fun r : Ioi (0 : ℝ) => Real.exp (-(r : ℝ) ^ 2 / 2)), integral_indicator_const _ hs]
    simp [hrad, Measure.real]
  rw [sphericalVolume, gaussVolume]
  change ((volume : Measure E4).toSphere s).toReal = _
  linarith

end QuantumGroup.SixJAsymptotic
