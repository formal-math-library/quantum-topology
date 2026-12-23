/-
The first Pontryagin number of the projective plane.
-/
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.Pontryagin.PlaneEmbedding
import Canon.Lemmas.Manifold.Pontryagin.PlaneProjection

/-!
# The first Pontryagin number of the projective plane

An affine chart misses a null set, and there the Pontryagin form of the tangent data is
`-6 / 8π²` times the real part of the alternating sum of `tr (p dp dp dp dp)`, whose integral is
`-4π²`. So the integral over the plane with its complex orientation is three.

## Main results

* `Manifold.PlaneProjection.integral_tangentData_form`: the integral is three.
* `Manifold.PlaneProjection.exists_tangentData_integral_eq_three`: such data exist.
-/

open Matrix MeasureTheory Module Kirby Set
open Kirby.ProjectivePlane (chartInv chartFun index affine)
open Kirby.ProjectivePlane renaming vec → affVec
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace Manifold.PlaneProjection

/-- Four-space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- The fibre of the trivial bundle. -/
private abbrev F₃ := Fin 3 → Fin 3 → ℂ

/-- In the chart with last coordinate one the embedding is the projection. -/
theorem of_embedding_chartInv (z : E₄) : of (embedding (chartInv 2 z)) = projection z := by
  rw [of_embedding_eq, projection]
  simp [affineVec, Complex.mul_conj']

/-- The projection is idempotent. -/
theorem projection_mul_self (x : E₄) : projection x * projection x = projection x := by
  have hS := sum_norm_sq_affineVec_ne_zero x
  rw [projection, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, star_dotProduct_affineVec,
    vecMulVec_smul, smul_smul]
  congr 1
  field_simp

/-- The derivative of the projection is tangent to the idempotents. -/
theorem projection_mul_deriv_add (x a : E₄) :
    projection x * projectionDeriv x a + projectionDeriv x a * projection x =
      projectionDeriv x a := by
  have hS := sum_norm_sq_affineVec_ne_zero x
  have ha : star (normalVec x a) ⬝ᵥ affineVec x = 0 := by
    rw [star_dotProduct, star_dotProduct_normalVec, star_zero]
  have h : projectionDeriv x a * projection x = ((∑ i, ‖affineVec x i‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      vecMulVec (normalVec x a) (star (affineVec x)) := by
    rw [projection, projectionDeriv_eq, smul_mul_smul_comm, Matrix.add_mul,
      vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, ha, star_dotProduct_affineVec, zero_smul,
      vecMulVec_zero, add_zero, vecMulVec_smul, smul_smul]
    congr 1
    field_simp
  rw [projection_mul_deriv, h, projectionDeriv_eq, smul_add, add_comm]

/-- The derivative of the embedding in the chart is the derivative of the projection. -/
theorem of_chartDeriv (z u : E₄) : of (chartDeriv 2 z u) = projectionDeriv z u := by
  ext a b
  let L : F₃ →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℂ) a)
  have h := (L.hasFDerivAt.comp z
    ((contDiff_embedding_chartInv 2).differentiable (by simp) z).hasFDerivAt).fderiv
  rw [projectionDeriv, of_apply, of_apply,
    show (fun y => projection y a b) = L ∘ (embedding ∘ chartInv 2) from
      funext fun y => (congrFun₂ (of_embedding_chartInv y).symm a b), h]
  rfl

/-- The derivative of the family of tangent projectors in the chart. -/
theorem fderiv_tangentProjector (z u : E₄) :
    fderiv ℝ (fun y => tangentProjector (of (embedding (chartInv 2 y)))) z u =
      tangentProjectorDeriv (projection z) (projectionDeriv z u) := by
  have hP : HasFDerivAt (fun y => embedding (chartInv 2 y)) (chartDeriv 2 z) z :=
    ((contDiff_embedding_chartInv 2).differentiable (by simp) z).hasFDerivAt
  have e : (fun y => tangentProjector (of (embedding (chartInv 2 y)))) =
      fun y => sandwichL (of.symm 1 - embedding (chartInv 2 y)) (embedding (chartInv 2 y)) := by
    funext y
    rw [sandwichL_apply, tangentProjector]
    rfl
  rw [e, ((sandwichL : F₃ →L[ℝ] F₃ →L[ℝ] _).hasFDerivAt_of_bilinear
    (hP.const_sub (of.symm 1)) hP).fderiv]
  show sandwichL (of.symm 1 - embedding (chartInv 2 z)) (chartDeriv 2 z u) +
    sandwichL (-chartDeriv 2 z u) (embedding (chartInv 2 z)) = _
  rw [map_neg, _root_.neg_apply, sandwichL_apply, sandwichL_apply,
    of_chartDeriv, of_embedding_chartInv, ← sub_eq_add_neg, tangentProjectorDeriv,
    ← of_sub_of, Equiv.apply_symm_apply, of_embedding_chartInv]

/-- The points outside an affine chart form a null set in every chart. -/
theorem addHaar_compl_range_chartInv (μ : Measure E₄) [μ.IsAddHaarMeasure] (j : Fin 3) :
    μ {y | chartInv j y ∉ range (chartInv 2)} = 0 := by
  have hsub : {y | chartInv j y ∉ range (chartInv 2)} ⊆
      {y | affVec j (toR4.symm y) 2 = 0} := fun y hy => by
    by_contra h
    exact hy ⟨_, ProjectivePlane.chartInv_chartFun (ProjectivePlane.mk_mem_affine.2 h)⟩
  refine measure_mono_null hsub ?_
  rcases Fin.eq_self_or_eq_succAbove j 2 with hj | ⟨k, hk⟩
  · simp [← hj, ProjectivePlane.vec_self]
  · let L : E₄ →ₗ[ℝ] ℂ :=
      { toFun := fun y => ![(toR4.symm y).1, (toR4.symm y).2] k
        map_add' := fun y y' => by fin_cases k <;> simp
        map_smul' := fun r y => by fin_cases k <;> simp }
    have hL : {y | affVec j (toR4.symm y) 2 = 0} = (L.ker : Set E₄) := by
      ext y
      rw [hk]
      simp [L, ProjectivePlane.vec_succAbove]
    rw [hL]
    refine Measure.addHaar_submodule μ _ fun htop => one_ne_zero (α := ℂ) ?_
    have h1 : L (toR4 (1, 1)) = 1 := by
      show ![(toR4.symm (toR4 (1, 1))).1, (toR4.symm (toR4 (1, 1))).2] k = 1
      rw [ContinuousLinearEquiv.symm_apply_apply]
      fin_cases k <;> rfl
    rw [← h1]
    exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)

/-- The differential of a composite with a map out of four-space. -/
theorem mfderiv_apply_mfderiv {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M → V}
    {f : E₄ → M} {h : E₄ → V} {z : E₄} (hg : MDifferentiableAt J 𝓘(ℝ, V) g (f z))
    (hf : MDifferentiableAt 𝓘(ℝ, E₄) J f z) (hh : g ∘ f = h) (u : E₄) :
    mfderiv J 𝓘(ℝ, V) g (f z) (mfderiv 𝓘(ℝ, E₄) J f z u) = fderiv ℝ h z u := by
  subst hh
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hg hf]
  rfl

/-- The differential of the projector along the chart. -/
theorem mfderiv_projector_chartInv (z u : E₄) :
    mfderiv (𝓡 4) 𝓘(ℝ, F₃ →L[ℝ] F₃) tangentData.projector (chartInv 2 z)
        (mfderiv 𝓘(ℝ, E₄) (𝓡 4) (chartInv 2) z u) =
      tangentProjectorDeriv (projection z) (projectionDeriv z u) :=
  (mfderiv_apply_mfderiv (h := fun y => tangentProjector (of (embedding (chartInv 2 y))))
    ((tangentData.contMDiff_projector _).mdifferentiableAt (by simp))
    (((ProjectivePlane.contMDiff_chartInv 2) z).mdifferentiableAt (by simp))
    (funext fun y => tangentData_projector _) u).trans (fderiv_tangentProjector z u)

/-- The Pontryagin form of the data in the chart, with the sign of the coordinate frame. -/
theorem frameSign_smul_form_chartInv (z : E₄) (h4 : 4 = finrank ℝ E₄)
    {b : Basis (Fin (finrank ℝ E₄)) ℝ E₄}
    (hb : b = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex (finCongr h4)) :
    frameSign (ProjectivePlane.orientation.toFun (chartInv 2 z))
        (fun i => mfderiv 𝓘(ℝ, E₄) (𝓡 4) (chartInv 2) z (b i)) •
      tangentData.form (chartInv 2 z)
        (fun i => mfderiv 𝓘(ℝ, E₄) (𝓡 4) (chartInv 2) z (b (Fin.cast h4 i))) =
    -(6 / (8 * π ^ 2)) * (chernDensity z).re := by
  have hsign : frameSign (ProjectivePlane.orientation.toFun (chartInv 2 z))
      (fun i => mfderiv 𝓘(ℝ, E₄) (𝓡 4) (chartInv 2) z (b i)) = 1 := by
    obtain ⟨A, hA, hAo⟩ := ProjectivePlane.preservesAt_chartInv 2 z
    have key : ∀ {m : ℕ} (hm : m = m)
        (e : _root_.Orientation ℝ (TangentSpace (𝓡 4) (chartInv 2 z)) (Fin m)),
        _root_.Orientation.reindex ℝ _ (finCongr hm) e = e := fun hm e => by simp
    refine (congrArg₂ frameSign ((key _ _).symm.trans hAo).symm
      (funext fun i => (hA (b i)).symm)).trans ((frameSign_map A _ fun i => b i).trans ?_)
    subst hb
    exact frameSign_basis_of_eq (Basis.orientation_reindex _ _)
  rw [hsign, one_smul]
  show -(1 / (8 * π ^ 2)) * idemForm (clmTrace F₃) (tangentData.projector (chartInv 2 z))
    (fun i => mfderiv (𝓡 4) 𝓘(ℝ, F₃ →L[ℝ] F₃) tangentData.projector (chartInv 2 z)
      (mfderiv 𝓘(ℝ, E₄) (𝓡 4) (chartInv 2) z (b (Fin.cast h4 i)))) = _
  have hbv : ∀ i, b (Fin.cast h4 i) = EuclideanSpace.single i 1 := fun i => by
    simp [hb]
  simp only [mfderiv_projector_chartInv, hbv, tangentData_projector, of_embedding_chartInv]
  rw [idemForm_tangentProjector (h := fun A B => (projection z * A * B * projection z).trace)
    (projection_mul_self z) (trace_projection z) (fun i => projection_mul_deriv_add z _)
    fun i j => by
      simp only [projection_mul_deriv_mul_deriv, smul_mul, projection_mul_self, trace_smul,
        trace_projection, smul_eq_mul, mul_one]]
  rw [chernDensity, altSum, Complex.re_sum]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
  ring

/-- **The first Pontryagin number of the projective plane is three.** -/
theorem integral_tangentData_form :
    integral (𝓡 4) ProjectivePlane.orientation tangentData.form = 3 := by
  have h4 : 4 = finrank ℝ E₄ := finrank_euclideanSpace_fin.symm
  set b : Basis (Fin (finrank ℝ E₄)) ℝ E₄ :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex (finCongr h4) with hb
  have hvol : b.addHaar = (volume : Measure E₄) := by
    rw [hb, Basis.addHaar_def, Basis.parallelepiped_reindex, ← Basis.addHaar_def,
      OrthonormalBasis.addHaar_eq_volume]
  have hd : ∀ z : E₄, MDifferentiableAt (𝓡 4) (𝓡 4) (chartInv 2) z := fun z =>
    ((ProjectivePlane.contMDiff_chartInv 2) z).mdifferentiableAt (by simp)
  have hnull : ∀ x : ProjectivePlane, b.addHaar {y | y ∈ (extChartAt (𝓡 4) x).target ∧
      tangentData.form ((extChartAt (𝓡 4) x).symm y) ≠ 0 ∧
        (extChartAt (𝓡 4) x).symm y ∉ chartInv 2 '' univ} = 0 := fun x => by
    refine measure_mono_null (fun y hy => ?_)
      (addHaar_compl_range_chartInv b.addHaar (index x))
    have h := hy.2.2
    rw [image_univ] at h
    exact h
  rw [integral_eq_setIntegral_of_null (𝓡 4) ProjectivePlane.orientation
    (tangentData.isSmoothForm_form.continuousInCharts (𝓡 4)) h4 b MeasurableSet.univ
    (fun z _ => hd z)
    (fun z _ w _ h => by
      rw [← ProjectivePlane.chartFun_chartInv 2 z, h, ProjectivePlane.chartFun_chartInv])
    hnull, setIntegral_univ, hvol]
  simp only [frameSign_smul_form_chartInv _ h4 hb]
  rw [integral_const_mul]
  have hre : ∫ z : E₄, (chernDensity z).re = -4 * π ^ 2 := by
    have h := integral_re (𝕜 := ℂ) integrable_chernDensity
    rw [integral_chernDensity] at h
    simpa [pow_two] using h
  rw [hre]
  field_simp
  ring

/-- **Tangent data of the projective plane with Pontryagin number three exist.** -/
theorem exists_tangentData_integral_eq_three :
    ∃ D : TangentData (𝓡 4) ProjectivePlane F₃,
      integral (𝓡 4) ProjectivePlane.orientation D.form = 3 :=
  ⟨tangentData, integral_tangentData_form⟩

end Manifold.PlaneProjection

end
