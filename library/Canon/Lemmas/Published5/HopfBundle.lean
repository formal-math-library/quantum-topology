/-
The supermanifold of the complex line bundle of degree one on the sphere has no real form.
-/
import Canon.Lemmas.Published5.LineBundle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# The Hopf line bundle on the sphere

The eigenspaces of `x · σ` for the eigenvalue `1`, where `x` runs through the unit sphere of `ℝ³`
and `σ` are the Pauli matrices, form a complex line bundle of degree one up to sign.  The functions
on its supermanifold have no complex conjugation, so it is not the complexification of a real
supermanifold.

## Main definitions

* `Published5.HopfBundle.hopf x`: the projection to the eigenspace.
* `Published5.HopfBundle.hopfSupermanifold`: the supermanifold of the bundle.

## Main results

* `Published5.HopfBundle.eq_zero_of_eq_pow_mul`: functions without zeros on the plane do not differ
  by a power on the unit circle.
* `Published5.HopfBundle.isEmpty_conjugation`: there is no conjugation.
* `Published5.HopfBundle.not_iso_complexification`: the supermanifold is not a complexification.
-/

open Complex Set TopologicalSpace Module
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Published5.HopfBundle

open BundleReversal Complexification LineBundle RealForm SmoothExterior

/-- A function without zeros on the plane has a logarithm. -/
theorem exists_log {w : ℂ → ℂ} (hw : Continuous w) (hw0 : ∀ z, w z ≠ 0) :
    ∃ f : ℂ → ℂ, Continuous f ∧ ∀ z, exp (f z) = w z := by
  obtain ⟨f, ⟨-, hf⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (f := ⟨w, hw⟩) (a₀ := 0) (exp_log (hw0 0)) hw0
  exact ⟨f, f.continuous, congrFun hf⟩

/-- Two functions without zeros on the plane do not differ by a power on the unit circle. -/
theorem eq_zero_of_eq_pow_mul {u v : ℂ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hu0 : ∀ z, u z ≠ 0) (hv0 : ∀ z, v z ≠ 0) {n : ℕ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → v z = z ^ n * u z) : n = 0 := by
  obtain ⟨f, hf, hfu⟩ := exists_log hu hu0
  obtain ⟨g, hg, hgv⟩ := exists_log hv hv0
  let δ : ℝ → ℂ := fun t => g (exp (t * I)) - f (exp (t * I)) - n * (t * I)
  have hδ : Continuous δ := by fun_prop
  have h1 : ∀ t, exp (δ t) = 1 := fun t => by
    simp only [δ, exp_sub, hgv, hfu, h _ (norm_exp_ofReal_mul_I t), exp_nat_mul]
    field_simp [hu0, exp_ne_zero]
  have h2 : δ = fun _ => δ 0 := isCoveringMap_exp.eq_of_comp_eq hδ continuous_const
    (funext fun t => Subtype.ext ((h1 t).trans (h1 0).symm)) 0 rfl
  have h3 := congrFun h2 (2 * Real.pi)
  simp only [δ] at h3
  push_cast at h3
  rw [exp_two_pi_mul_I, zero_mul, exp_zero, mul_zero, sub_zero, sub_eq_self, mul_eq_zero] at h3
  simpa [Real.pi_ne_zero, I_ne_zero] using h3

/-- The unit sphere of `ℝ³`. -/
abbrev Sphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- A complex matrix as a continuous linear map. -/
abbrev ofMatrix (A : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin

/-- The projection to the eigenspace of `y · σ` for the eigenvalue `1`, for unit vectors `y`. -/
def projection (y : EuclideanSpace ℝ (Fin 3)) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ _ + (y 0 : ℂ) • ofMatrix !![0, 1; 1, 0] +
    (y 1 : ℂ) • ofMatrix !![0, -I; I, 0] + (y 2 : ℂ) • ofMatrix !![1, 0; 0, -1])

theorem ofMatrix_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (j : Fin 2) :
    ofMatrix A v j = A j 0 * v 0 + A j 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem projection_apply (y : EuclideanSpace ℝ (Fin 3)) (v : Fin 2 → ℂ) (j : Fin 2) :
    projection y v j = 2⁻¹ * (v j + y 0 * ofMatrix !![0, 1; 1, 0] v j +
      y 1 * ofMatrix !![0, -I; I, 0] v j + y 2 * ofMatrix !![1, 0; 0, -1] v j) :=
  rfl

theorem projection_apply_zero (y : EuclideanSpace ℝ (Fin 3)) (v : Fin 2 → ℂ) :
    projection y v 0 = 2⁻¹ * ((1 + y 2) * v 0 + (y 0 - I * y 1) * v 1) := by
  rw [projection_apply, ofMatrix_apply, ofMatrix_apply, ofMatrix_apply]
  simp
  ring

theorem projection_apply_one (y : EuclideanSpace ℝ (Fin 3)) (v : Fin 2 → ℂ) :
    projection y v 1 = 2⁻¹ * ((y 0 + I * y 1) * v 0 + (1 - y 2) * v 1) := by
  rw [projection_apply, ofMatrix_apply, ofMatrix_apply, ofMatrix_apply]
  simp
  ring

theorem contDiff_projection : ContDiff ℝ ∞ projection := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (y i : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h' : ∀ (i : Fin 3) (A : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)), ContDiff ℝ ∞
      fun y : EuclideanSpace ℝ (Fin 3) => (y i : ℂ) • A := fun i A => (h i).smul contDiff_const
  exact ContDiff.smul (f := fun _ => (2⁻¹ : ℂ)) contDiff_const
    (((contDiff_const.add (h' 0 _)).add (h' 1 _)).add (h' 2 _))

theorem sum_sq (x : Sphere) : (x.1 0 : ℂ) ^ 2 + (x.1 1 : ℂ) ^ 2 + (x.1 2 : ℂ) ^ 2 = 1 := by
  have h : ‖x.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) h

theorem projection_mul_self (x : Sphere) : projection x.1 * projection x.1 = projection x.1 := by
  ext v j
  change projection x.1 (projection x.1 v) j = projection x.1 v j
  have h := sum_sq x
  fin_cases j
  · simp only [Fin.zero_eta, projection_apply_zero, projection_apply_one]
    linear_combination (4⁻¹ * v 0) * h + (4⁻¹ * (x.1 1 : ℂ) ^ 2 * v 0) * (- I_sq)
  · simp only [Fin.mk_one, projection_apply_zero, projection_apply_one]
    linear_combination (4⁻¹ * v 1) * h + (4⁻¹ * (x.1 1 : ℂ) ^ 2 * v 1) * (- I_sq)

theorem finrank_range (x : Sphere) :
    finrank ℂ (LinearMap.range (projection x.1).toLinearMap) = 1 := by
  have hp : IsIdempotentElem (projection x.1).toLinearMap :=
    LinearMap.ext fun v => DFunLike.congr_fun (projection_mul_self x) v
  have h := (LinearMap.IsIdempotentElem.isProj_range _ hp).trace
  have ht : LinearMap.trace ℂ _ (projection x.1).toLinearMap = 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), Matrix.trace_fin_two,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change projection x.1 (Pi.basisFun ℂ (Fin 2) 0) 0 +
      projection x.1 (Pi.basisFun ℂ (Fin 2) 1) 1 = 1
    rw [projection_apply_zero, projection_apply_one]
    simp
    ring
  exact_mod_cast h.symm.trans ht

/-- The projections over the sphere. -/
def hopf (x : Sphere) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := projection x.1

theorem contMDiff_hopf : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ∞ hopf :=
  contDiff_projection.comp_contMDiff contMDiff_coe_sphere

/-- The sphere without the point of height `-ε`, for `ε = ±1`. -/
def hemisphere (ε : ℝ) : Opens Sphere :=
  ⟨{x | x.1 2 ≠ -ε}, isOpen_ne_fun (by fun_prop) continuous_const⟩

theorem contMDiff_coord (U : Opens Sphere) (i : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : U => (x.1.1 i : ℂ) :=
  (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).comp_contMDiff
      (contMDiff_coe_sphere.comp contMDiff_subtype_val)

/-- The section of the bundle given by a basis vector. -/
def frame (j : Fin 2) (x : Sphere) : Fin 2 → ℂ := hopf x (Pi.single j 1)

theorem frame_zero_apply (x : Sphere) :
    frame 0 x = ![2⁻¹ * (1 + (x.1 2 : ℂ)), 2⁻¹ * ((x.1 0 : ℂ) + I * (x.1 1 : ℂ))] :=
  funext fun i => by
    fin_cases i
    exacts [(projection_apply_zero _ _).trans (by simp), (projection_apply_one _ _).trans (by simp)]

theorem frame_one_apply (x : Sphere) :
    frame 1 x = ![2⁻¹ * ((x.1 0 : ℂ) - I * (x.1 1 : ℂ)), 2⁻¹ * (1 - (x.1 2 : ℂ))] :=
  funext fun i => by
    fin_cases i
    exacts [(projection_apply_zero _ _).trans (by simp), (projection_apply_one _ _).trans (by simp)]

theorem contMDiff_frame (U : Opens Sphere) (j i : Fin 2) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : U => frame j x.1 i :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).comp
    (ContinuousLinearMap.apply ℂ (Fin 2 → ℂ) (Pi.single j 1))).restrictScalars ℝ).contMDiff.comp
      (contMDiff_hopf.comp contMDiff_subtype_val)

/-- The point of the sphere over a complex number, in the projection from the point of height
`-ε`. -/
def point (ε : ℝ) (hε : ε ^ 2 = 1) (z : ℂ) : hemisphere ε :=
  ⟨⟨!₂[2 * z.re / (1 + normSq z), 2 * z.im / (1 + normSq z),
      ε * (1 - normSq z) / (1 + normSq z)], by
    have h : 1 + normSq z ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg z)).ne'
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (2 * z.re / (1 + normSq z)) ^ 2 + (2 * z.im / (1 + normSq z)) ^ 2 +
      (ε * (1 - normSq z) / (1 + normSq z)) ^ 2 = 1
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]
    linear_combination (1 - normSq z) ^ 2 * hε - 4 * normSq_apply z⟩, by
    have h : 1 + normSq z ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg z)).ne'
    intro h'
    change ε * (1 - normSq z) / (1 + normSq z) = -ε at h'
    rw [div_eq_iff h] at h'
    have h0 : ε = 0 := by linarith
    rw [h0] at hε
    norm_num at hε⟩

theorem continuous_point (ε : ℝ) (hε : ε ^ 2 = 1) : Continuous (point ε hε) := by
  have h : ∀ z, 1 + normSq z ≠ 0 := fun z =>
    (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg z)).ne'
  have hc : Continuous fun z => normSq z := continuous_normSq
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_const.mul continuous_re).div (continuous_const.add hc) h
  · exact (continuous_const.mul continuous_im).div (continuous_const.add hc) h
  · exact (continuous_const.mul (continuous_const.sub hc)).div (continuous_const.add hc) h

/-- The supermanifold of dimension `2|1` of the Hopf line bundle. -/
def hopfSupermanifold : Supermanifold.{0} ℂ :=
  reversal contMDiff_hopf projection_mul_self finrank_range

/-- **The functions on the supermanifold of the Hopf line bundle have no conjugation.** -/
theorem isEmpty_conjugation : IsEmpty (Conjugation hopfSupermanifold) := ⟨fun σ => by
  have hf : ∀ j x, hopf x (frame j x) = frame j x := fun j x =>
    DFunLike.congr_fun (projection_mul_self x) _
  have h0 : ∀ x : hemisphere 1, 1 + (x.1.1 2 : ℂ) ≠ 0 := fun x h => x.2 (by
    have := congrArg re h
    simp at this
    linarith)
  have h0' : ∀ x : hemisphere (-1), 1 - (x.1.1 2 : ℂ) ≠ 0 := fun x h => x.2 (by
    have := congrArg re h
    simp at this
    linarith)
  obtain ⟨g, hg, hσg, hg0⟩ := exists_conjugate_eq σ (U := hemisphere 1)
    (fun x => frame 0 x.1) (contMDiff_frame _ 0) (fun x => hf 0 x.1) 0 fun x => by
      simpa [frame_zero_apply] using h0 x
  obtain ⟨k, hk, hσk, hk0⟩ := exists_conjugate_eq σ (U := hemisphere (-1))
    (fun x => frame 1 x.1) (contMDiff_frame _ 1) (fun x => hf 1 x.1) 1 fun x => by
      simpa [frame_one_apply] using h0' x
  have hone : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hneg : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine two_ne_zero (eq_zero_of_eq_pow_mul (n := 2) (hg.continuous.comp (continuous_point 1 hone))
    (hk.continuous.comp (continuous_point (-1) hneg)) (fun z => hg0 _) (fun z => hk0 _)
    fun z hz => ?_)
  let W : Opens Sphere := hemisphere 1 ⊓ hemisphere (-1)
  let h : W → ℂ := fun x => ((x.1.1 0 : ℂ) - I * (x.1.1 1 : ℂ)) * (1 + (x.1.1 2 : ℂ))⁻¹
  have hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ h := by
    refine mul_contMDiff ((contMDiff_coord W 0).sub (mul_contMDiff contMDiff_const
      (contMDiff_coord W 1))) fun x => ?_
    exact ContDiffAt.comp_contMDiffAt (contDiffAt_inv ℝ (h0 ⟨x.1, x.2.1⟩))
      ((contMDiff_const.add (contMDiff_coord W 2)) x)
  have hst : ∀ y : W, frame 1 y.1 = h y • frame 0 y.1 := fun y => by
    have h2 := h0 ⟨y.1, y.2.1⟩
    have h3 := sum_sq y.1
    rw [frame_zero_apply, frame_one_apply]
    funext i
    fin_cases i
    · simp [h]
      field_simp
    · simp [h]
      field_simp
      linear_combination -h3 + (y.1.1 1 : ℂ) ^ 2 * I_sq
  have hN : normSq z = 1 := by rw [normSq_eq_norm_sq, hz, one_pow]
  have hpt : (point (-1) hneg z).1 = (point 1 hone z).1 := by
    refine Subtype.ext (WithLp.ofLp_injective 2 (funext fun i => ?_))
    fin_cases i
    · rfl
    · rfl
    · simp [point, hN]
  let y : W := ⟨(point 1 hone z).1, (point 1 hone z).2, hpt ▸ (point (-1) hneg z).2⟩
  have hy : h y = conj z := by
    have e0 : y.1.1 0 = z.re := by
      change 2 * z.re / (1 + normSq z) = z.re
      rw [hN]
      ring
    have e1 : y.1.1 1 = z.im := by
      change 2 * z.im / (1 + normSq z) = z.im
      rw [hN]
      ring
    have e2 : y.1.1 2 = 0 := by
      change 1 * (1 - normSq z) / (1 + normSq z) = 0
      rw [hN]
      ring
    simp only [h, e0, e1, e2]
    apply Complex.ext <;> simp
  have key := mul_eq_conj_mul σ hσg hσk inf_le_left inf_le_right hh hst y fun h' =>
    h0 ⟨y.1, y.2.1⟩ (by simpa [frame_zero_apply] using congrFun h' 0)
  rw [hy, conj_conj] at key
  have hzz : z * conj z = 1 := by rw [mul_conj, hN, ofReal_one]
  have hk' : k (point (-1) hneg z) = k ⟨y.1, y.2.2⟩ := congrArg k (Subtype.ext hpt)
  change k (point (-1) hneg z) = z ^ 2 * g ⟨y.1, y.2.1⟩
  rw [hk']
  linear_combination z * key - k ⟨y.1, y.2.2⟩ * hzz⟩

/-- **The supermanifold of the Hopf line bundle is not the complexification of a real
supermanifold.** -/
theorem not_iso_complexification {R : Supermanifold.{0}}
    (f : Supermanifold.Hom hopfSupermanifold (complexification R))
    (g : Supermanifold.Hom (complexification R) hopfSupermanifold) (hgf : g.comp f = .id _) :
    f.comp g ≠ .id _ := fun hfg =>
  isEmpty_conjugation.elim ((Conjugation.ofReal R).transport hgf hfg)

end Published5.HopfBundle
