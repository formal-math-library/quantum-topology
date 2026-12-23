/-
The norm and the covariant derivatives of the round cylinder in its coordinates.
-/
import Canon.Lemmas.Links3.Riemannian.CovariantNorm
import Canon.Lemmas.Riemannian.Surgery.Metric.NeckControl
import Canon.Published3.RicciFlow.Neck

/-!
# Covariant derivatives on the round cylinder

The homotheties of the coordinates are isometries of the round cylinder. So the norms of the
covariant derivatives of a tensor field on the cylinder are comparable, with constants that do not
depend on the point, with the norms of the derivatives of its components times powers of the radius.

* `Published3.RicciFlow.tensorNormSq_roundCylinder`: the norm of a tensor.
* `Published3.RicciFlow.tensorNormSq_homothety`: homotheties preserve the norms of covariant
  derivatives.
-/

open Finset
open Riemannian (christoffel)
open scoped ContDiff Topology RealInnerProductSpace

namespace Published3.RicciFlow

open Published3.Riemannian

variable {n m k : ℕ} {y : EuclideanSpace ℝ (Fin n)}

/-- The inverse metric of the round cylinder. -/
theorem inverseMetric_roundCylinder (hy : y ≠ 0) :
    inverseMetric roundCylinder y = (‖y‖ ^ 2 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h0 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  have h1 : ‖y‖ ^ 2 / 2 * (2 / ‖y‖ ^ 2) = 1 := by field_simp
  simp [roundCylinder, Matrix.one_apply, innerSL_apply_apply ℝ, EuclideanSpace.inner_single_left,
    h1]

/-- The norm of a tensor on the round cylinder. -/
theorem tensorNormSq_roundCylinder (hy : y ≠ 0) (S : CovariantTensor n m) :
    tensorNormSq roundCylinder S y = (‖y‖ ^ 2 / 2) ^ m * ∑ I, S I y ^ 2 := by
  classical
  have h (I J : Fin m → Fin n) : ∏ s, inverseMetric roundCylinder y (I s) (J s) =
      if I = J then (‖y‖ ^ 2 / 2) ^ m else 0 := by
    rw [inverseMetric_roundCylinder hy]
    split_ifs with hIJ
    · simp [hIJ, div_pow]
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hIJ
      exact prod_eq_zero (mem_univ s) (by simp [hs])
  simp only [tensorNormSq, tensorInner, h, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
    mul_sum, sq]

/-- The Christoffel symbols of the cylinder at the image of a point under a homothety. -/
theorem christoffel_roundCylinder_smul {c : ℝ} (hc : c ≠ 0) (hy : y ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) :
    christoffel roundCylinder y u v = c • christoffel roundCylinder (c • y) u v := by
  have h0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h (z : EuclideanSpace ℝ (Fin n)) (hz : z ≠ 0) : christoffel roundCylinder z u v =
      -(‖z‖ ^ 2)⁻¹ • (⟪z, u⟫ • v + ⟪z, v⟫ • u - ⟪u, v⟫ • z) :=
    _root_.Riemannian.MetricSurgery.christoffel_cylinder hz u v
  rw [h y hy, h _ (smul_ne_zero hc hy), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_left]
  simp only [smul_sub, smul_add, smul_smul]
  congr 1
  · congr 1 <;> congr 1 <;> field_simp
  · congr 1
    field_simp

/-- Homotheties preserve covariant derivatives on the cylinder. -/
theorem covariantDerivative_homothety {c : ℝ} (hc : c ≠ 0) {S S' : CovariantTensor n m} {l : ℕ}
    (h : ∀ z, z ≠ 0 → ∀ I, S' I z = c ^ l * S I (c • z)) (hy : y ≠ 0) (I : Fin (m + 1) → Fin n) :
    covariantDerivative roundCylinder S' I y =
      c ^ (l + 1) * covariantDerivative roundCylinder S I (c • y) := by
  have h1 (J : Fin m → Fin n) : S' J =ᶠ[𝓝 y] c ^ l • fun z => S J (c • z) :=
    (eventually_ne_nhds hy).mono fun z hz => h z hz J
  have h2 (J : Fin m → Fin n) (e : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (S' J) y e = c ^ (l + 1) * fderiv ℝ (S J) (c • y) e := by
    rw [(h1 J).fderiv_eq, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul]
    simp [pow_succ, mul_assoc]
  simp only [covariantDerivative, h2, h y hy, christoffel_roundCylinder_smul hc hy, mul_sub,
    mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- The covariant derivative of a multiple of the metric of the cylinder. -/
theorem covariantDerivative_mul_roundCylinder {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : CovariantTensor n 2} (hy : y ≠ 0) (hφ : DifferentiableAt ℝ φ y)
    (hS : ∀ᶠ z in 𝓝 y, ∀ I, S I z = φ z *
      roundCylinder z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1))
    (J : Fin 3 → Fin n) : covariantDerivative roundCylinder S J y =
      fderiv ℝ φ y (EuclideanSpace.single (J 0) 1) *
        roundCylinder y (EuclideanSpace.single (J 1) 1) (EuclideanSpace.single (J 2) 1) := by
  have hm : _root_.Riemannian.IsMetricOn (roundCylinder (E := EuclideanSpace ℝ (Fin n))) {0}ᶜ :=
    _root_.Riemannian.Neck.isMetricOn_cylinder
  have hd : DifferentiableAt ℝ roundCylinder y := (hm.contDiffAt hy).differentiableAt (by simp)
  have h1 := _root_.Riemannian.fderiv_eq_christoffel hm.symm (hm.isInvertible hy)
    (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (J 1) 1) (EuclideanSpace.single (J 2) 1)
  have h2 : fderiv ℝ (fun z => roundCylinder z (EuclideanSpace.single (J 1) 1)
      (EuclideanSpace.single (J 2) 1)) y (EuclideanSpace.single (J 0) 1) =
      fderiv ℝ roundCylinder y (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (J 1) 1)
        (EuclideanSpace.single (J 2) 1) := by
    rw [((hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ y)).clm_apply
      (hasFDerivAt_const _ y)).fderiv]
    simp
  have h3 (v w : EuclideanSpace ℝ (Fin n)) : roundCylinder y v w =
      ∑ a, v a * roundCylinder y (EuclideanSpace.single a 1) w := by
    conv_lhs => rw [← CovariantTensor.sum_smul_single v]
    simp
  have h5 (I : Fin 2 → Fin n) : S I =ᶠ[𝓝 y] fun z => φ z * roundCylinder z
    (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1) := hS.mono fun z hz => hz I
  have h6 : DifferentiableAt ℝ (fun z => roundCylinder z (EuclideanSpace.single (J 1) 1)
      (EuclideanSpace.single (J 2) 1)) y :=
    (hd.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  simp only [covariantDerivative, (h5 _).fderiv_eq, (h5 _).self_of_nhds, Fin.tail, Fin.sum_univ_two,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Function.update_self, ne_eq, one_ne_zero,
    not_false_eq_true, zero_ne_one, Function.update_of_ne]
  rw [fderiv_fun_mul hφ h6]
  simp only [add_apply, smul_apply, smul_eq_mul, mul_left_comm _ (φ y), ← Finset.mul_sum]
  rw [h2, h1, hm.symm y (EuclideanSpace.single (J 1) 1), h3, h3 (christoffel _ _ _ _)]
  simp only [hm.symm y (EuclideanSpace.single (J 1) 1)]
  ring

/-- Homotheties preserve the iterated covariant derivatives on the cylinder. -/
theorem iteratedCovariantDerivative_homothety {c : ℝ} (hc : c ≠ 0) {S S' : CovariantTensor n m}
    (h : ∀ z, z ≠ 0 → ∀ I, S' I z = c ^ m * S I (c • z)) (k : ℕ) :
    ∀ z, z ≠ 0 → ∀ I, iteratedCovariantDerivative roundCylinder S' k I z =
      c ^ (m + k) * iteratedCovariantDerivative roundCylinder S k I (c • z) := by
  induction k with
  | zero => exact h
  | succ k ih => exact fun z hz I => covariantDerivative_homothety hc ih hz I

/-- Homotheties preserve the norms of covariant derivatives on the cylinder. -/
theorem tensorNormSq_homothety {c : ℝ} (hc : c ≠ 0) {S S' : CovariantTensor n m}
    (h : ∀ z, z ≠ 0 → ∀ I, S' I z = c ^ m * S I (c • z)) (k : ℕ) (hy : y ≠ 0) :
    tensorNormSq roundCylinder (iteratedCovariantDerivative roundCylinder S' k) y =
      tensorNormSq roundCylinder (iteratedCovariantDerivative roundCylinder S k) (c • y) := by
  have h1 : ∑ I, iteratedCovariantDerivative roundCylinder S' k I y ^ 2 =
      (c ^ (m + k)) ^ 2 * ∑ I, iteratedCovariantDerivative roundCylinder S k I (c • y) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun I _ => by
      rw [iteratedCovariantDerivative_homothety hc h k y hy, mul_pow]
  rw [tensorNormSq_roundCylinder hy, tensorNormSq_roundCylinder (smul_ne_zero hc hy), h1, norm_smul,
    mul_pow ‖c‖, Real.norm_eq_abs, sq_abs]
  ring

/-- The derivatives of the composite with a homothety. -/
theorem norm_iteratedFDeriv_homothety {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ} (hc : c ≠ 0) {f : E → F} {y : E} {j : ℕ}
    (hf : ContDiffAt ℝ j f (c • y)) (a : ℝ) :
    ‖iteratedFDeriv ℝ j (fun z => a • f (c • z)) y‖ =
      |a| * (|c| ^ j * ‖iteratedFDeriv ℝ j f (c • y)‖) := by
  have h := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E)
    (Units.mk0 c hc)).iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
      (Set.mem_univ (c • y)) j
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have h1 : iteratedFDeriv ℝ j (fun z => f (c • z)) y = c ^ j • iteratedFDeriv ℝ j f (c • y) := by
    refine h.trans ?_
    ext v
    exact (iteratedFDeriv ℝ j f (c • y)).map_smul_univ (fun _ => c) v |>.trans (by simp)
  have h2 : ContDiffAt ℝ j (fun z => f (c • z)) y := hf.comp y (contDiff_const_smul c).contDiffAt
  rw [iteratedFDeriv_const_smul_apply' h2, h1, norm_smul, norm_smul, norm_pow, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- The size of a field of bilinear forms with its derivatives up to the order `k`, in the norms
that homotheties preserve. -/
noncomputable def scaledJetNorm (k : ℕ) (f : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i ∈ range (k + 1), ‖y‖ ^ (i + 2) * ‖iteratedFDeriv ℝ i f y‖

variable {f : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

/-- The components of a field of bilinear forms. -/
private noncomputable def components (f : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : CovariantTensor n 2 :=
  fun I z => f z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)

/-- A homothety moves a point to the unit sphere. -/
private theorem exists_unit (hf : ContDiffAt ℝ k f y) (hy : y ≠ 0) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (f' : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ), ‖u‖ = 1 ∧
      ContDiffAt ℝ k f' u ∧ (∀ i ≤ k, jetNorm i f' u = scaledJetNorm i f y) ∧
      ∀ i, tensorNormSq roundCylinder
          (iteratedCovariantDerivative roundCylinder (components f') i) u =
        tensorNormSq roundCylinder
          (iteratedCovariantDerivative roundCylinder (components f) i) y := by
  have hc : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc]
  have hcu : ‖y‖ • ‖y‖⁻¹ • y = y := smul_inv_smul₀ hc y
  have hd : ContDiffAt ℝ k (fun z => f (‖y‖ • z)) (‖y‖⁻¹ • y) :=
    ContDiffAt.comp (‖y‖⁻¹ • y) (hcu.symm ▸ hf) (contDiff_const_smul ‖y‖).contDiffAt
  refine ⟨‖y‖⁻¹ • y, fun z => ‖y‖ ^ 2 • f (‖y‖ • z), hu, hd.const_smul _, fun j hj =>
    sum_congr rfl fun i hi => ?_, fun i => ?_⟩
  · have hi : (i : WithTop ℕ∞) ≤ k := by
      exact_mod_cast (Nat.lt_succ_iff.1 (mem_range.1 hi)).trans hj
    rw [norm_iteratedFDeriv_homothety hc (hcu.symm ▸ hf.of_le hi), hcu, abs_pow, abs_norm]
    ring
  · exact (tensorNormSq_homothety hc (S := components f) (fun z _ I => rfl) i
      (norm_ne_zero_iff.1 (hu.symm ▸ one_ne_zero))).trans (by rw [hcu])

/-- The unit sphere. -/
private theorem mem_compl_of_mem_sphere {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere 0 1) : u ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  rintro rfl
  simp at hu

/-- **The covariant derivatives of a field of bilinear forms on the round cylinder are bounded by
the derivatives in its coordinates** in the norms that homotheties preserve. -/
theorem exists_sqrt_tensorNormSq_le_scaledJetNorm (n k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (f : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (S : CovariantTensor n 2),
      (∀ I z, S I z = f z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) →
        ∀ y, y ≠ 0 → ContDiffAt ℝ k f y →
          √(tensorNormSq roundCylinder (iteratedCovariantDerivative roundCylinder S k) y) ≤
            C * scaledJetNorm k f y := by
  obtain ⟨C, hC0, hC⟩ := exists_sqrt_tensorNormSq_le
    (_root_.Riemannian.Neck.isMetricOn_cylinder (E := EuclideanSpace ℝ (Fin n)))
    (isCompact_sphere 0 1) (fun u hu => mem_compl_of_mem_sphere hu) 2 k
  refine ⟨C * n ^ 2, by positivity, fun f S hS y hy hf => ?_⟩
  obtain rfl : S = components f := funext fun I => funext fun z => hS I z
  obtain ⟨u, f', hu, hf', h1, h2⟩ := exists_unit hf hy
  rw [← h2, ← h1 k le_rfl, mul_assoc]
  exact (hC u (by simpa using hu) _ fun I =>
    (hf'.clm_apply contDiffAt_const).clm_apply contDiffAt_const).trans
      (mul_le_mul_of_nonneg_left (tensorJetNorm_le_jetNorm hf') hC0)

/-- **The derivatives of a field of bilinear forms in the coordinates of the round cylinder are
bounded by its covariant derivatives.** -/
theorem exists_scaledJetNorm_le_sqrt_tensorNormSq (n k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (f : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (S : CovariantTensor n 2),
      (∀ I z, S I z = f z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) →
        ∀ y, y ≠ 0 → ContDiffAt ℝ k f y → scaledJetNorm k f y ≤ C * ∑ j ∈ range (k + 1),
          √(tensorNormSq roundCylinder (iteratedCovariantDerivative roundCylinder S j) y) := by
  obtain ⟨C, hC0, hC⟩ := exists_tensorJetNorm_le
    (_root_.Riemannian.Neck.isMetricOn_cylinder (E := EuclideanSpace ℝ (Fin n)))
    (isCompact_sphere 0 1) (fun u hu => mem_compl_of_mem_sphere hu) 2 k
  refine ⟨C, hC0, fun f S hS y hy hf => ?_⟩
  obtain rfl : S = components f := funext fun I => funext fun z => hS I z
  obtain ⟨u, f', hu, hf', h1, h2⟩ := exists_unit hf hy
  simp only [← h2]
  rw [← h1 k le_rfl]
  exact (jetNorm_le_tensorJetNorm_components hf').trans (hC u (by simpa using hu) _ fun I =>
    (hf'.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

end Published3.RicciFlow
