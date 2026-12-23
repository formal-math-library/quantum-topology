/-
The logarithmic derivative of a gauge transformation as a field of matrices, and regular values.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereCollapse
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.FrameJacobianIntegral

/-!
# Regular values of gauge transformations

A gauge transformation `g` is a map to the three-sphere; its differential in the frame and in the
frame `p i, p j, p k` of the sphere is the matrix of components of `g⁻¹ dg`.  By the theorem of
Sard some unit quaternion `v` is regular: at its preimages that matrix is invertible.  A constant
multiple moves `v` to `-1` and keeps the matrix; the conjugate negates it at the preimages of `-1`.

## Main definitions

* `FarTopology.InstantonClosed.logDerivMatrix`: the matrix of components of `g⁻¹ dg`.

## Main results

* `FarTopology.InstantonClosed.exists_regular_unit`: a regular value exists.
* `FarTopology.InstantonClosed.det_logDerivMatrix_star`: the sign of the conjugate.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Module MeasureTheory Manifold InstantonFloer.Closed SingularInstanton

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The components of `g⁻¹ (e b) g` in the imaginary units. -/
def logDerivMatrix (g : M → ℍ[ℝ]) (x : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun b c => ⟪imUnit c, star (g x) * e.deriv b g x⟫

/-- An imaginary quaternion is the combination of the imaginary units with its components. -/
theorem sum_inner_imUnit_smul (v : ℍ[ℝ]) (hv : v.re = 0) :
    ∑ c, ⟪imUnit c, v⟫ • imUnit c = v := by
  ext <;> simp [Fin.sum_univ_three, Quaternion.inner_def, hv, imUnit_re, imUnit_imI, imUnit_imJ,
    imUnit_imK]

/-- The derivatives of a gauge transformation from its matrix. -/
theorem deriv_eq_mul_sum_logDerivMatrix {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (b : Fin 3) (x : M) :
    e.deriv b g x = g x * ∑ c, logDerivMatrix e g x b c • imUnit c := by
  simp only [logDerivMatrix, Matrix.of_apply]
  rw [sum_inner_imUnit_smul _ (re_star_mul_deriv e hg b x), ← mul_assoc,
    mul_star_of_mem_gaugeGroup hg, one_mul]

/-- The entries of the matrix are smooth. -/
theorem contMDiff_logDerivMatrix {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (b c : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => logDerivMatrix e g x b c :=
  (innerSL ℝ (imUnit c)).contMDiff.comp
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp_contMDiff
      ((star_mem_gaugeGroup hg).1.prodMk_space (e.contMDiff_deriv b hg.1)))

/-- A constant factor on the left keeps the matrix. -/
theorem logDerivMatrix_const_mul {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {p : ℍ[ℝ]}
    (hp : ‖p‖ = 1) (x : M) :
    logDerivMatrix e (fun y => p * g y) x = logDerivMatrix e g x := by
  ext b c
  simp only [logDerivMatrix, Matrix.of_apply]
  rw [e.deriv_fun_mul b (p := fun _ => p) mdifferentiableAt_const
    (mdifferentiableAt_of_mem_gaugeGroup hg x),
    show e.deriv b (fun _ => p) x = 0 from frameDeriv_fun_const _ _ _ _]
  rw [zero_mul, add_zero, star_mul, mul_assoc, ← mul_assoc (star p), Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, hp]
  simp

/-- **The conjugate negates the determinant** at the preimages of `-1`. -/
theorem det_logDerivMatrix_star {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {x : M} (hx : g x = -1) :
    (logDerivMatrix e (fun y => star (g y)) x).det = -(logDerivMatrix e g x).det := by
  have h : logDerivMatrix e (fun y => star (g y)) x = -logDerivMatrix e g x := by
    ext b c
    simp only [logDerivMatrix, Matrix.of_apply, Matrix.neg_apply,
      deriv_star_of_mem_gaugeGroup e hg, hx]
    simp
  rw [h, Matrix.det_neg]
  simp [pow_succ]

/-- **Some unit quaternion is a regular value.** -/
theorem exists_regular_unit [T2Space M] [CompactSpace M] {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    ∃ v : ℍ[ℝ], ‖v‖ = 1 ∧ ∀ x, g x = v → (logDerivMatrix e g x).det ≠ 0 := by
  obtain ⟨y, hy, hreg⟩ := exists_regular_value_frameDeriv (e := e.toFun)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis e.isFrame (F := fun x => imPart (g x)) isOpen_univ
    (fun x _ => (imPart.contMDiff.comp hg.1) x) (Metric.isOpen_ball (x := 0) (ε := 1))
    (Metric.nonempty_ball.2 one_pos)
  rw [mem_ball_zero_iff] at hy
  have hy2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  set r := Real.sqrt (1 - ‖y‖ ^ 2) with hr
  have hr2 : r ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
  set v : ℍ[ℝ] := (r : ℍ[ℝ]) + ∑ c, y c • imUnit c with hv
  have hvc : v.re = r ∧ v.imI = y 0 ∧ v.imJ = y 1 ∧ v.imK = y 2 := by
    simp [hv, Fin.sum_univ_three, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  refine ⟨v, ?_, fun x hx h0 => ?_⟩
  · have h1 : ‖v‖ * ‖v‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', hvc.1, hvc.2.1, hvc.2.2.1,
        hvc.2.2.2]
      linarith
    nlinarith [norm_nonneg v]
  · have hFx : imPart (g x) = y := by
      ext c
      rw [imPart_apply, hx]
      fin_cases c <;> simp [Quaternion.inner_def, hvc, imUnit_re, imUnit_imI, imUnit_imJ,
        imUnit_imK]
    refine hreg x (mem_univ x) hFx ?_
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hsum : ∑ b, w b • e.deriv b g x = 0 := by
      simp only [deriv_eq_mul_sum_logDerivMatrix e hg, Finset.mul_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp only [mul_smul_comm, smul_smul, ← Finset.sum_smul]
      rw [show ∑ b, w b * logDerivMatrix e g x b c = 0 from congrFun hw0 c, zero_smul]
    have hdep : ∑ b, w b • frameDeriv e.toFun b (fun z => imPart (g z)) x = 0 := by
      simp only [frameDeriv_clm_apply e.toFun _ imPart (mdifferentiableAt_of_mem_gaugeGroup hg x),
        ← map_smul, ← map_sum]
      exact (congrArg imPart hsum).trans (map_zero imPart)
    by_contra hd
    exact hw (funext (Fintype.linearIndependent_iff.1
      (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hd)).1
      w hdep))

end FarTopology.InstantonClosed
