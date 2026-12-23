/-
The term of the identity map of the three-sphere.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereSpectrum
import Canon.Lemmas.InstantonFloer.StereographicDegree

/-!
# The identity of the three-sphere as a gauge transformation

The identity `q` of the three-sphere has `X a q = q u_a`, so for the left multiplication by `q`
the term `G⁻¹ σ(dG)` is the constant `R = ∑ a, σ a u_a`.  It is symmetric, `R² = 2 R + 3`, and
its eigenspace for three is the image of `w ↦ (w, i w, j w, k w)`.

## Main definitions

* `FarTopology.InstantonClosed.unitQuaternion`: the points of the sphere as quaternions.
* `FarTopology.InstantonClosed.rotationTerm`: the map `R`.

## Main results

* `FarTopology.InstantonClosed.gaugeTermAt_unitQuaternion`: the term is `R`.
* `FarTopology.InstantonClosed.exists_diagonalEmbed_of_eigen`: the eigenvectors for three.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- The points of the three-sphere as quaternions. -/
def unitQuaternion (p : RoundThree) : ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4))

/-- They form a gauge transformation. -/
theorem unitQuaternion_mem_gaugeGroup : unitQuaternion ∈ gaugeGroup RoundThree := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact ⟨Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp_contMDiff
    contMDiff_coe_sphere, fun p =>
    (Quaternion.linearIsometryEquivTuple.symm.norm_map _).trans (norm_eq_of_mem_sphere p)⟩

/-- The derivatives of the identity along the quaternion frame. -/
theorem frameDeriv_unitQuaternion (a : Fin 3) (p : RoundThree) :
    frameDeriv sphereModel.toFun a unitQuaternion p =
      unitQuaternion p * SingularInstanton.imUnit a := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  change frameDeriv sphereModel.toFun a (fun q : RoundThree =>
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (q : EuclideanSpace ℝ (Fin 4))) p = _
  rw [frameDeriv_clm_apply sphereModel.toFun a _
    ((contMDiff_coe_sphere p).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))]
  change Quaternion.linearIsometryEquivTuple.symm
    (mvfderiv (𝓡 3) Subtype.val p (quatFrame p (EuclideanSpace.single a 1))) = _
  rw [mvfderiv_coe_quatFrame, unitQuaternion]
  have hv : ∀ v : EuclideanSpace ℝ (Fin 4),
      (Quaternion.linearIsometryEquivTuple.symm v).re = v 0 ∧
        (Quaternion.linearIsometryEquivTuple.symm v).imI = v 1 ∧
        (Quaternion.linearIsometryEquivTuple.symm v).imJ = v 2 ∧
        (Quaternion.linearIsometryEquivTuple.symm v).imK = v 3 := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hv,
      imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;>
    fin_cases a <;>
    simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]

/-- The map `∑ a, σ a u_a`. -/
def rotationTerm : PairSpace →L[ℝ] PairSpace :=
  ∑ a, hessianSymbol a ∘L
    componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (SingularInstanton.imUnit a))

/-- The components of the image. -/
theorem rotationTerm_apply (v : PairSpace) : rotationTerm v =
    WithLp.toLp 2 ![
      -(SingularInstanton.imUnit 0 * v 1) - SingularInstanton.imUnit 1 * v 2 -
        SingularInstanton.imUnit 2 * v 3,
      SingularInstanton.imUnit 0 * v 0 + SingularInstanton.imUnit 1 * v 3 -
        SingularInstanton.imUnit 2 * v 2,
      -(SingularInstanton.imUnit 0 * v 3) + SingularInstanton.imUnit 1 * v 0 +
        SingularInstanton.imUnit 2 * v 1,
      SingularInstanton.imUnit 0 * v 2 - SingularInstanton.imUnit 1 * v 1 +
        SingularInstanton.imUnit 2 * v 0] := by
  ext k : 1
  fin_cases k <;> simp [rotationTerm, Fin.sum_univ_three, hessianSymbol] <;> abel

/-- The term of the left multiplication by the identity is the map `R` everywhere. -/
theorem gaugeTermAt_unitQuaternion (p : RoundThree) :
    gaugeTermAt hessianSymbol sphereModel.toFun (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (fun x => componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (unitQuaternion x)))
        (fun x => componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (unitQuaternion x)))) p =
      rotationTerm := by
  have hd : ∀ b, frameDeriv sphereModel.toFun b
      (fun x => componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (unitQuaternion x))) p =
      componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ]
        (unitQuaternion p * SingularInstanton.imUnit b)) := fun b => by
    rw [← frameDeriv_unitQuaternion]
    exact frameDeriv_clm_apply sphereModel.toFun b
      (componentMap ∘L ContinuousLinearMap.mul ℝ ℍ[ℝ])
      ((unitQuaternion_mem_gaugeGroup.1 p).mdifferentiableAt (by simp))
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [gaugeTermAt, rotationTerm, hd, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, map_sum, componentMap_hessianSymbol]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  ext k : 1
  simp [← mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    unitQuaternion_mem_gaugeGroup.2 p]

/-- The map is symmetric. -/
theorem inner_rotationTerm (v w : PairSpace) : ⟪rotationTerm v, w⟫ = ⟪v, rotationTerm w⟫ := by
  simp only [rotationTerm, FunLike.coe_sum, Finset.sum_apply, sum_inner, inner_sum,
    ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ x y : PairSpace,
      ⟪componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (SingularInstanton.imUnit a)) x, y⟫ =
        -⟪x, componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (SingularInstanton.imUnit a)) y⟫ := by
    intro x y
    simp only [PiLp.inner_apply, componentMap_apply, ContinuousLinearMap.mul_apply',
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, imUnit_re]
    ring
  rw [inner_hessianSymbol, h, componentMap_hessianSymbol, neg_neg]

/-- The relation `R² = 2 R + 3`. -/
theorem rotationTerm_rotationTerm (v : PairSpace) :
    rotationTerm (rotationTerm v) = (2 : ℝ) • rotationTerm v + (3 : ℝ) • v := by
  simp only [rotationTerm_apply]
  ext k
  all_goals
    fin_cases k <;>
      simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      ring

/-- The map less one doubles the norm. -/
theorem norm_rotationTerm_sub (v : PairSpace) : ‖rotationTerm v - v‖ = 2 * ‖v‖ := by
  have h : ‖rotationTerm v - v‖ ^ 2 = (2 * ‖v‖) ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, inner_rotationTerm,
      rotationTerm_rotationTerm, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- An eigenvalue of the map is minus one or three. -/
theorem eigenvalue_rotationTerm {v : PairSpace} {μ : ℝ} (h : rotationTerm v = μ • v) (hv : v ≠ 0) :
    μ = -1 ∨ μ = 3 := by
  have h1 := rotationTerm_rotationTerm v
  rw [h, map_smul, h, smul_smul, smul_smul, ← add_smul] at h1
  have h2 := smul_left_injective ℝ hv h1
  have h3 : (μ + 1) * (μ - 3) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact Or.inl (eq_neg_of_add_eq_zero_left h4)
  · exact Or.inr (sub_eq_zero.1 h4)

/-- The vectors `(w, i w, j w, k w)`. -/
def diagonalEmbed : ℍ[ℝ] →ₗ[ℝ] PairSpace where
  toFun w := WithLp.toLp 2 ![w, SingularInstanton.imUnit 0 * w, SingularInstanton.imUnit 1 * w,
    SingularInstanton.imUnit 2 * w]
  map_add' w w' := by ext k : 1; fin_cases k <;> simp [mul_add]
  map_smul' c w := by ext k : 1; fin_cases k <;> simp

/-- The embedding is injective. -/
theorem injective_diagonalEmbed : Function.Injective diagonalEmbed := fun w w' h => by
  simpa [diagonalEmbed] using congrArg (fun v : PairSpace => v 0) h

/-- These vectors are eigenvectors for three. -/
theorem rotationTerm_diagonalEmbed (w : ℍ[ℝ]) :
    rotationTerm (diagonalEmbed w) = (3 : ℝ) • diagonalEmbed w := by
  rw [rotationTerm_apply]
  ext k
  all_goals
    fin_cases k <;>
      simp [diagonalEmbed, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      ring

/-- An eigenvector for three is such a vector. -/
theorem exists_diagonalEmbed_of_eigen {v : PairSpace} (h : rotationTerm v = (3 : ℝ) • v) :
    ∃ w, diagonalEmbed w = v := by
  have h1 : diagonalEmbed (v 0 - SingularInstanton.imUnit 0 * v 1 -
      SingularInstanton.imUnit 1 * v 2 - SingularInstanton.imUnit 2 * v 3) =
      rotationTerm v + v := by
    rw [rotationTerm_apply]
    ext k
    all_goals
      fin_cases k <;>
        simp [diagonalEmbed, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
        ring
  refine ⟨(1 / 4 : ℝ) • (v 0 - SingularInstanton.imUnit 0 * v 1 -
    SingularInstanton.imUnit 1 * v 2 - SingularInstanton.imUnit 2 * v 3), ?_⟩
  rw [map_smul, h1, h]
  module

end FarTopology.InstantonClosed
