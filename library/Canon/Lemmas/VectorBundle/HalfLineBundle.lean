/-
A real line bundle over the two-point space with two charts that differ by the factor 1/2.
-/
import Canon.Lemmas.VectorBundle.FrameChart

/-!
# A line bundle with a transition that is not the identity

Over the discrete two-point space `Bool`, the vector bundle core `Bundle.halfLineCore` has one
chart at each point, both defined over the whole space; the chart at `true` is half the chart
at `false`. The bundle is trivial, but its two charts differ, which makes it a test case for
constructions that depend on the chart at a point: the matrix of the transition from the
chart at `false` to the chart at `true`, read in any basis of the model fibre, is `1/2`.
-/

open Bundle Set
open scoped Matrix

namespace Bundle

/-- The line bundle over the two-point space with one chart at each point, both defined over
the whole space; the transition from the chart at `i` to the chart at `j` multiplies by the
quotient of the weights of `j` and `i`, where `true` has weight `1` and `false` weight `2`. -/
noncomputable def halfLineCore : VectorBundleCore ℝ Bool ℝ Bool where
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt b := b
  mem_baseSet_at _ := mem_univ _
  coordChange i j _ :=
    ((if j then (1 : ℝ) else 2) / (if i then (1 : ℝ) else 2)) • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i _ _ v := by
    cases i <;> simp
  continuousOn_coordChange _ _ := continuousOn_const
  coordChange_comp i j k _ _ v := by
    cases i <;> cases j <;> cases k <;> simp

/-- Every point lies in the base set of each of the two charts of `halfLineCore`. -/
theorem mem_baseSet_trivializationAt_halfLineCore (x b : Bool) :
    b ∈ (trivializationAt ℝ halfLineCore.Fiber x).baseSet :=
  mem_univ b

/-- In the bundle `halfLineCore`, the transition from the chart at `false` to the chart at
`true` is multiplication by `1/2`. -/
theorem coordChangeL_halfLineCore (b : Bool) (v : ℝ) :
    Trivialization.coordChangeL ℝ (trivializationAt ℝ halfLineCore.Fiber false)
      (trivializationAt ℝ halfLineCore.Fiber true) b v = (1 / 2 : ℝ) • v := by
  rw [halfLineCore.trivializationAt_coordChange_eq ⟨mem_univ _, mem_univ _⟩]
  simp only [halfLineCore, smul_apply, ContinuousLinearMap.id_apply, if_true]
  rfl

/-- In the bundle `halfLineCore`, the matrix of the transition from the chart at `false` to the
chart at `true`, read in any basis of the model fibre, multiplies every vector by `1/2`. -/
theorem toGL_coordChangeL_halfLineCore_mulVec (σ : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ)) (b : Bool)
    (u : Fin 1 → ℝ) :
    ((FrameBundle.toGL 1 ((σ.symm.trans
      (Trivialization.coordChangeL ℝ (trivializationAt ℝ halfLineCore.Fiber false)
        (trivializationAt ℝ halfLineCore.Fiber true) b).toLinearEquiv).trans σ) : GL (Fin 1) ℝ) :
      Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u = (1 / 2 : ℝ) • u := by
  rw [FrameBundle.toGL_mulVec]
  change σ (Trivialization.coordChangeL ℝ (trivializationAt ℝ halfLineCore.Fiber false)
    (trivializationAt ℝ halfLineCore.Fiber true) b (σ.symm u)) = _
  rw [coordChangeL_halfLineCore, map_smul, LinearEquiv.apply_symm_apply]

/-- In the bundle `halfLineCore`, the matrix of the transition from the chart at `false` to the
chart at `true`, read in any basis of the model fibre, has determinant `1/2`. -/
theorem det_toGL_coordChangeL_halfLineCore (σ : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ)) (b : Bool) :
    ((FrameBundle.toGL 1 ((σ.symm.trans
      (Trivialization.coordChangeL ℝ (trivializationAt ℝ halfLineCore.Fiber false)
        (trivializationAt ℝ halfLineCore.Fiber true) b).toLinearEquiv).trans σ) : GL (Fin 1) ℝ) :
      Matrix (Fin 1) (Fin 1) ℝ).det = 1 / 2 := by
  have h1 := congrFun (toGL_coordChangeL_halfLineCore_mulVec σ b (fun _ => 1)) 0
  rw [Matrix.det_fin_one]
  simpa [Matrix.mulVec, dotProduct] using h1

end Bundle
