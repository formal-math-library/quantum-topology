import Canon.Lemmas.Riemannian.Surgery.Harnack.Positivity
import Canon.Published3.Riemannian.CurvatureOperator

/-!
# Positive curvature operators

`TensorCalc.IsPosOperator` takes a four-tensor as a function of four indices. It agrees with
`Published3.Riemannian.IsPosCurvatureOperator`, which takes the four indices together.
-/

namespace Published3.Links.CurvatureOperator

variable {κ : Type*} [Fintype κ]

/-- A function of four indices is a positive curvature operator in the two senses at once. -/
theorem isPosOperator_iff (T : κ → κ → κ → κ → ℝ) :
    TensorCalc.IsPosOperator T ↔
      Riemannian.IsPosCurvatureOperator fun I => T (I 0) (I 1) (I 2) (I 3) := by
  refine ⟨fun h => ⟨⟨fun i j k l => h.antisymm j i k l, fun i j k l => h.pair k l i j⟩,
    fun φ hφ h0 => h.pos φ (fun b c => congrFun (congrFun hφ c) b) fun h' =>
      h0 (Matrix.ext h')⟩, fun h => ⟨⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩,
    fun U hU h0 => ?_⟩⟩
  · exact h.antisymm j i k l
  · have h1 := h.pair_symm
    have h2 := h.antisymm
    simp only [Matrix.cons_val] at h1 h2
    rw [← h1 i j k l, h2 l k i j, h1 i j l k]
  · exact h.pair_symm k l i j
  · exact h.pos U (Matrix.ext fun b c => hU c b) fun h' => h0 fun b c => congrFun (congrFun h' b) c

end Published3.Links.CurvatureOperator
