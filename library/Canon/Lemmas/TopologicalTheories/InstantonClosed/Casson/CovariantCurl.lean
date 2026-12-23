/-
The covariant curl is linear.
-/
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear

/-!
# The covariant curl is linear
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

variable {e} {A b b' : Form M} {x y : M} {U V : Set M}

variable {Z : Type*} [TopologicalSpace Z] {γ : Z → M} {v v' : Z → ℍ[ℝ]}

/-- The covariant curl is linear on forms. -/
theorem starCovCurl_add_smul (hb : IsConnection b) (hb' : IsConnection b') (r : ℝ) (a : Fin 3)
    (z : M) : starCovCurl e A (b + r • b') a z =
      starCovCurl e A b a z + r • starCovCurl e A b' a z := by
  have hd : ∀ i k, e.deriv i ((b + r • b') k) z = e.deriv i (b k) z + r • e.deriv i (b' k) z := by
    intro i k
    have h' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (b' k) z :=
      ((hb' k).1 z).mdifferentiableAt (by simp)
    rw [← e.deriv_const_smul i r h']
    exact e.deriv_fun_add i (((hb k).1 z).mdifferentiableAt (by simp)) (h'.const_smul r)
  simp only [starCovCurl, hd]
  simp only [Pi.add_apply, Pi.smul_apply, Ring.lie_def, smul_add,
    Finset.sum_add_distrib, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
    Finset.smul_sum, smul_comm r]
  abel

end FarTopology.InstantonClosed.Casson

end
