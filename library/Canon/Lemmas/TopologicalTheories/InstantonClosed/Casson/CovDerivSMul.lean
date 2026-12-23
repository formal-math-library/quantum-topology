/-
The periods of twisted forms as a linear map.
-/
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear

/-!
# The covariant derivative of a multiple

* `FarTopology.InstantonClosed.Casson.covDeriv_smul_apply`: the covariant derivative of a multiple.
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

variable {e} {A b b' : Form M} {x y : M} {U V : Set M}

/-- The covariant derivative of a multiple. -/
theorem covDeriv_smul_apply (a : Fin 3) (r : ℝ) {ψ : M → ℍ[ℝ]} {z : M}
    (h : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ψ z) :
    covDeriv e A (r • ψ) a z = r • covDeriv e A ψ a z := by
  simp only [covDeriv, e.deriv_const_smul a r h, Pi.smul_apply, Ring.lie_def, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_sub]

end FarTopology.InstantonClosed.Casson

end
