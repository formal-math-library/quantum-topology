import Canon.Lemmas.InstantonFloer.Closed.HolonomyUnitary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Real parts of conjugated quaternions

* `FarTopology.InstantonClosed.Casson.re_conj_of_norm_eq_one`: pairs with the imaginary part of a
  conjugate.
* `FarTopology.InstantonClosed.Casson.re_apply_zero_eq`: the real part is the pairing with one.
* `FarTopology.InstantonClosed.Casson.contDiff_re_apply_zero`: the function of the data is smooth.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M}

/-- Pairs with the imaginary part of a conjugate. -/
theorem re_conj_of_norm_eq_one {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (w : ℍ[ℝ]) :
    (g * w * star g).re = w.re := by
  have hre : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by simp; ring
  rw [hre, ← mul_assoc, (LinearTransport.star_mul_self_of_norm_eq_one hg).1, one_mul]

/-- The real part is the pairing with one. -/
theorem re_apply_zero_eq : (fun w : Fin 1 → ℍ[ℝ] => (w 0).re) =
    ⇑((innerSL ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 => ℍ[ℝ]) 0)) :=
  funext fun w => by simp [Quaternion.inner_def]

/-- The function of the data is smooth. -/
theorem contDiff_re_apply_zero : ContDiff ℝ ∞ fun w : Fin 1 → ℍ[ℝ] => (w 0).re := by
  rw [re_apply_zero_eq]
  exact ContinuousLinearMap.contDiff _

end FarTopology.InstantonClosed.Casson

end
