/-
The covariant derivative of a spinor in another frame.
-/
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.SeibergWitten.Dirac

/-!
# The covariant derivative in another frame

Spinors of two frames are the same quaternions, if the fields have the same direction.  The
covariant derivatives along the two frames differ by the matrix between them and by the spin
connections.

## Main results

* `SeibergWitten.spinorDeriv_mulVec`: the covariant derivative in another frame.
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **The covariant derivative in another frame.** -/
theorem spinorDeriv_mulVec (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {u u' : (x : M) → TangentSpace I x} (h : direction he' u' = direction he u) (x : M)
    (a : Fin 3 → ℝ) (φ : M → ℍ[ℝ]) (i : Fin 3) :
    spinorDeriv he' u' x (frameMatrix he e' x *ᵥ a) (φ x) (fun j => frameDeriv e' j φ x) i =
      ∑ j, frameMatrix he e' x i j •
        (spinorDeriv he u x a (φ x) (fun j => frameDeriv e j φ x) j -
          (1 / 2 : ℝ) • (spinCoeff he j x * φ x)) + (1 / 2 : ℝ) • (spinCoeff he' i x * φ x) := by
  simp only [spinorDeriv, h, frameDeriv_eq_sum_frameMatrix_smul he e' i, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, mul_add, add_mul, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, add_div, add_smul]
  module

end SeibergWitten
