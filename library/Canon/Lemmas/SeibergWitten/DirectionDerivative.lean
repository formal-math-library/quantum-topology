/-
The direction of a unit vector field is orthogonal to its derivatives.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.ImaginaryMap
import Canon.SeibergWitten.Dirac

/-!
# The derivatives of the direction of a vector field

The direction of a vector field in a frame is read as an imaginary quaternion. For a unit vector
field it is orthogonal to its derivatives along the frame.

## Main results

* `SeibergWitten.imQ_mul_imQ_eq`: the product of two imaginary quaternions through the scalar and
  the cross product.
* `SeibergWitten.direction_dotProduct_frameDeriv_of_unit`: a unit vector field is orthogonal to its
  derivatives.
-/

open Set Quaternion Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal

namespace SeibergWitten

section Algebra

/-- The product of two imaginary quaternions. -/
theorem imQ_mul_imQ_eq (v w : Fin 3 → ℝ) :
    imQ v * imQ w = ((-(v ⬝ᵥ w) : ℝ) : ℍ[ℝ]) + imQ (v ⨯₃ w) := by
  ext <;> simp [crossProduct, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK] <;> ring

end Algebra

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

variable {u : (x : M) → TangentSpace I x}

variable {he : IsLocalFrameOn I E ∞ e univ}

/-- A unit vector field is orthogonal to its derivatives. -/
theorem direction_dotProduct_frameDeriv_of_unit
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) (i : Fin 3) (x : M) :
    direction he u x ⬝ᵥ frameDeriv e i (direction he u) x = 0 := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    (imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)
  have h1 : (fun y => imQ (direction he u y) * imQ (direction he u y)) =
      fun _ => ((-1 : ℝ) : ℍ[ℝ]) := by
    funext y
    rw [imQ_mul_imQ_eq, hn, cross_self]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 := frameDeriv_fun_mul e i hd hd
  rw [h1, frameDeriv_fun_const,
    show frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e i (direction he u) x) from
      frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt (by simp))] at h2
  have h3 := congrArg QuaternionAlgebra.re h2
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h3
  simp only [dotProduct, Fin.sum_univ_three]
  linarith

end Pointwise

end SeibergWitten
