/-
Right multiplication of spinors by a map to the unit quaternions carries the Seiberg-Witten
equations of a vector field to those of the conjugated field, on every three-manifold.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion
import Canon.SeibergWitten.Dirac

/-!
# Conjugated quaternions and frames

* `SeibergWitten.conjVec`: the vector of `star G * v * G`, for a vector `v` read as an imaginary
  quaternion.
* `SeibergWitten.mulFrameVec`: the vector of `(e i g) * star g`, for a map `g` to the quaternions.
* `SeibergWitten.imVecCLM`: the imaginary vector, as a continuous linear map.
* `SeibergWitten.starQuaternionCLM`: conjugation of quaternions, as a continuous linear map.
* `SeibergWitten.frameDeriv_star_quaternion`: the derivative of the conjugate is the conjugate of
  the derivative.
* `SeibergWitten.direction_eq_conjVec`: the direction of the conjugated field.
-/

open Set Quaternion Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

section Algebra

/-- The vector of `star G * v * G`, for a vector `v` read as an imaginary quaternion. -/
def conjVec (G : ℍ[ℝ]) (v : Fin 3 → ℝ) : Fin 3 → ℝ := imVec (star G * imQ v * G)

/-- The conjugated vector, read as an imaginary quaternion. -/
theorem imQ_conjVec (G : ℍ[ℝ]) (v : Fin 3 → ℝ) : imQ (conjVec G v) = star G * imQ v * G := by
  ext <;> simp [conjVec, imVec, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The real part of a conjugated quaternion. -/
theorem re_star_mul_mul (G q : ℍ[ℝ]) : (star G * q * G).re = normSq G * q.re := by
  simp only [Quaternion.normSq_def']
  simp
  ring

/-- The product of conjugated quaternions. -/
theorem star_mul_mul_mul (G p q : ℍ[ℝ]) :
    star G * p * G * (star G * q * G) = normSq G • (star G * (p * q) * G) := by
  rw [mul_assoc, mul_assoc (star G) q, ← mul_assoc G, Quaternion.self_mul_star,
    Quaternion.coe_mul_eq_smul, mul_smul_comm]
  simp only [mul_assoc]

/-- Conjugation multiplies scalar products by the fourth power of the norm. -/
theorem conjVec_dotProduct_conjVec (G : ℍ[ℝ]) (a b : Fin 3 → ℝ) :
    conjVec G a ⬝ᵥ conjVec G b = normSq G ^ 2 * (a ⬝ᵥ b) := by
  have h (a b : Fin 3 → ℝ) : a ⬝ᵥ b = -(imQ a * imQ b).re := by
    simp [dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [h, h, imQ_conjVec, imQ_conjVec, star_mul_mul_mul, Quaternion.re_smul, re_star_mul_mul]
  simp only [smul_eq_mul]
  ring

end Algebra

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

variable (e) in
/-- The vector of `(e i g) * star g`, for a map `g` to the quaternions. -/
def mulFrameVec (g : M → ℍ[ℝ]) (i : Fin 3) (x : M) : Fin 3 → ℝ :=
  imVec (frameDeriv e i g x * star (g x))

/-- The imaginary vector, as a continuous linear map. -/
def imVecCLM : ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := imVec, map_add' := imVec_add, map_smul' := imVec_smul } : ℍ[ℝ] →ₗ[ℝ] _)

/-- Conjugation of quaternions, as a continuous linear map. -/
def starQuaternionCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    ({ toFun := star, map_add' := fun p q => star_add p q
       map_smul' := fun c q => Quaternion.star_smul c q } : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])

variable {u u' : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}

omit [IsManifold I ∞ M] in
/-- The derivative of the conjugate is the conjugate of the derivative. -/
theorem frameDeriv_star_quaternion (i : Fin 3) {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x) :
    frameDeriv e i (fun y => star (g y)) x = star (frameDeriv e i g x) :=
  frameDeriv_clm_apply e i starQuaternionCLM hg

variable {he : IsLocalFrameOn I E ∞ e univ}

/-- The direction of the conjugated field. -/
theorem direction_eq_conjVec
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x) (x : M) :
    direction he u' x = conjVec (g x) (direction he u x) := by
  have h1 := congrArg imVec (h x)
  rwa [imVec_imQ] at h1

end Pointwise

end SeibergWitten
