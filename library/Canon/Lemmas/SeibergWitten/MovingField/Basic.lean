/-
Solutions of the Seiberg-Witten equations on flat space for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Solution

/-!
# Solutions for a large field that varies

On `ℂ × ℂ` consider the Seiberg-Witten equations with the perturbation `κ (c, w)` for large `κ`,
where the field `(c, w)` depends on all coordinates and has no zeros. It is the square of a spinor
without zeros, the *vacuum*: `c = |s|² - |t|²` and `w = s̄ t` for its parts `s` and `t`. A solution
is near multiples of the vacuum except near a surface, which is holomorphic for the complex
structure given by the field.

## Main definitions

* `SeibergWitten.MovingField.flatLaplacian`: the Laplacian on `ℂ × ℂ`.
* `SeibergWitten.MovingField.IsVacuumOn`: spinors without zeros, with bounded derivatives.
* `SeibergWitten.MovingField.firstPart`, `SeibergWitten.MovingField.secondPart`: the parts of a
  spinor along the vacuum and across it.
* `SeibergWitten.MovingField.fieldStructure`: the complex structure given by the field.
* `SeibergWitten.MovingField.IsThickSolution`: solutions with bounded mass.
* `SeibergWitten.MovingField.IsBoundedAt`: the expected size of a solution at a point.
-/

open Complex EmbeddedContact MeasureTheory SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

/-- The basis of `ℂ × ℂ` over the real numbers. -/
def axis : Fin 4 → ℂ × ℂ := ![(1, 0), (I, 0), (0, 1), (0, I)]

/-- The Laplacian on `ℂ × ℂ`. -/
def flatLaplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ × ℂ → E)
    (p : ℂ × ℂ) : E :=
  ∑ i, fderiv ℝ (fderiv ℝ f) p (axis i) (axis i)

/-- The square of the length of the derivative of a section for the connection `d + i A`. -/
def gradientSq (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (η : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  ∑ i, ‖covariantDeriv A η p (axis i)‖ ^ 2

/-- The Laplacian of a section for the connection `d + i A`. -/
def connectionLaplacian (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (η : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  ∑ i, covariantDeriv A (fun q => covariantDeriv A η q (axis i)) p (axis i)

/-- The components of the curvature of the connection `d + i A` in the basis. -/
def curvature (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (i j : Fin 4) (p : ℂ × ℂ) : ℝ :=
  connectionCurvature A p (axis i) (axis j)

/-- The components of the part of the curvature that the equations do not determine. -/
def antiSelfDual (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) : Fin 3 → ℝ :=
  ![curvature A 0 1 p - curvature A 2 3 p, curvature A 0 2 p + curvature A 1 3 p,
    curvature A 0 3 p - curvature A 1 2 p]

/-- The spinor with the parts `s` and `t` has no zeros on the open set `U`, and its derivatives are
bounded. -/
structure IsVacuumOn (D : ℝ) (U : Set (ℂ × ℂ)) (s t : ℂ × ℂ → ℂ) : Prop where
  isOpen : IsOpen U
  contDiffOn_fst : ContDiffOn ℝ ∞ s U
  contDiffOn_snd : ContDiffOn ℝ ∞ t U
  one_le (p : ℂ × ℂ) (hp : p ∈ U) : 1 ≤ D * (‖s p‖ ^ 2 + ‖t p‖ ^ 2)
  norm_iteratedFDeriv_le (p : ℂ × ℂ) (hp : p ∈ U) (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n s p‖ ≤ D ∧ ‖iteratedFDeriv ℝ n t p‖ ≤ D

variable (s t α β : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ)

/-- The difference of the squares of the lengths of the vacuum and the spinor. -/
def defect (p : ℂ × ℂ) : ℝ := ‖s p‖ ^ 2 + ‖t p‖ ^ 2 - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)

/-- The part of the spinor along the vacuum, as a multiple of the vacuum. -/
def firstPart (p : ℂ × ℂ) : ℂ :=
  (conj (s p) * α p + conj (t p) * β p) / (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ)

/-- The part of the spinor across the vacuum. -/
def secondPart (p : ℂ × ℂ) : ℂ := s p * β p - t p * α p

/-- The complex structure given by the field. -/
def fieldStructure (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (I / (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ)) •
    (((‖s p‖ ^ 2 - ‖t p‖ ^ 2) • ContinuousLinearMap.fst ℝ ℂ ℂ - (2 * conj (s p) * t p) •
      (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
    ((‖s p‖ ^ 2 - ‖t p‖ ^ 2) • ContinuousLinearMap.snd ℝ ℂ ℂ + (2 * conj (s p) * t p) •
      (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))

/-- The linear map that turns the first factor into the direction of the field given by the spinor
with the parts `a` and `b`. -/
def turn (a b : ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (conj a • ContinuousLinearMap.fst ℝ ℂ ℂ + b •
    (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
  (conj a • ContinuousLinearMap.snd ℝ ℂ ℂ - b •
    (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

/-- A basis that is complex linear for the structure given by the field. -/
def fieldFrame (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := (‖s p‖ ^ 2 + ‖t p‖ ^ 2)⁻¹ • turn (s p) (t p)

/-- The length of the part of the curvature that the equations do not determine, compared with the
expected value. -/
def excess (κ : ℝ) (p : ℂ × ℂ) : ℝ := √(1 + ∑ k, antiSelfDual A p k ^ 2) - κ * defect s t α β p

/-- A solution on `U` for the field given by a vacuum. On compact subsets of `U` its mass and the
integral of its curvature divided by `κ` are bounded. -/
structure IsThickSolution (D κ : ℝ) (U : Set (ℂ × ℂ)) : Prop where
  isVacuumOn : IsVacuumOn D U s t
  isSolutionOn : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β
  integral_defect_le (Q : Set (ℂ × ℂ)) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∫ p in Q, κ * |defect s t α β p| ≤ D
  integral_curvature_le (Q : Set (ℂ × ℂ)) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∫ p in Q, ∑ i, ∑ j, |curvature A i j p| ≤ D * κ

/-- The expected size of a solution at the point `p`. -/
structure IsBoundedAt (K κ : ℝ) (p : ℂ × ℂ) : Prop where
  defect_nonneg : 0 ≤ defect s t α β p + K / κ
  secondPart_le : κ * ‖secondPart s t α β p‖ ^ 2 ≤ K * (defect s t α β p + K / κ)
  gradientSq_le : gradientSq A α p + gradientSq A β p ≤ K * κ * (defect s t α β p + K / κ)
  gradientSq_secondPart_le : gradientSq A (secondPart s t α β) p ≤ K
  excess_le : excess s t α β A κ p ≤ K * √κ

end SeibergWitten.MovingField
