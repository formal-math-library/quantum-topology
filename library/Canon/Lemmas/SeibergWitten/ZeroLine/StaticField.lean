/-
Pairs of a connection and a spinor that solve the static equations near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticSymbol

/-!
# Static solutions near a line of zeros

On the product of a line and the plane a connection and a spinor which do not change in time are a
pair `U` of functions with values in `ℂ²`, with the letters of `VortexLine.Basic`. We write the
static Seiberg-Witten equations for any such pair, and their change if another pair is added. The
linearised equations are those of `ZeroLine.Static` if `U` consists of the solutions on the planes.

## Main definitions

* `SeibergWitten.ZeroLine.acrossField`: the component of the perturbation across the line.
* `SeibergWitten.ZeroLine.planePair`: the solutions on the planes.
* `SeibergWitten.ZeroLine.staticValue`: the static equations.
* `SeibergWitten.ZeroLine.staticTerm`: the terms of order zero of the linearised equations.

## Main result

* `SeibergWitten.ZeroLine.staticValue_add`: the equations for a sum of two pairs.
-/

open Complex SeibergWitten.PlaneVortex SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The component across the line of a perturbation with the component `c` along it. It is `m z̄` up
to a term that makes the perturbation closed. -/
def acrossField (c : ℝ → ℝ) (m : ℂ) (p : ℝ × ℂ) : ℂ :=
  m * conj p.2 + I / 2 * (deriv c p.1 * p.2.re : ℝ)

/-- The solutions on the planes, as a connection and a spinor on the product. -/
def planePair (κ : ℝ) (m : ℂ) (g : ℝ → ℂ → ℝ) (p : ℝ × ℂ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  WithLp.toLp 2 (!₂[realConnection (g p.1) p.2 / √(2 * κ), profileSection (g p.1) p.2],
    !₂[0, betaSection m (g p.1) p.2])

/-- The static Seiberg-Witten equations for the pair `U` of a connection and a spinor, where the
perturbation has the components `c` and `w`. -/
def staticValue (κ : ℝ) (c : ℝ → ℝ) (w : ℝ × ℂ → ℂ)
    (U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) (p : ℝ × ℂ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  let E := ∑ i, staticSymbol i (fderiv ℝ U p (staticBasis i)) + bracket κ (U p) (U p)
  WithLp.toLp 2 (!₂[E.fst 0 - I * √(2 * κ) * w p, E.fst 1],
    !₂[I * ((E.snd 0).im - √(2 * κ) / 2 * c p.1 : ℝ), E.snd 1])

/-- The terms of order zero of the linearised static equations at a pair, as a bilinear map. -/
def staticTerm (κ : ℝ) : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  LinearMap.toContinuousLinearMap <| (LinearMap.toContinuousLinearMap (𝕜 := ℝ)).toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun a v => (√(2 * κ) : ℝ) • WithLp.toLp 2
        (!₂[I * (conj (a.fst 1) * v.snd 1 + conj (v.fst 1) * a.snd 1),
          I * (conj (a.fst 0) * v.snd 1 + conj (v.fst 0) * a.snd 1 - a.snd 0 * v.fst 1 -
            v.snd 0 * a.fst 1)],
        !₂[I * (conj (a.fst 1) * v.fst 1 - a.snd 1 * conj (v.snd 1)),
          -(I * (a.fst 0 * v.fst 1 + v.fst 0 * a.fst 1 + conj (a.snd 0) * v.snd 1 +
            conj (v.snd 0) * a.snd 1))]))
      (fun a b v => by
        refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;> simp <;> ring)
      (fun c a v => by
        refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;> simp <;> ring)
      (fun a v w => by
        refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;> simp <;> ring)
      fun c a v => by
        refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;> simp <;> ring

variable {κ : ℝ} {m : ℂ} {g : ℝ → ℂ → ℝ}

/-- At the solutions on the planes these are the terms of `ZeroLine.Static`. -/
theorem staticTerm_planePair (hκ : 0 < κ) (p : ℝ × ℂ) :
    staticTerm κ (planePair κ m g p) = staticMass κ m (g p.1) p.2 := by
  have h0 : (√(2 * κ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
    positivity
  ext1 v
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
    simp [-Real.sqrt_mul, staticTerm, planePair, staticMass, hessian, hessianFirst, hessianSecond,
      adjointLinearised, linearised, bracketFirst, dbar, del, wirtinger, wirtingerBar] <;>
    field_simp <;> ring

section Sum

variable {c : ℝ → ℝ} {w : ℝ × ℂ → ℂ} {p : ℝ × ℂ}
  {U V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
  {E : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
  (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p)
  (hE : E = ∑ i, staticSymbol i (fderiv ℝ V p (staticBasis i)) + staticTerm κ (U p) (V p))
include hU hV hE

/-- The static equations for the sum of two pairs. The real part of one component of the linearised
equations is no part of the equations: it is orthogonal to the changes of gauge. -/
theorem staticValue_add : staticValue κ c w (fun q => U q + V q) p =
    staticValue κ c w U p + bracket κ (V p) (V p) +
      WithLp.toLp 2 (E.fst, !₂[I * (E.snd 0).im, E.snd 1]) := by
  have h1 : ∑ i, staticSymbol i (fderiv ℝ (fun q => U q + V q) p (staticBasis i)) =
      ∑ i, staticSymbol i (fderiv ℝ U p (staticBasis i)) +
        ∑ i, staticSymbol i (fderiv ℝ V p (staticBasis i)) := by
    rw [fderiv_fun_add hU hV, ← Finset.sum_add_distrib]
    simp
  unfold staticValue
  rw [h1, hE]
  generalize ∑ i, staticSymbol i (fderiv ℝ U p (staticBasis i)) = A
  generalize ∑ i, staticSymbol i (fderiv ℝ V p (staticBasis i)) = B
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j
  · simp [-Real.sqrt_mul, bracket, bracketFirst, staticTerm]
    ring
  · simp [-Real.sqrt_mul, bracket, bracketFirst, staticTerm]
    ring
  · apply Complex.ext <;> simp [-Real.sqrt_mul, bracket, bracketSecond, staticTerm]
    · exact .inr (by ring)
    · ring
  · simp [-Real.sqrt_mul, bracket, bracketSecond, staticTerm]
    ring

/-- **Solutions near a given pair** `U`. -/
theorem staticValue_add_eq_zero (h : E + staticValue κ c w U p + bracket κ (V p) (V p) = 0) :
    staticValue κ c w (fun q => U q + V q) p = 0 := by
  have h1 : E = -(staticValue κ c w U p + bracket κ (V p) (V p)) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc, h])
  rw [staticValue_add hU hV hE, h1]
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j
  · simp
  · simp
  · apply Complex.ext <;> simp [-Real.sqrt_mul, staticValue, bracket, bracketSecond]
    exact .inr (by ring)
  · simp

end Sum

end SeibergWitten.ZeroLine
