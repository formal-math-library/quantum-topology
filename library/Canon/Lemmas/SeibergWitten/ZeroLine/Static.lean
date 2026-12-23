/-
The static Seiberg-Witten equations near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Basic

/-!
# The static equations near a line of zeros

On the product of a line and the plane consider a perturbation with the component `c` along the
line, which may change slowly along it, and the component `w` across it, near `m z̄`. The solutions
of `ZeroLine.Basic` on the planes `{t} × ℂ` are then nearly a static solution. We write the
equations for this solution plus a pair `V` of `(x, y)`, with the letters of `VortexLine.Basic`.

## Main definitions

* `SeibergWitten.ZeroLine.fieldSize`: the size of the perturbation.
* `SeibergWitten.ZeroLine.IsEquivariant`: pairs which do not change under the half turn about the
  line.
* `SeibergWitten.ZeroLine.staticHessian`, `SeibergWitten.ZeroLine.bracket`: the linear and the
  quadratic part of the static equations.
* `SeibergWitten.ZeroLine.sliceError`: their part without `V`.
-/

open Complex SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The size of the perturbation at the point `z` of the plane, made positive at its zeros. Its
square root is the inverse of the length on which the solutions change. -/
def fieldSize (c : ℝ) (m z : ℂ) : ℝ := |c| + ‖m‖ * ‖z‖ + ‖m‖ ^ (2 / 3 : ℝ)

/-- The pair does not change under the half turn about the line. -/
def IsEquivariant
    (V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) : Prop :=
  ∀ t z, V (t, -z) = WithLp.toLp 2 (-(V (t, z)).fst, (V (t, z)).snd)

/-- The linearised static equations on the product of the line and the plane. At the time `t` they
are taken at the solution on the plane with the potential `g t`. -/
def staticHessian (κ : ℝ) (m : ℂ) (g : ℝ → ℂ → ℝ)
    (V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) (p : ℝ × ℂ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  WithLp.toLp 2 (I • (fderiv ℝ V p (1, 0)).fst, -(I • (fderiv ℝ V p (1, 0)).snd)) +
    hessian κ m (g p.1) (fun z => (V (p.1, z)).fst) (fun z => (V (p.1, z)).snd) p.2

/-- The quadratic terms of the static equations, as a bilinear map. -/
def bracket (κ : ℝ) (a b : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  WithLp.toLp 2 (bracketFirst κ a.fst b.snd, bracketSecond κ a.fst a.snd b.fst b.snd)

/-- The static equations at the solutions on the planes, for a perturbation with the component `w`
across the line. The component along the line at the time `t` is that of the potential `g t`. -/
def sliceError (κ : ℝ) (m : ℂ) (g : ℝ → ℂ → ℝ) (w : ℝ × ℂ → ℂ) (p : ℝ × ℂ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  WithLp.toLp 2
    (!₂[I * (deriv (fun t => realConnection (g t) p.2) p.1 / √(2 * κ) +
          √(2 * κ) * (m * conj p.2 - w p)),
        I * deriv (fun t => profileSection (g t) p.2) p.1],
      !₂[0, -(I * deriv (fun t => betaSection m (g t) p.2) p.1)])

end SeibergWitten.ZeroLine
