import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Bounds for the first cohomology of an associated bundle

The first cohomology of a twist of the bundle that a comatrix associates with a family of torsors on
a curve is a module over the parameters. Its fibres are the first cohomologies at the points of the
parameters.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.CohomologyLE`: families with bounded first cohomology.
* `ClassicalLanglands.BunG.TwoChartTorsor.LineDegreeLE`: the bound that a line of given degree has.
-/

noncomputable section

universe u

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ}

/-- At each point of the parameters the first cohomology of the twist by `m` of the bundle of a
comatrix has dimension at most `q`. -/
def CohomologyLE (T : TwoChartTorsor H C R) (c : Fin n → Fin n → H) (m : ℤ) (q : ℕ) : Prop :=
  ∀ p : PrimeSpectrum R, Module.rank p.asIdeal.ResidueField
    (p.asIdeal.ResidueField ⊗[R] (T.P.rows c ⧸ LinearMap.range (T.cechBase c m))) ≤ q

/-- The bound on the first cohomology that holds for the dual of a line on a curve of genus `g` if
and only if the degree of the line is at most `t`. Here `δ` is the degree of the coordinate. -/
def LineDegreeLE (T : TwoChartTorsor H C R) (c : Fin n → Fin n → H) (δ g : ℕ) (t : ℤ) : Prop :=
  T.CohomologyLE c ((t - 1) / δ) (g + ((t - 1) % δ).toNat)

end ClassicalLanglands.BunG.TwoChartTorsor

end
