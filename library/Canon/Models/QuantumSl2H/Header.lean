import Canon.RepresentationTheory.QuantumGroup.Ribbon.Carrier
import Canon.RingTheory.HopfAlgebra.Topological.Quasitriangular
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.PowerSeries.Inverse


noncomputable section

open TensorProduct PowerSeries LieAlgebra.SpecialLinear

namespace UhSl2

abbrev L : Type := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ

abbrev U : Type := UniversalEnvelopingAlgebra ℚ L

abbrev UU : Type := PowerSeries U

def eL : L := single 0 1 (by decide) 1

def fL : L := single 1 0 (by decide) 1

def hL : L := singleSubSingle 0 1 1

def gen (x : L) : UU := C (UniversalEnvelopingAlgebra.ι ℚ x)

abbrev E : UU := gen eL

abbrev Fc : UU := gen fL

abbrev H : UU := gen hL

def casimirLeft : Fin 3 → L := ![hL, eL, fL]

def casimirRight : Fin 3 → L := ![(1 / 8 : ℚ) • hL, (1 / 4 : ℚ) • fL, (1 / 4 : ℚ) • eL]

def expQ (c : ℚ) : ℚ⟦X⟧ := mk fun n => c ^ n / n.factorial

def divX {R : Type*} [Semiring R] (p : R⟦X⟧) : R⟦X⟧ := mk fun n => coeff (n + 1) p

def vDiff : ℚ⟦X⟧ := expQ (1 / 8) - expQ (-1 / 8)

def qInt (n : ℤ) : ℚ⟦X⟧ := divX (expQ (n / 8) - expQ (-n / 8)) * (divX vDiff)⁻¹

def qFact (n : ℕ) : ℚ⟦X⟧ := ∏ i ∈ Finset.range n, qInt (i + 1)

def thetaCoeff (m : ℕ) : ℚ⟦X⟧ := expQ ((m.choose 2 : ℚ) / 8) * vDiff ^ m * (qFact m)⁻¹

def expH (s : ℚ) : UU :=
  mk fun n => (s ^ n / n.factorial : ℚ) • (UniversalEnvelopingAlgebra.ι ℚ hL) ^ n

abbrev K : UU := expH (1 / 8)

abbrev Kinv : UU := expH (-1 / 8)

def cartanQuotient : UU := (divX vDiff)⁻¹ • divX (K - Kinv)

def prim (x : UU) : UU ⊗[ℚ⟦X⟧] UU := x ⊗ₜ 1 + 1 ⊗ₜ x

def rTrunc (F : UU) (N : ℕ) : UU ⊗[ℚ⟦X⟧] UU :=
  ∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
    (X ^ j * C ((1 / 16 : ℚ) ^ j / j.factorial) * thetaCoeff m) •
      ((H ^ j * F ^ m) ⊗ₜ[ℚ⟦X⟧] (H ^ j * E ^ m))

end UhSl2
