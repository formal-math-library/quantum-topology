import Canon.Skein.QuantumTorus.ChekhovFockTriangulated
import Canon.RingTheory.QuantumTorus.Domain

noncomputable section

namespace SquareRootTorusOre

open OreLocalization

variable (R : Type*) [CommRing R] (Δ : CombinatorialTriangulation) (ω : Rˣ)

/-- Over a domain, the Chekhov–Fock algebra `T^ω_λ` has no zero divisors: it is a quantum torus on
the free abelian group `E(Δ) → ℤ` of finite rank.
See more: Bonahon, Wong, Quantum traces for representations of surface groups in SL2(C), §2.2,
pdf p. 7.
-/
theorem noZeroDivisors [IsDomain R] : NoZeroDivisors (Δ.SquareRootTorus R ω) :=
  LinearMap.BilinForm.QuantumTorus.noZeroDivisorsOfFree R (Δ.Edge → ℤ) ω (-Δ.weilPetersson)
    ‹_› inferInstance inferInstance

/-- Over a domain, the non-zero-divisors of the Chekhov–Fock algebra `T^ω_λ` satisfy the Ore
condition: the print's ground for the existence of the fraction division algebra `T̂^ω_λ`.
See more: Bonahon, Wong, Quantum traces for representations of surface groups in SL2(C), §2.2,
pdf p. 7.
-/
theorem nonempty_oreSet [IsDomain R] :
    Nonempty (OreSet (nonZeroDivisors (Δ.SquareRootTorus R ω))) :=
  have := noZeroDivisors R Δ ω
  LinearMap.BilinForm.QuantumTorus.nonempty_oreSet ω (-Δ.weilPetersson)

/-- The Ore set of non-zero-divisors of the Chekhov–Fock algebra `T^ω_λ` over a domain, a term
chosen from `nonempty_oreSet` (the Ore numerator and denominator are a choice; the localisation
`T̂^ω_λ` they define is the fraction division algebra of the print). A scoped instance.
See more: Bonahon, Wong, Quantum traces for representations of surface groups in SL2(C), §2.2,
pdf p. 7.
-/
scoped instance oreSet [IsDomain R] : OreSet (nonZeroDivisors (Δ.SquareRootTorus R ω)) :=
  (nonempty_oreSet R Δ ω).some

end SquareRootTorusOre
