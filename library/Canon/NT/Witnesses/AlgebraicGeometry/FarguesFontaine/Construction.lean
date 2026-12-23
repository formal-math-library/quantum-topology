import Canon.AlgebraicGeometry.FarguesFontaine.Construction
import Mathlib.NumberTheory.Padics.Complex

open TensorProduct WittVector

namespace NT.Witnesses.AlgebraicGeometry.FarguesFontaine.Construction

attribute [local instance] WittVector.algebraOfAlgebra

variable (p : ℕ) [Fact p.Prime]

/-- `O_{ℂ_p}`, the valuation ring of `ℂ_p`. -/
abbrev OCp : Type := (NormedField.valuation (K := PadicComplex p)).valuationSubring

/-- `O_{ℂ_p♭}`, the tilt of `O_{ℂ_p}`. -/
abbrev OCpFlat : Type := PreTilt (OCp p) p

variable [Fact ¬IsUnit (p : OCp p)]

/-- `O_{ℂ_p♭}` is an `𝔽_p`-algebra. -/
noncomputable instance : Algebra (ZMod p) (OCpFlat p) := ZMod.algebra _ p

end NT.Witnesses.AlgebraicGeometry.FarguesFontaine.Construction
