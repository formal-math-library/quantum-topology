import Canon.Lemmas.Links3.Proofs.QuantumSl2.WeightModuleRMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.DoubleBraiding
import Canon.Published3.QuantumSl2.DoubleBraiding

/-!
# The double braiding of weight modules in the bracket variable

The translation `Published3.Links.bracketModule` writes an official weight module of quantum `sl₂`
at `q = s²` in the generators `E K⁻¹` and `K F`, in which the proofs work with their modules
`Canon.QHolonomicity.WeightModule`. It carries the R-matrix to the R-matrix, and so the double
braiding to the double braiding.
-/

namespace Published3.Links

open _root_.QuantumSl2 Canon.QHolonomicity

variable {k : Type*} [Field k] {s : kˣ}

/-- **Double braidings agree.** -/
theorem doubleBraiding_bracketModule (X Y : WeightModuleB (s ^ 2)) :
    WeightModule.doubleBraiding s (bracketModule X) (bracketModule Y) =
      Published3.QuantumSl2.doubleBraiding X Y := by
  have h (X Y : WeightModuleB (s ^ 2)) :
      WeightModule.rMatrixMap s (bracketModule X) (bracketModule Y) =
        WeightModuleB.rMatrix X Y :=
    Matrix.ext fun x y => rMatrix_bracketModule X Y y.1 x.1 y.2 x.2
  rw [WeightModule.doubleBraiding, h, h]
  rfl

end Published3.Links
