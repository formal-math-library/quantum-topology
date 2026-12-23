import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Hopf.FRT.Classical.Datum
import Canon.Other.Proofs.QuantumGroup.CartanDatum.Classical

/-!
# The Cartan data of the classical Lie algebras

`Canon.CartanDatum.typeB n`, `typeC n` and `typeD n` are the Cartan data of `so_{2n+1}`, `sp_{2n}`
and `so_{2n}`, with the nodes numbered along the chain and the exceptional node last.  For every `n`
they are the official data of the classical series `B`, `C` and `D`, read through the translation of
Cartan data (`QuantumGroup.CartanDatum.toOther`), which keeps the Cartan matrix and the
symmetrizers.
-/

namespace Published3.Links.ClassicalDatum

/-- **The Cartan datum of type `B`** is the official one. -/
theorem toOther_cartanDatum_B (n : ℕ) :
    (ClassicalSeries.B.cartanDatum n).toOther = Canon.CartanDatum.typeB n :=
  rfl

/-- **The Cartan datum of type `C`** is the official one. -/
theorem toOther_cartanDatum_C (n : ℕ) :
    (ClassicalSeries.C.cartanDatum n).toOther = Canon.CartanDatum.typeC n :=
  rfl

/-- **The Cartan datum of type `D`** is the official one. -/
theorem toOther_cartanDatum_D (n : ℕ) :
    (ClassicalSeries.D.cartanDatum n).toOther = Canon.CartanDatum.typeD n :=
  rfl

end Published3.Links.ClassicalDatum
