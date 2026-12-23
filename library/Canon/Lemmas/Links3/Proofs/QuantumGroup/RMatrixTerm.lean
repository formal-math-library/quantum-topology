import Canon.Lemmas.QuantumGroup.RMatrixSeries
import Canon.Published3.QuantumGroup.RMatrixTerm

/-!
# The terms of the braiding along a simple root: two versions that agree

A proof in the library writes the terms of the universal R-matrix along a simple root for any two
vectors `v`, `w` and any two weights `x`, `y`.  When `v` has the weight `x` and `w` has the weight
`y`, they are the official terms.
-/

open QuantumGroup

namespace Published3.Links.RMatrixTerm

/-- The two versions of the terms of the braiding along a simple root agree on weight vectors. -/
theorem rMatrixTerm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CartanDatum ι) {k : Type*}
    [Field k] (s : kˣ) {V W : Type*} [AddCommGroup V] [Module k V]
    [Module (Uq k (s ^ C.index) (QuantumGroup.RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k (s ^ C.index) (QuantumGroup.RootDatum.rootLattice C)) V]
    [AddCommGroup W] [Module k W]
    [Module (Uq k (s ^ C.index) (QuantumGroup.RootDatum.rootLattice C)) W]
    [IsScalarTower k (Uq k (s ^ C.index) (QuantumGroup.RootDatum.rootLattice C)) W] (i : ι)
    {x y : ι → ℤ}
    (v : weightSpace (s ^ C.index) (QuantumGroup.RootDatum.rootLattice C) V (C.weight x))
    (w : weightSpace (s ^ C.index) (QuantumGroup.RootDatum.rootLattice C) W (C.weight y)) (n : ℕ) :
    QuantumGroup.rMatrixTerm C s i x y (v : V) (w : W) n = Published3.rMatrixTerm C s i v w n :=
  rfl

end Published3.Links.RMatrixTerm
