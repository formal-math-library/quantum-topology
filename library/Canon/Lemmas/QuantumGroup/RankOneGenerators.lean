/-
The generators of a quantum group of rank one on the root lattice do not vanish.
-/
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The generators `E`, `F` in rank one

For a Cartan datum on an index type with a single element and lattice data on the root lattice
whose `root` is the basis vector, the Weyl modules of `Canon.Lemmas.QuantumGroup.Sl2WeylRep` show
that the powers `E ^ n` and `F ^ n` are not zero when the quantum factorial `[n]!` at
`q ^ d` does not vanish, and that `E ≠ F`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace QuantumGroup

namespace Uq

variable (k : Type*) [Field k] (q : kˣ) {I : Type*} [Unique I] {C : CartanDatum I}
  (R : LatticeDatum C (I →₀ ℤ))

/-- In rank one, for lattice data on the root lattice with `root` the basis vector, the power
`E ^ n` is not zero when `[n]!` at `q ^ d` is not: it acts on the Weyl module of dimension
`n + 1` by a matrix with the entry `[n]!`. -/
theorem E_pow_ne_zero_of_root_eq_single (hR : ∀ i, R.root i = Finsupp.single i 1)
    (hq : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
    (n : ℕ) (hn : qFactorial (q ^ C.d default) n ≠ 0) : E k q R default ^ n ≠ 0 := by
  obtain rfl := LatticeDatum.eq_rootLattice R hR
  intro h
  have h1 := congrArg (Sl2Weyl.rootLatticeRep q n hq) h
  rw [map_zero, Sl2Weyl.rootLatticeRep, Sl2Weyl.rep_E_pow] at h1
  have h2 := congrFun (congrFun h1 0) (Fin.last n)
  rw [Matrix.smul_apply, Sl2Weyl.EDiv_self_apply, smul_eq_mul, mul_one] at h2
  exact hn h2

/-- In rank one, for lattice data on the root lattice with `root` the basis vector, the power
`F ^ n` is not zero when `[n]!` at `q ^ d` is not. -/
theorem F_pow_ne_zero_of_root_eq_single (hR : ∀ i, R.root i = Finsupp.single i 1)
    (hq : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
    (n : ℕ) (hn : qFactorial (q ^ C.d default) n ≠ 0) : F k q R default ^ n ≠ 0 := by
  obtain rfl := LatticeDatum.eq_rootLattice R hR
  intro h
  have h1 := congrArg (Sl2Weyl.rootLatticeRep q n hq) h
  rw [map_zero, Sl2Weyl.rootLatticeRep, Sl2Weyl.rep_F_pow] at h1
  have h2 := congrFun (congrFun h1 (Fin.last n)) 0
  rw [Matrix.smul_apply, Sl2Weyl.FDiv_self_apply, smul_eq_mul, mul_one] at h2
  exact hn h2

/-- In rank one, for lattice data on the root lattice with `root` the basis vector, the
generators `E` and `F` are different: they act by different matrices on the module of dimension
two. -/
theorem E_ne_F_of_root_eq_single (hR : ∀ i, R.root i = Finsupp.single i 1)
    (hq : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0) :
    E k q R default ≠ F k q R default := by
  obtain rfl := LatticeDatum.eq_rootLattice R hR
  intro h
  have h1 := congrArg (Sl2Weyl.rootLatticeRep q 1 hq) h
  rw [Sl2Weyl.rootLatticeRep_E, Sl2Weyl.rootLatticeRep_F] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp [Sl2Weyl.E_apply, Sl2Weyl.F_apply, qInt_one] at h2

end Uq

end QuantumGroup
