import Canon.ClassicalLanglands.LoopQuotient
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The affine spaces of the Whittaker orbits

Let `m` be an additive function on the roots, positive at the simple ones.  The root points
`x_β (r)` of the positive roots `β`, with `r` in `t ^ (-m β) R⟦t⟧`, generate a group `J` of loops.
The sum of the coefficients of `t ^ (-m α)` at the simple roots `α` is a character of it.  For
dominant `ν` the orbit of `t ^ ν` on the affine Grassmannian is an affine space.

Two cases occur.  If `m` is the height, the character is a sum of residues.  If `m` is the pairing
with a coweight `μ`, then `t ^ μ` conjugates `J` into the loops without poles.

## Main definitions

* `HopfAlgebra.CellDatum.orbitLoop`: the universal point of `J` modulo the stabiliser of `t ^ ν`.
* `HopfAlgebra.CellDatum.orbitCharacter`: the character on it.
-/

noncomputable section

open AlgebraicGeometry (LoopGroup)

namespace HopfAlgebra.CellDatum

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

open Classical in
/-- A product of root points, one for each positive root. -/
def rootProduct {R : Type*} [CommRing R] [Algebra k R]
    (r : {i // b.IsPos i} → LaurentSeries R) : LoopGroup k H R :=
  (D.lpos.map fun i => if hi : b.IsPos i then D.x i (r ⟨i, hi⟩) else 1).prod

variable (m : ι → ℤ) (ν : Y)

/-- The coordinates of the orbit of `t ^ ν`: for a positive root `β` those of the powers `t ^ e`
with `-m β ≤ e < ⟨β, ν⟩`. -/
abbrev OrbitIndex : Type _ :=
  Σ i : {i // b.IsPos i}, Fin (m i + D.P.root' i ν).toNat

variable (R : Type*) [CommRing R]

/-- The terms of the parameter of a positive root with numbers in a set; the term of number `0` is
the lowest one. -/
def orbitParameter (s : ℕ → Prop) [DecidablePred s] (i : {i // b.IsPos i}) :
    LaurentSeries (MvPolynomial (D.OrbitIndex b m ν) R) :=
  ∑ j : Fin _, if s j then HahnSeries.single ((j : ℤ) - m i) (MvPolynomial.X ⟨i, j⟩) else 0

/-- **The character**: the sum of the lowest coordinates along the simple roots. -/
def orbitCharacter : MvPolynomial (D.OrbitIndex b m ν) R :=
  ∑ i : b.support, (D.orbitParameter b m ν R (· = 0) ⟨i, b.isPos_of_mem_support i.2⟩).coeff (-m i)

variable [Algebra k R]

/-- **The universal point of the orbit**: first the lowest terms, then the others. -/
def orbitLoop : LoopGroup k H (MvPolynomial (D.OrbitIndex b m ν) R) :=
  D.rootProduct b (D.orbitParameter b m ν R (· = 0)) *
    D.rootProduct b (D.orbitParameter b m ν R (· ≠ 0))

end HopfAlgebra.CellDatum

end
