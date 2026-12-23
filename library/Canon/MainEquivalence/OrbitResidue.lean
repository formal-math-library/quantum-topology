import Canon.MainEquivalence.OrbitLoop

/-!
# The sum of the residues on the affine spaces of the Whittaker orbits

Let `m` be an additive function on the roots, positive at the simple ones.  The root points
`x_β (r)` of the positive roots `β`, with `r` in `t ^ (-m β) R⟦t⟧`, generate a group of loops.  The
sum of the residues along the simple roots is a character of it, trivial on the loops without
poles.  If `m` is the height, it is the character `orbitCharacter`.

## Main definitions

* `HopfAlgebra.CellDatum.residueCharacter`: the sum of the residues on the orbit of `t ^ ν`.
-/

noncomputable section

namespace HopfAlgebra.CellDatum

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ) (ν : Y)
  (R : Type*) [CommRing R]

/-- **The sum of the residues** of the parameters of the simple roots. -/
def residueCharacter : MvPolynomial (D.OrbitIndex b m ν) R :=
  ∑ i : b.support,
    (D.orbitParameter b m ν R (fun _ => True) ⟨i, b.isPos_of_mem_support i.2⟩).coeff (-1)

end HopfAlgebra.CellDatum

end
