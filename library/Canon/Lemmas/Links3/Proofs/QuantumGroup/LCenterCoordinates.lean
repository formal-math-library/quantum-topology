import Canon.Lemmas.Links3.Proofs.QuantumGroup.SpecialisationMonomials
import Canon.Lemmas.QuantumGroup.DCK.PositiveCoordinates

/-!
# Coordinates of the `l`-centre

At a root of unity of odd order `l` the `l`-th powers of the root vectors `F_β`, `E_β` and of the
`K_i` are coordinates of the central subalgebra `Z₀` of De Concini and Kac.  The proofs take for
`F_β` the image of `E_β` under the Chevalley involution, the official map takes the root vector
defined by the braid group.  Their `l`-th powers agree up to the sign `(-1) ^ (ht β - 1)`, so the
two maps from the polynomials in the coordinates to the quantum group differ by the signs of the
coordinates.

## Main result

* `Published3.Links.LCenter.lCenterCoordinates_eq_smul`: the two maps on the monomials.
-/

open QuantumGroup Published3.deConciniKacSpecialization

namespace Published3.Links.LCenter

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {l : ℕ} {w : List I}

/-- **Coordinates of the `l`-centre.**  The official map from the polynomials in the coordinates of
`Z₀` to the quantum group is the one of the proofs after a change of the signs of the coordinates
that belong to the roots `β` of even height: the maps differ on the monomial with the exponents
`m_β` by the sign `∏ (-1) ^ ((ht β - 1) m_β)`. -/
theorem lCenterCoordinates_eq_smul (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    (m : Fin w.length → ℕ) (μ : I →₀ ℤ) (n : Fin w.length → ℕ) (a : k) :
    lCenterCoordinates k C ζ w l (.single (m, μ, n) a) =
      (∏ r, ((-1 : k) ^ (∑ i, C.wordRoot w r i - 1)) ^ m r) •
        Uq.lCenterHom hC hl hodd hd hζ hw (.single (m, μ, n) a) := by
  rw [← map_smul, Uq.lCenterHom_apply,
    SpecialisationMonomials.lCenterCoordinates_eq hC hl hodd hd hζ hw,
    AddMonoidAlgebra.smul_single, smul_eq_mul]

end Published3.Links.LCenter
