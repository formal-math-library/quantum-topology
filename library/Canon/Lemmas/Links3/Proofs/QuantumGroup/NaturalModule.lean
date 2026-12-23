import Canon.Lemmas.Links3.Proofs.QuantumGroup.NaturalMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalModule
import Canon.Published3.RestrictedSl2.NaturalModule

/-!
# The natural module of quantum `sl₂`

The specialised form of Lusztig and the restricted quantum group of `sl₂` are isomorphic over a
field of characteristic zero.  Both parts of the library let them act on the column vectors of length two; the
two actions are the same.

## Main results

* `Published3.Links.NaturalModule.naturalModule_agreement`
-/

noncomputable section

namespace Published3.Links.NaturalModule

open QuantumGroup

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- The elements of the quantum group at `ζ` act by the same matrices. -/
theorem naturalSpecialisation_otherEquiv
    (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ) :
    Canon.naturalSpecialisation ζ (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) =
      RestrictedSl2.naturalMatrix k ζ u := by
  refine DFunLike.congr_fun (f := (Canon.naturalSpecialisation ζ).comp
    (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ).toAlgHom)
    (g := RestrictedSl2.naturalMatrix k ζ)
    (RestrictedUq.algHom_ext _ k ζ (fun i r => ?_) (fun i r => ?_) fun μ => ?_) u
  · obtain rfl := Subsingleton.elim i 0
    exact (congrArg (Canon.naturalSpecialisation ζ)
      (RestrictedUq.otherEquiv_E (CartanDatum.typeA 1) k ζ 0 r)).trans
        ((NaturalMatrix.naturalSpecialisation_dividedE ζ r).trans
          ((Sl2Weyl.EDiv_one_eq ζ r).trans (RestrictedSl2.naturalMatrix_E k ζ 0 r).symm))
  · obtain rfl := Subsingleton.elim i 0
    exact (congrArg (Canon.naturalSpecialisation ζ)
      (RestrictedUq.otherEquiv_F (CartanDatum.typeA 1) k ζ 0 r)).trans
        ((NaturalMatrix.naturalSpecialisation_dividedF ζ r).trans
          ((Sl2Weyl.FDiv_one_eq ζ r).trans (RestrictedSl2.naturalMatrix_F k ζ 0 r).symm))
  · refine (congrArg (Canon.naturalSpecialisation ζ)
      (RestrictedUq.otherEquiv_K (CartanDatum.typeA 1) k ζ μ)).trans
        ((NaturalMatrix.naturalSpecialisation_K ζ μ).trans ?_)
    rw [RestrictedSl2.naturalMatrix_K, Nat.cast_one]

/-- **The natural module.**  An element of the quantum group at `ζ` acts on the natural module of
the proofs as it acts on the official natural module. -/
theorem naturalModule_agreement
    (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ) (v : Fin 2 → k) :
    (Canon.NaturalModule.naturalModule ζ).toSMul.smul
        (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) v =
      (RestrictedSl2.naturalModule ζ).ρ u v :=
  congrArg (fun A => Matrix.mulVec A v) (naturalSpecialisation_otherEquiv ζ u)

end Published3.Links.NaturalModule
