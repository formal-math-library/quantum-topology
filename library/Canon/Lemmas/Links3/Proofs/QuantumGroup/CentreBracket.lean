/-
The Poisson algebras on the centre and on the l-centre have the official bracket.
-/
import Canon.Lemmas.QuantumGroup.DCK.LCenterCoordinates

/-!
# Poisson brackets on the centre of the specialised form

The proofs about the coadjoint action make the centre of the specialised De Concini–Kac form `U_ζ`
and, in coordinates, the `l`-centre into Poisson algebras.  The brackets of these are the official
bracket of central elements, the relation `QuantumGroup.Uq.deConciniKacSpecialization.IsBracket`.

## Main results

* `Published3.Links.CentreBracket.isBracket_iff_centreBracket`: the bracket of central elements.
* `Published3.Links.CentreBracket.isBracket_iff_centrePoisson`: the Poisson algebra on the centre.
* `Published3.Links.CentreBracket.isBracket_iff_lCenterBracket`: the Poisson algebra on the
  `l`-centre.
-/

namespace Published3.Links.CentreBracket

open QuantumGroup QuantumGroup.Uq QuantumGroup.Uq.deConciniKacSpecialization

section Centre

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- **The value of the official bracket of two central elements is their `centreBracket`.** -/
theorem isBracket_iff_centreBracket {a b c : deConciniKacSpecialization k C ζ}
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    IsBracket k (RootDatum.rootLattice C) ζ a b c ↔ c = Uq.centreBracket a b :=
  Uq.isBracket_iff_centrePoisson ⟨a, ha⟩ ⟨b, hb⟩ c

/-- **The value of the official bracket of two central elements is their bracket in the Poisson
algebra `centrePoisson`.** -/
theorem isBracket_iff_centrePoisson
    (a b c : Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    IsBracket k (RootDatum.rootLattice C) ζ (a : deConciniKacSpecialization k C ζ)
        (b : deConciniKacSpecialization k C ζ) (c : deConciniKacSpecialization k C ζ) ↔
      c = (Uq.centrePoisson k C ζ).bracket a b := by
  rw [Uq.isBracket_iff_centrePoisson, Subtype.coe_inj]

end Centre

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k]
  {C : CartanDatum I} {ζ : kˣ} {l : ℕ} {w : List I}

/-- **The value of the official bracket of two elements of the `l`-centre is their bracket in the
Poisson algebra `lCenterBracket`**, read in the coordinates of the `l`-centre. -/
theorem isBracket_iff_lCenterBracket (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    (f g h : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    IsBracket k (RootDatum.rootLattice C) ζ
        (lCenterEquiv hC hl hodd hd hζ hw f : deConciniKacSpecialization k C ζ)
        (lCenterEquiv hC hl hodd hd hζ hw g : deConciniKacSpecialization k C ζ)
        (lCenterEquiv hC hl hodd hd hζ hw h : deConciniKacSpecialization k C ζ) ↔
      h = (Uq.lCenterBracket hC hl hodd hd hζ hw).bracket f g := by
  rw [isBracket_iff_centreBracket (coe_lCenterEquiv_mem_center hC hl hodd hd hζ hw f)
    (coe_lCenterEquiv_mem_center hC hl hodd hd hζ hw g), ← coe_lCenterEquiv_bracket,
    Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq]

end Published3.Links.CentreBracket
