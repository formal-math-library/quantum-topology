/-
The characters of the weights that are double braidings with a weight.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair

/-!
# Characters of the weights as double braidings

For factorisable data of a braiding at a root of unity of order `ℓ` every character of the weights
whose `ℓ`-th power is trivial is the double braiding with a weight
(`ShortProofs.IsFactorisableBraiding.exists_bicharacter_eq`).
-/

open QuantumGroup

namespace ShortProofs

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- Every character of the weights with trivial `ℓ`-th power is a double braiding. -/
theorem IsFactorisableBraiding.exists_bicharacter_eq (hD : IsFactorisableBraiding D)
    (hq : G.IsFrobeniusOrder q) {c : Multiplicative Λ →* ℂˣ} (hc : ∀ x, c x ^ orderOf q = 1) :
    ∃ y : Λ, ∀ x, D.bicharacter x y * D.bicharacter y x = c (.ofAdd x) :=
  exists_doubleBraiding_eq (hD.bicharacter_nsmul_left hq)
    (fun x hx => (hD.mem_mugerLattice_iff hq x).1 hx)
    (Nat.zero_lt_one.trans hq.one_lt).ne' hc

end ShortProofs
