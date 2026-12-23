import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.DividedPower

/-!
# Products of divided powers in the categorified quantum group

A signed sequence with divided powers labels the horizontal composite of the divided power
1-morphisms of its entries.
-/

noncomputable section

open CategoryTheory

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation

variable (R P) in
/-- The 1-morphism `E_s 1_λ` of a signed sequence with divided powers `s`: the horizontal composite
of the divided powers of its entries, the first entry leftmost. It is the summand of the path of
the expanded sequence that the horizontal product of the idempotents of the entries cuts out.


-/
def dividedPowerSequence : ∀ (s : List (SignedIndex I × ℕ)) {lam mu : X},
    lam + R.seqWeight (expandDivided s) = mu → (presentation R P).Completion lam mu
  | [], _, _, h => Completion.of ⟨[], h, 0⟩
  | p :: s, lam, mu, h =>
    Completion.hcomp (mu := lam + R.seqWeight (expandDivided s))
      (dividedPower R P p.1 p.2 (by
        rw [← h, expandDivided_cons, RootDatum.seqWeight_append]
        abel))
      (dividedPowerSequence s rfl)

end CategorifiedQuantumGroup

end Canon
