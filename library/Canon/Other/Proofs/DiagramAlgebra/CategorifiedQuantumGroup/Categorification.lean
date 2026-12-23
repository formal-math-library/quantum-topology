import Canon.Other.Proofs.QuantumGroup.SignedSequence
import Canon.Other.Proofs.QuantumGroup.Idempotented

/-!
# The categorified and the idempotented quantum group

Elementary facts that connect the monomials of the integral idempotented quantum group with the
signed sequences that label 1-morphisms of its categorification.
-/

noncomputable section

namespace Canon

namespace RootDatum

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)

/-- A monomial in the generators lies in the integral form. -/
lemma ofSeq_mem_integralForm {lam mu : X} (w : SignedSequence I)
    (h : lam + R.seqWeight w = mu) : R.ofSeq w h ∈ R.integralForm lam mu := by
  have hw : expandDivided (w.map fun s => (s, 1)) = w := by
    clear h
    induction w with
    | nil => rfl
    | cons s w ih => simpa [expandDivided, List.flatMap_cons] using ih
  have h' : lam + R.seqWeight (expandDivided (w.map fun s => (s, 1))) = mu := by rw [hw]; exact h
  have e : R.dividedMonomial (w.map fun s => (s, 1)) h' = R.ofSeq w h := by
    have h1 : ((w.map fun s => (s, 1)).map fun p : SignedIndex I × ℕ =>
        (qFactorial (qVar ^ D.d p.1.index) p.2 : RatFunc ℚ)⁻¹).prod = 1 :=
      List.prod_eq_one fun a ha => by
        simp only [List.map_map, List.mem_map] at ha
        obtain ⟨s, -, rfl⟩ := ha
        simp [qFactorial, qInt, qNat]
    simp only [dividedMonomial, h1, one_smul, hw]
  exact e ▸ R.dividedMonomial_mem_integralForm _ h'

/-- The monomial of a signed sequence, as an element of the integral form.

-/
def integralOfSeq {lam mu : X} (w : SignedSequence I) (h : lam + R.seqWeight w = mu) :
    R.integralForm lam mu :=
  ⟨R.ofSeq w h, R.ofSeq_mem_integralForm w h⟩

/-- The divided power `E_s^(m) 1_λ` (`E_i^(m)` for `s = + i`, `F_i^(m)` for `s = - i`), as an
element of the integral form.

-/
def integralDividedPower {lam mu : X} (s : SignedIndex I) (m : ℕ)
    (h : lam + R.seqWeight (List.replicate m s) = mu) :
    R.integralForm lam mu :=
  ⟨R.dividedMonomial [(s, m)] (by simpa using h), R.dividedMonomial_mem_integralForm _ _⟩

end RootDatum

end Canon
