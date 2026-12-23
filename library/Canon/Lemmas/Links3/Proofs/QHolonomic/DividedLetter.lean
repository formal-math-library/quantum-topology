import Canon.Lemmas.QHolonomic.SimpleLie.BraidElt

/-!
# Letters and words in divided powers

In the proof that the coloured invariants of simple Lie algebras are `q`-holonomic a letter stands
for a divided power of a generator of the quantum group, with an integer as exponent
(`QuantumGroup.letterElt`), and the terms of the braid element have words of three letters
(`QuantumGroup.braidWord`).  They are the official divided powers `QuantumGroup.dividedPowerB` of
the generators and products of three of them; with a negative exponent they are zero.

## Main results

In the namespace `Published3.Links.DividedLetter`:

* `letterElt_E`, `letterElt_F`: the letters are the divided powers of the generators.
* `wordElt_braidWord`: the word of the braid element is the product
  `E_i^(k 0) F_i^(k 1) E_i^(k 2)` of three divided powers.
-/

open QuantumGroup

namespace Published3.Links.DividedLetter

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K] (s : Kˣ)

/-- The letter of `E_i` with exponent `a` is the divided power `E_i^(a)`, and zero for negative
`a`. -/
theorem letterElt_E (i : I) (a : ℤ) :
    letterElt C s (true, i, a) = if 0 ≤ a then dividedPowerB ((s ^ C.index) ^ C.d i)
      (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) a.toNat else 0 :=
  rfl

/-- The letter of `F_i` with exponent `a` is the divided power `F_i^(a)`, and zero for negative
`a`. -/
theorem letterElt_F (i : I) (a : ℤ) :
    letterElt C s (false, i, a) = if 0 ≤ a then dividedPowerB ((s ^ C.index) ^ C.d i)
      (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) a.toNat else 0 :=
  rfl

/-- The word of the braid element with the exponents `k` is the product
`E_i^(k 0) F_i^(k 1) E_i^(k 2)` of divided powers, and zero if an exponent is negative. -/
theorem wordElt_braidWord (i : I) (k : Fin 3 → ℤ) :
    wordElt C s ((braidWord i).eval k) =
      if ∀ j, 0 ≤ k j then
        dividedPowerB ((s ^ C.index) ^ C.d i) (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)
            (k 0).toNat *
          dividedPowerB ((s ^ C.index) ^ C.d i) (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)
            (k 1).toNat *
          dividedPowerB ((s ^ C.index) ^ C.d i) (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)
            (k 2).toNat
      else 0 := by
  have h : (braidWord i).eval k = [(true, i, k 0), (false, i, k 1), (true, i, k 2)] := rfl
  rw [h, wordElt_cons, wordElt_cons, wordElt_cons, wordElt_nil, mul_one, letterElt_E, letterElt_F,
    letterElt_E]
  split_ifs with h0 h1 h2 hk hk hk hk <;> simp_all [Fin.forall_fin_succ, mul_assoc]

end Published3.Links.DividedLetter
