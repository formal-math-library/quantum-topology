import Canon.Other.Proofs.Braid.Basic

/-!
# Band generators and the two fundamental braids

The band generators of Birman, Ko and Lee, the half twist `Δ` and the dual fundamental braid `δ`.
-/

namespace Canon.BraidGroup

variable {n : ℕ}

/-- The band generator `a_{ts}` for positions `s < t`: the conjugate of `σ s` by the product
`σ (t-1) ⋯ σ (s+1)`, which interchanges the strands in these two positions in front of the others.


-/
def bandGenerator (s t : Fin n) (h : s < t) : BraidGroup n :=
  (List.ofFn fun k : Fin ((t : ℕ) - s - 1) => σ (n := n) ⟨(t : ℕ) - 1 - k, by omega⟩).prod *
    σ ⟨s, by omega⟩ *
    (List.ofFn fun k : Fin ((t : ℕ) - s - 1) =>
      σ (n := n) ⟨(t : ℕ) - 1 - k, by omega⟩).prod⁻¹

/-- Garside's half twist `Δ`: the product of the blocks `σ 0 ⋯ σ k`, with `k` decreasing from
`n - 2` to `0`.


-/
def halfTwist (n : ℕ) : BraidGroup n :=
  (List.ofFn fun k : Fin (n - 1) =>
    (List.ofFn fun i : Fin (n - 1 - k) => σ (n := n) ⟨i, by omega⟩).prod).prod

/-- The dual Garside element `δ`, the product `σ (n-2) ⋯ σ 1 σ 0` of all generators with the
indices decreasing.


-/
def dualGarsideElement (n : ℕ) : BraidGroup n :=
  (List.ofFn fun k : Fin (n - 1) => σ (n := n) ⟨n - 2 - k, by omega⟩).prod

end Canon.BraidGroup
