import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The sequence of divided powers of a word of simple reflections

For a root datum with weight lattice `X`, a word `𝐰 = (i₁, …, i_k)` of simple roots and a weight
`λ`, the sequence `𝐢^λ_𝐰` lists the simple roots of the word, each with an integer power: the
`j`-th power is the pairing of the weight `s_{i_{j-1}} ⋯ s_{i_1} λ` with the simple coroot of
`i_j`.

## Main definition

* `RootPairing.Base.extremalSequence`: the sequence `𝐢^λ_𝐰`.
-/

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

/-- The sequence `𝐢^λ_𝐰` of a word `𝐰 = (i₁, …, i_k)` of simple roots and a weight `λ`: its `j`-th
entry is the simple root `i_j` with the power `⟨w_{j-1} λ, α_{i_j}^∨⟩`, where
`w_j λ = s_{i_j} ⋯ s_{i_1} λ` comes from `λ` by the simple reflections of the word, applied one
after another, `s_{i_1}` first.

See more: webster-knot-invariants-higher-rep p.70
See more: webster-knot-invariants-higher-rep p.71
Convention: the weight lattice is the module of the roots of a root pairing over `ℤ` and the simple roots are the support of a base; the entry `i^{(n)}` is the pair `(i, n)`; the word need not be reduced. -/
def extremalSequence (b : P.Base) : List b.support → X → List (b.support × ℤ)
  | [], _ => []
  | i :: w, μ => (i, P.toLinearMap μ (P.coroot i)) :: extremalSequence b w (P.reflection i μ)

end RootPairing.Base
