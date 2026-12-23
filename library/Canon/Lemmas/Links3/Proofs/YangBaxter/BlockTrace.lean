/-
The partial trace over a block of factors is the operator of the partly closed strands.
-/
import Canon.Lemmas.QuantumInvariant.TorusKnot.BlockCrossing
import Canon.Published3.YangBaxter.CloseStrands

/-!
# The partial trace over the last factors, twice

`QuantumInvariant.blockTrace` removes the last factors of a tensor power one at a time, each by a
partial trace weighted by one matrix `G`.  The official `Published3.YangBaxter.closeStrands` closes
the last strands at once, each with an endomorphism of its own.  With `G` on every strand the two
operators are equal.

## Main result

* `Published3.Links.blockTrace_eq_closeStrands`: the two partial traces agree.
-/

namespace Published3.Links

/-- **The partial traces agree**: `QuantumInvariant.blockTrace` is the official
`Published3.YangBaxter.closeStrands` with the same matrix `G` on each of the closed strands. -/
theorem blockTrace_eq_closeStrands {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) {N : ℕ} (k : ℕ) (Z : Matrix (Fin (N + k) → ι) (Fin (N + k) → ι) K) :
    QuantumInvariant.blockTrace G k Z = YangBaxter.closeStrands (fun _ => G) Z := by
  ext b a
  rw [QuantumInvariant.blockTrace_apply]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

end Published3.Links
