import Canon.Other.Proofs.Braid.Basic
import Mathlib.Logic.Relation

/-!
# Markov moves

Markov moves act on braids with any number of strands: conjugation keeps the number, and
stabilisation adds one strand on the right and one crossing of it with its neighbour.
-/

namespace Canon

namespace BraidGroup

/-- The braid `β σ_n^{±1}` on one strand more, where `β` gets a straight strand on the right.
The last generator exists because there is at least one strand.


-/
def stabilization {n : ℕ} (hn : 0 < n) (β : BraidGroup n) (positive : Bool) :
    BraidGroup (n + 1) :=
  inclusion n.le_succ β *
    cond positive (σ ⟨n - 1, by omega⟩) (σ ⟨n - 1, by omega⟩)⁻¹

/-- A single Markov move: a conjugation within the braid group on the same number of strands, a
stabilisation, or its reverse, a destabilisation.


-/
inductive MarkovMove : (Σ n, BraidGroup n) → (Σ n, BraidGroup n) → Prop
  | conjugation {n : ℕ} (α β : BraidGroup n) : MarkovMove ⟨n, β⟩ ⟨n, α⁻¹ * β * α⟩
  | stabilization {n : ℕ} (hn : 0 < n) (β : BraidGroup n) (positive : Bool) :
      MarkovMove ⟨n, β⟩ ⟨n + 1, BraidGroup.stabilization hn β positive⟩
  | destabilization {n : ℕ} (hn : 0 < n) (β : BraidGroup n) (positive : Bool) :
      MarkovMove ⟨n + 1, BraidGroup.stabilization hn β positive⟩ ⟨n, β⟩

/-- Markov equivalence: two braids, on possibly different numbers of strands, are related by a
finite sequence of conjugations, stabilisations and destabilisations.

-/
def MarkovEquivalent {m n : ℕ} (β : BraidGroup m) (γ : BraidGroup n) : Prop :=
  Relation.EqvGen MarkovMove ⟨m, β⟩ ⟨n, γ⟩

end BraidGroup

end Canon
