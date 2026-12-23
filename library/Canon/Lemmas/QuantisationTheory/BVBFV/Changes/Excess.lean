/-
Operators on states that raise the excess of letters `𝔸` over letters `𝔹`.
-/
import Canon.FieldTheoryResults.BVBFV.Conjugation

/-!
# The excess of `𝔸` over `𝔹`

A list of boundary fields has an excess: the number of its letters `𝔸` less that of its letters
`𝔹`.  Multiplication by a constant keeps it.  In BF theory, where every vertex has two `A` and one
`B`, the operators of a change of data can be chosen such that they raise it.

## Main definitions

* `QuantisationTheory.BVBFV.HasMoreA`: theories whose vertices have more `A` than `B`.
* `QuantisationTheory.BVBFV.excessRaising`: operators that raise the excess.

This file contains auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

/-- The excess of the fields `w` of a vertex: the number of `A` less that of `B`. -/
def vertexExcess {m : ℕ} (w : Fin m → ι ⊕ ι) : ℤ :=
  ∑ p, (w p).elim (fun _ => 1) fun _ => -1

/-- Every vertex has more fields `A` than fields `B`, as in BF theory. -/
def HasMoreA {α : Type} {m : α → ℕ} (w : (v : α) → Fin (m v) → ι ⊕ ι) : Prop :=
  ∀ v, 0 < vertexExcess (w v)

/-- The excess of a list of variables: the number of letters `𝔸` of its composite fields less that
of letters `𝔹`. -/
def listExcess (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) : ℤ :=
  (l.map fun x => x.1.elim (fun _ => (0 : ℤ)) fun c =>
    if c.1 then (c.2.1.1.length : ℤ) else -c.2.1.1.length).sum

variable (P ι deg) in
/-- The operators that **raise the excess** of `𝔸` over `𝔹`: the image of a state without terms of
excess below `c` has none of excess `c` or less. -/
def excessRaising : Submodule (LaurentSeries ℂ) (StateOperator P ι deg) where
  carrier := {T | ∀ (c : ℤ) F, (∀ l, listExcess l < c → F.1 l = 0) →
    ∀ l, listExcess l ≤ c → (T F).1 l = 0}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' h h' c F hF l hl :=
    (congrArg₂ (· + ·) (h c F hF l hl) (h' c F hF l hl)).trans (add_zero _)
  smul_mem' z _ h c F hF l hl := (congrArg (z * ·) (h c F hF l hl)).trans (mul_zero z)

end QuantisationTheory.BVBFV
