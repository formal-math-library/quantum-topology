/-
Two grading shifts of p-DG modules make one.
-/
import Canon.Lemmas.PDG.Derived.Shift
import Canon.Published5.PDGTwoShifts

/-!
# Two grading shifts make one

The natural isomorphism between two grading shifts and their sum that the proofs on derived
categories use is the published one.

## Main results

* `Links5.shiftFunctorCompIso_eq`: the two isomorphisms are equal.
-/

namespace Links5

universe u

/-- The isomorphism `(M{s}){t} ≅ M{r}` of the proofs is the published one. -/
theorem shiftFunctorCompIso_eq {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} (A : PDG.Alg k p δ)
    (s t r : ℤ) (h : t + s = r) :
    PDG.Mod.shiftFunctorCompIso A s t r h = Published5.PDG.shiftFunctorCompIso A s t r h :=
  rfl

end Links5
