import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.TangleComplex
-- for the field structure of `ZMod 2`, in which the parities below are read
import Mathlib.Algebra.Field.ZMod

/-!
# Generators of the maps between the complexes of two tangle codes

A pair of tangle codes has a generator of characteristic `χ` when the maps between their complexes
of the parity and quantum degree of a surface of Euler characteristic `χ` form a copy of `ℚ` and
there are none of smaller quantum degree. This is what makes the maps of the steps of a movie
unique up to a factor.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory MatrixFactorization

variable {b : ℕ}

/-- The codes have the same directions at the boundary, and for all markings the morphisms from
`C(D)` to `C(D')⟨χ + c + c'⟩{(n - 1) χ}` in the homotopy category, `c` and `c'` being the numbers of
crossings, form a copy of `ℚ`, and those to a larger shift `{s}` vanish. A map of quantum degree
`q` lands in the shift `{-q}`, so these are the maps of degree `(1 - n) χ` and of smaller ones. -/
def HasGenerator (n : ℕ) (D D' : VirtualTangleDiagram b) (χ : ℤ) : Prop :=
  ∃ h : D'.isInward = D.isInward, ∀ (μ : Marking D) (μ' : Marking D'),
    Nonempty ((μ.tangleComplex n rfl ⟶
      ((shiftFunctor n _ ((χ : ZMod 2) + D.numCrossings + D'.numCrossings)
        (((n : ℤ) - 1) * χ)).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          (μ'.tangleComplex n h)) ≃+ ℚ) ∧
    ∀ s : ℤ, ((n : ℤ) - 1) * χ < s → Subsingleton (μ.tangleComplex n rfl ⟶
      ((shiftFunctor n _ ((χ : ZMod 2) + D.numCrossings + D'.numCrossings)
        s).mapHomotopyCategory (ComplexShape.up ℤ)).obj (μ'.tangleComplex n h))

end Canon.LinkHomology.KhovanovRozansky

end
