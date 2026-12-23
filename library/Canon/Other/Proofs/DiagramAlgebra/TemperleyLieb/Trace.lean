import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Category

/-!
# The trace of the Temperley–Lieb category

The trace of an endomorphism of `n` points closes up all strands and evaluates every circle of
the resulting picture to the loop value.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory

namespace PlanarMatching

variable {n : ℕ}

/-- The equivalence of boundary points of a diagram that lie on one circle of its closure, in
which the bottom and top points with the same number are joined. -/
def closureSetoid (D : PlanarMatching n n) : Setoid (Fin n ⊕ Fin n) :=
  Relation.EqvGen.setoid fun x y => D.partner x = y ∨ x.swap = y

/-- The number of circles obtained by closing up all strands of a diagram on `n` strands. -/
def closureCount (D : PlanarMatching n n) : ℕ :=
  Nat.card (Quotient (closureSetoid D))

end PlanarMatching

namespace TL

variable {R : Type u} [CommRing R] {δ : R}

/-- The categorical (quantum) trace of an endomorphism in the Temperley–Lieb category: the
linear extension of the rule that closes up all strands of a diagram, joining each bottom point
to the top point above it, and gives a factor `δ` for each circle so formed.


-/
def closureTrace {X : TLCat δ} : (X ⟶ X) →ₗ[R] R :=
  (basis δ X.n X.n).constr R fun D => δ ^ D.closureCount

end TL

end Canon
