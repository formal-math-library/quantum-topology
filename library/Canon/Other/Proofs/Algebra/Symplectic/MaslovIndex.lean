import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.RCLike.Basic

/-!
# Lagrangian subspaces and the Maslov index of a triple

In a real vector space with an alternating form `ω`, a triple of subspaces `A`, `B`, `C` has a
quadratic form on the space of pairs `(a, b) ∈ A × B` with `a + b ∈ C`; its signature is the
Maslov index. For Lagrangians of a symplectic space it is the integer that corrects the weights
when decorated bordisms are glued.
-/

noncomputable section

namespace Canon

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V)

/-- A subspace is Lagrangian for a form when it is its own orthogonal.

-/
def IsLagrangian (L : Submodule ℝ V) : Prop :=
  ω.orthogonal L = L

/-- The pairs `(a, b) ∈ A × B` whose sum lies in `C`; sending a pair to its sum covers
`C ∩ (A + B)`. -/
def maslovSpace (A B C : Submodule ℝ V) : Submodule ℝ (V × V) :=
  A.prod B ⊓ C.comap (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V)

/-- The quadratic form `(a, b) ↦ ω b a` on the pairs of `maslovSpace`, equal to `ω b (a + b)` when
`ω` is alternating. -/
def maslovForm (A B C : Submodule ℝ V) : QuadraticForm ℝ (maslovSpace A B C) :=
  (LinearMap.BilinMap.toQuadraticMap
    (ω.compl₁₂ (LinearMap.snd ℝ V V) (LinearMap.fst ℝ V V))).restrict (maslovSpace A B C)

/-- The Maslov index of a triple of subspaces: the signature of the form that sends
`v = a + b ∈ C`, with `a ∈ A` and `b ∈ B`, to `ω b a`, which is `ω b v` for an alternating `ω`.

-/
def maslovIndex (A B C : Submodule ℝ V) : ℤ :=
  (sigPos (maslovForm ω A B C) : ℤ) - sigNeg (maslovForm ω A B C)

end Canon
