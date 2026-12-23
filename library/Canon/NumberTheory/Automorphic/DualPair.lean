import Canon.NumberTheory.Automorphic.Ramanujan.Exceptional
import Mathlib.Algebra.Group.Conj

universe u

open CategoryTheory

namespace Set

variable {G : Type*}

/-- `S` is a set of representatives of the conjugacy classes of `G` (Arthur's `{Γ}`, for
`G = Γ`): every conjugacy class of `G` meets `S` in exactly one element.
See more: arthur-intro-trace-formula, p. 8-9, prose preceding (1.3).
Catalogue: nt-not-notation-and-for-conjugacy-class-representatives-and-central. -/
def IsConjClassReps [Monoid G] (S : Set G) : Prop :=
  ∀ c : ConjClasses G, ∃! g, g ∈ S ∧ ConjClasses.mk g = c

/-- `Ω_γ`, the centralizer of `γ` in a subset `Ω ⊆ G`: the `x ∈ Ω` with `x γ = γ x`. So
`Γ_γ = Γ ∩ G_γ` is the centralizer of `γ` in a subgroup `Γ`, and `G_γ = univ.centralizerIn γ`.
See more: arthur-intro-trace-formula, p. 8-9, prose preceding (1.3).
Catalogue: nt-not-notation-and-for-conjugacy-class-representatives-and-central. -/
def centralizerIn [Mul G] (Ω : Set G) (γ : G) : Set G :=
  {x ∈ Ω | Commute x γ}

end Set
