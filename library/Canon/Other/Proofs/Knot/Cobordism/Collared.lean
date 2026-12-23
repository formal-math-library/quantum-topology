import Canon.Other.Proofs.Knot.Cobordism.Basic

/-!
# Cobordisms with product collars

Cobordisms that are cylinders on their two links near the ends of the slab can be stacked. They
are compared by smooth isotopies that rest near the ends.

## Main definitions

* `Canon.LinkCobordism.IsCollared`: near both ends the cobordism is a cylinder on its link;
* `Canon.LinkCobordism.IsIsotopicRelCollars`: smooth isotopy fixed near both ends;
* `Canon.CollaredCobordism`: a cobordism that has product collars.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- Near each end the cobordism is the cylinder on the link there: for some `ε > 0` its slices at
the times in `[0, ε]` cover the first link and those at the times in `[1 - ε, 1]` the last.

-/
def IsCollared (S : LinkCobordism L₀ L₁) : Prop :=
  ∃ ε > 0, ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
    (t ∈ Icc 0 ε → ((x, t) ∈ S.carrier ↔ x ∈ L₀.image)) ∧
    (t ∈ Icc (1 - ε) 1 → ((x, t) ∈ S.carrier ↔ x ∈ L₁.image))

/-- Isotopy of cobordisms fixed near the ends: a smooth family of diffeomorphisms of space-time
from the identity, all of which are the identity outside a band of times `[ε, 1 - ε]`, carries the
first oriented surface onto the second at stage `1`.

-/
def IsIsotopicRelCollars (S S' : LinkCobordism L₀ L₁) : Prop :=
  ∃ F : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ (EuclideanSpace ℝ (Fin 3) × ℝ),
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ => F q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ => (F q.1).symm q.2) ∧
    F 0 = Equiv.refl _ ∧
    (∃ ε > 0, ∀ s p, p.2 ∉ Icc ε (1 - ε) → F s p = p) ∧
    F 1 '' S.carrier = S'.carrier ∧
    ∀ p u v, S.IsPositiveFrame p u v →
      S'.IsPositiveFrame (F 1 p) (fderiv ℝ (F 1) p u) (fderiv ℝ (F 1) p v)

end Canon.LinkCobordism

namespace Canon

/-- An oriented link cobordism that is a cylinder on its links near the two ends of the slab.

-/
structure CollaredCobordism (L₀ L₁ : Link) extends LinkCobordism L₀ L₁ where
  isCollared : toLinkCobordism.IsCollared

end Canon
