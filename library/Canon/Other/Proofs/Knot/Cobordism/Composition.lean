import Canon.Other.Proofs.Knot.Cobordism.Basic

/-!
# The category operations on link cobordisms

The identity cobordism of a link is the cylinder on it. Two cobordisms that share an end compose
by running the first in the first half of the interval and the second in the second half.
-/

noncomputable section

namespace Canon.LinkCobordism

variable {L L₀ L₁ L₂ : Link}

/-- The identity cobordism: the cylinder `L × [0, 1]`. At either end its orientation is that of
`L`.

-/
def IsCylinder (S : LinkCobordism L L) : Prop :=
  S.carrier = L.image ×ˢ Set.Icc (0 : ℝ) 1

/-- The cobordism `T` is `S` followed by `S'`: it is `S`, or an isotopic surface, run at double
speed in the first half of the interval and then so for `S'`, orientations included.


-/
def IsComposite (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂)
    (T : LinkCobordism L₀ L₂) : Prop :=
  ∃ S₁ S₁', S.IsIsotopicRelBoundary S₁ ∧ S'.IsIsotopicRelBoundary S₁' ∧
    T.carrier = (fun p => (p.1, p.2 / 2)) '' S₁.carrier ∪
      (fun p => (p.1, (1 + p.2) / 2)) '' S₁'.carrier ∧
    (∀ p u v, S₁.IsPositiveFrame p u v →
      T.IsPositiveFrame (p.1, p.2 / 2) (u.1, u.2 / 2) (v.1, v.2 / 2)) ∧
    ∀ p u v, S₁'.IsPositiveFrame p u v →
      T.IsPositiveFrame (p.1, (1 + p.2) / 2) (u.1, u.2 / 2) (v.1, v.2 / 2)

end Canon.LinkCobordism
