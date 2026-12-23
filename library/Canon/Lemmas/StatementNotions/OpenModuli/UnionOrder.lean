/-
The order of the pieces of a union in its orientation.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FlaggedFamilies

/-!
# The order of the pieces of a union

The later of two glued surfaces stands first in the determinant line of their composite, and the
first of two surfaces stands first in that of their union.  So in the orientation of a union the
second surface is the earlier piece: the union of `x` and `y` is the union of strips and `y`
followed by that of `x` and strips, without a sign.

## Main results

* `StatementNotions.OpenModuli.FlaggedFamily.IsUnion.exists_isIso_composite`
-/

open ChainFactorization

universe u

namespace StatementNotions.OpenModuli.FlaggedFamily

variable {L : Type u} {T : OrientationTheory L} {α α' β β' : OpenClosedBoundary L} {n : ℕ}
  {P : Type} [Preorder P] {x : FlaggedFamily T α α' n P} {y : FlaggedFamily T β β' n P}
  {z t : FlaggedFamily T (α.union β) (α'.union β') n P}

/-- The union of `x` and `y` is the union of strips and `y` followed by that of `x` and strips. -/
theorem IsUnion.exists_isIso_composite {s : FlaggedFamily T α α n P}
    {s' : FlaggedFamily T β' β' n P} {u : FlaggedFamily T (α.union β) (α.union β') n P}
    {v : FlaggedFamily T (α.union β') (α'.union β') n P} {i j i' j' k k' p p'}
    (h : IsUnion x y z i j) (hs : IsStrip (.refl α) s) (hs' : IsStrip (.refl β') s')
    (hu : IsUnion s y u i' j') (hv : IsUnion x s' v k k') (ht : IsComposite u v t p p') :
    ∃ φ, IsIso z t φ := by
  obtain ⟨_, _, hx⟩ := x.exists_strip_isComposite hs
  obtain ⟨_, _, hy⟩ := y.exists_isComposite_strip hs'
  obtain ⟨_, _, h'⟩ := hu.interchange hv ht hx hy
  have h := h.exists_isIso h' (.refl _) (.refl _)
  rwa [T.degree_isStrip hs.1, mul_zero, if_pos Even.zero] at h

end StatementNotions.OpenModuli.FlaggedFamily
