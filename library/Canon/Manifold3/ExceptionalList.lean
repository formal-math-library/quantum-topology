/-
The exceptional list of orientable Seifert manifolds.
-/
import Canon.Manifold3.SeifertInvariants
import Mathlib.Topology.UnitInterval

/-!
# The exceptional list

A compact orientable 3-manifold has at most one Seifert fibration up to isomorphism unless it is on
a short list: the solid torus and the orientable interval bundle over the Klein bottle; the
3-sphere, `S¹ × S²` and the lens spaces; the manifolds fibred both over the sphere, with three
exceptional fibres of multiplicities `2, 2, n`, and over the projective plane; and one flat
manifold, fibred both over the sphere and over the Klein bottle.  The closed manifolds of the list
are given by the normalised Seifert invariants of all their fibrations.

## Main definitions

* `FurtherTheory.IsExceptionalManifold M`: the manifold `M` is on the list.
-/

open Manifold3
open scoped Manifold

universe u

namespace FurtherTheory

/-- The orbits of the free involution `(z, w, t) ↦ (z⁻¹, -w, 1 - t)` of the torus times the
interval.  The quotient is the twisted product `S¹ ×~ S¹ ×~ I`, the orientable interval bundle over
the Klein bottle. -/
def IsExceptionalManifold.twistedInterval : Setoid ((Circle × Circle) × unitInterval) where
  r x y := y = x ∨ y = ((x.1.1⁻¹, -x.1.2), unitInterval.symm x.2)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (by simp)
      trans := by
        rintro x y z (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (by simp) }

/-- The normalised Seifert invariants `(b; ε, g; (α₁, β₁), …, (α_r, β_r))` of the fibrations of
closed manifolds on the exceptional list:

1. the 3-sphere, `S¹ × S²` and the lens spaces, fibred over the sphere with `r ≤ 2`;
2. the manifolds fibred over the sphere with `r = 3` and multiplicities `2`, `2`, `n`, and also
   over the projective plane with `r ≤ 1` and Euler number other than zero;
3. the twisted product `S¹ ×~ S¹ ×~ S¹`, fibred over the Klein bottle with `r = 0` and `b = 0`,
   and also over the sphere with four fibres of multiplicity `2` and `b = -2`.

A normalised pair of multiplicity `2` is `(2, 1)`.  Over the projective plane the Euler number
`b + ∑ β_i / α_i` vanishes only for `b = 0` and `r = 0`: these are the invariants of
`RP³ # RP³`, which has one fibration only. -/
def IsExceptionalManifold.IsSymbol (I : SeifertSymbol) : Prop :=
  (I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs ≤ 2) ∨
  (I.orientableBase = true ∧ I.genus = 0 ∧ ∃ x, I.pairs = {(2, 1), (2, 1), x}) ∨
  (I.orientableBase = false ∧ I.genus = 1 ∧ Multiset.card I.pairs ≤ 1 ∧
    (I.b ≠ 0 ∨ I.pairs ≠ 0)) ∨
  I = ⟨0, false, 2, 0⟩ ∨ I = ⟨-2, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩

/-- The 3-manifold `M` is on the **exceptional list** of orientable Seifert manifolds whose
fibrations are not unique up to isomorphism: it is the solid torus `S¹ × D²`, or the twisted
product `S¹ ×~ S¹ ×~ I`, or a closed manifold that has, for some `C¹` atlas and orientation, a
Seifert fibration with the normalised invariants of `IsExceptionalManifold.IsSymbol`. A closed
connected oriented manifold is on the list exactly when it has two Seifert fibrations that no
homeomorphism of the manifold carries to each other (`FurtherTheory.isExceptionalManifold_iff`). Off
the list a closed oriented manifold has only one fibration up to isomorphism: positive
homeomorphisms keep the normalised invariants
(`FurtherTheory.eq_of_homeomorphPreserves_of_not_isExceptionalManifold`), which determine the
fibration (`Manifold3.SeifertFibration.HasInvariants.exists_homeomorph`). In the notation of the
source these are the closed manifolds of its list, with the slopes of both fibrations
(`FurtherTheory.ExceptionalListTests.isSymbol_iff_slopes`). Whether a closed manifold is on the list
can be told from the invariants of any one of its fibrations
(`FurtherTheory.isExceptionalManifold_iff_isSymbol`).

See more: cfw-positivity-universal-pairing p.24
Convention: manifolds up to homeomorphism; the closed ones are given by the normalised invariants (Orlik's, b = β₀) of their fibrations, so M(0,0;1/2,-1/2,α/β) = M(-1,0;β/α) appears over both bases. -/
def IsExceptionalManifold (M : Type u) [TopologicalSpace M] : Prop :=
  Nonempty (M ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) ∨
  Nonempty (M ≃ₜ Quotient IsExceptionalManifold.twistedInterval) ∨
  ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) 1 M)
    (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M) (I : SeifertSymbol),
    I.IsNormalised ∧ S.HasInvariants o I ∧ IsExceptionalManifold.IsSymbol I

end FurtherTheory
