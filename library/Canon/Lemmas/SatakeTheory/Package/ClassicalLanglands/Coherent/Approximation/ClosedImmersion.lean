import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Closedness of immersions descends along affine limits

An immersion of quasi-compact schemes over a stage of a cofiltered diagram with affine transition
maps whose base change to the limit is a closed immersion becomes a closed immersion at some
stage. This needs no finiteness of the immersion beyond quasi-compactness.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SatakePackage.GLCoherent

/-- The range of a base change is the preimage of the range. -/
theorem range_of_isPullback {P Q P' Q' : Scheme.{u}} {a : P' ⟶ Q'} {v : P' ⟶ P} {u : Q' ⟶ Q}
    {g : P ⟶ Q} (h : IsPullback a v u g) : Set.range a = u ⁻¹' Set.range g := by
  rw [← h.isoPullback_hom_fst, ← Scheme.Pullback.range_fst]
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ]

end SatakePackage.GLCoherent
