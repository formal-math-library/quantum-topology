/-
The core of the torus is its `(1, 0)`-curve.
-/
import Canon.Lemmas.Links3.Proofs.Skein.TorusThreaded
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.SphereTorus
import Canon.Skein.TorusThreadedCurve

/-!
# The core of the torus

The proofs about the pretzel knots use the skein of the circle `t ↦ (exp (2 π i t), 1)` of the
torus (`Canon.PretzelTwoThree.torusCore`).  The isomorphism of the two skein algebras of the torus
that thickens links takes it to the official element `(1, 0)_T`, the class of the `(1, 0)`-curve.

## Main result

* `Published3.Links.TorusThreaded.exists_algEquiv_torusCore`
-/

open Skein
open scoped Manifold

noncomputable section

namespace Published3.Links.TorusThreaded

/-- The circle along the first factor has the points `(z, 1)`. -/
theorem range_graphCurve_zero :
    (Canon.PretzelTwoThree.graphCurve (g := fun _ => (0 : ℝ)) contDiff_const fun _ => rfl).range =
      torusCurve 1 0 := by
  have key : ∀ t : ℝ, Canon.PretzelTwoThree.levelPoint (t, 0) =
      (Circle.exp (2 * Real.pi * t) ^ (1 : ℤ), Circle.exp (2 * Real.pi * t) ^ (0 : ℤ)) := by
    simp [Canon.PretzelTwoThree.levelPoint, Canon.Skein.Torus.angleMap]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * t), (key t).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine ⟨s / (2 * Real.pi), (key _).trans ?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]

/-- **The core of the torus is the `(1, 0)`-curve**: the isomorphism of the skein algebras of the
torus that thickens links along their framings sends the skein of the circle along the first factor
to `(1, 0)_T`. -/
theorem exists_algEquiv_torusCore (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A ≃ₐ[R]
        SkeinAlgebra Surface.torusOrientation R A,
      (∀ K U, OtherBridge.thickeningClass K = Quotient.mk _ U →
        e (Canon.SkeinAlgebra.mk _ R A K) = SkeinModule.mk _ R A U) ∧
      e (Canon.PretzelTwoThree.torusCore R A) = torusThreadedCurve R A 1 0 := by
  obtain ⟨e, he, -⟩ := exists_algEquiv_threaded R A
  refine ⟨e, he, ?_⟩
  rw [torusThreadedCurve, if_pos (by simp), curveClass_of_boundaryless, ← range_graphCurve_zero]
  exact he _ _ (OtherBridge.thickeningClass_flatLift _)

end Published3.Links.TorusThreaded
