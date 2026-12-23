/-
Real projective three-space is homogeneous under isotopies.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Model
import Canon.Lemmas.Manifold3.SphereQuotientIsotopy

/-!
# Rotations of real projective three-space

Real projective three-space is the orbit space of the unit quaternions under `{1, -1}`, and right
multiplication by a unit quaternion is a rotation of it.  Along a curve of unit quaternions the
rotations form an isotopy, which moves any point to any other
(`Skein.RP3.exists_isotopy_apply_eq`).  In the computation of the skein module this is what
carries a ball around one point onto a ball around another.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-- Projective space is homogeneous under diffeomorphisms isotopic to the identity: any point is
moved to any other by the last map of a smooth family of diffeomorphisms `G u` which starts at
the identity; for every orientation all the `G u` preserve it. -/
theorem exists_isotopy_apply_eq (x y : Space) :
    ∃ G : ℝ → Space → Space,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × Space => G p.1 p.2) ∧
      (∀ u, Bijective (G u)) ∧
      (∀ (o : Manifold.Orientation (𝓡 3) Space) (u : ℝ), o.Preserves o (G u)) ∧
      G 0 = id ∧ G 1 x = y :=
  Manifold3.SphereQuotient.exists_isotopy_apply_eq Quaternion.signSubgroup x y

end Skein.RP3

end
