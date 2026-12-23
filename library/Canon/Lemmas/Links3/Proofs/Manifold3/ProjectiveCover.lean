import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Manifold3.ProjectiveFundamentalCycle
import Canon.Lemmas.Skein.ProjectiveSpace.Cover
import Canon.Published3.Topology.ProjectiveCover

/-!
# The double covering of real projective three-space

`Manifold3.projectiveCoverMap` maps the unit sphere of `ℝ⁴` onto the orbit space of the unit
quaternions under `{1, -1}`.  The official `Published3.projectiveCover 3` maps it onto the space of
lines through the origin of `ℝ⁴`.  A diffeomorphism of the two models of real projective three-space
carries one to the other.

## Main result

* `Published3.Links.exists_diffeomorph_projectiveCoverMap`: the two coverings agree.
-/

open scoped ContDiff Manifold

namespace Published3.Links

/-- The covering of the orbit space of the unit quaternions under `{1, -1}` by the sphere becomes
the covering of the space of lines under a diffeomorphism of the two projective spaces. -/
theorem exists_diffeomorph_projectiveCoverMap :
    ∃ e : Manifold3.SphereQuotient Quaternion.signSubgroup ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ FinRealProjectiveSpace 3,
      ∀ x, e (Manifold3.projectiveCoverMap x) = projectiveCover 3 x :=
  Skein.RP3.isLocalDiffeomorph_projectiveCover.exists_diffeomorph_comp_eq
    FinRealProjectiveSpace.isLocalDiffeomorph_proj Manifold3.projectiveCover_surjective
    (FinRealProjectiveSpace.surjective_proj 3) fun x y =>
      Manifold3.projectiveCover_eq_iff.trans <| Iff.trans
        (by rw [eq_comm, @eq_comm _ y, neg_eq_iff_eq_neg])
        FinRealProjectiveSpace.proj_eq_proj_iff.symm

end Published3.Links
