import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.AdaptedTube
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Framing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.OrientedTubeRestrict

/-!
# A Seifert surface meets some tube about the knot in a collar

A knot with a Seifert surface has an orientation-preserving Seifert-framed tube which the surface
meets exactly in the collar swept out by the radii towards the longitude: the solid torus in a
tube adapted to the surface.

## Main results

* `Canon.SeifertSurface.exists_collarTube`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon.SeifertSurface

/-- A tube about the boundary knot meeting the surface in the radii towards the longitude. -/
theorem exists_collarTube {K : Knot} (F : SeifertSurface K.1) :
    ∃ τ : SolidTorus → SphereThree, IsTube τ ∧ IsOrientationPreservingTube τ ∧
      IsSeifertFramed τ ∧ tubeCore τ = K.1.sphereImage ∧
      toSphereThree '' F.carrier ∩ range τ =
        τ '' {p | ∃ r ∈ Icc (0 : ℝ) 1, (p.2 : ℂ) = r} := by
  obtain ⟨f, -, -, hf, -, -, hor, hcar, -⟩ := F.exists_adaptedTube
  let τ : SolidTorus → SphereThree := fun p => toSphereThree (f (p.1, p.2))
  have hτ : IsTube τ := ⟨toSphereThree ∘ f, isOpenEmbedding_toSphereThree.comp hf, fun _ => rfl⟩
  have hcore : tubeCore τ = K.1.sphereImage := hor.range_core
  refine ⟨τ, hτ, hor.isOrientationPreservingTube_restrict,
    F.isSeifertFramed_of_longitude_subset hτ hcore fun z => ⟨_, (hcar z 1).2 (by simp), rfl⟩,
    hcore, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, p, hp⟩
    obtain ⟨h1, h2⟩ := (hcar p.1 p.2).1 (toSphereThree_injective hp ▸ hy)
    exact ⟨p, ⟨(p.2 : ℂ).re, ⟨h2, (Complex.re_le_norm _).trans (mem_closedBall_zero_iff.1 p.2.2)⟩,
      Complex.ext rfl (by simpa using h1)⟩, hp⟩
  · rintro ⟨p, ⟨s, hs, he⟩, rfl⟩
    exact ⟨⟨_, (hcar p.1 p.2).2 (by simp [he, hs.1]), rfl⟩, p, rfl⟩

end Canon.SeifertSurface

end
