import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchCut
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The picture of regions in stars

A space made of regions, meeting along faces, and of solid tori is pictured along an arch system
when each region is carried onto the sphere less its own cones and cut strands, all inside a ball,
its star, and a face goes to the two cones of its arch by reflected points. The tori are those of
the strands, with their meridional angles.

## Main definitions

* `Canon.CraneYetter.StarPicture`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CraneYetter

open Link Link.IsOpenTubeFamily

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Regions, faces and solid tori of a space, pictured in stars along an arch system. -/
structure StarPicture {L : Link} {κ : Type} (A : ArchSystem L κ) (ι τ : Type) (Y : Type)
    [TopologicalSpace Y] where
  /-- The regions. -/
  region : ι → Set Y
  isCompact_region : ∀ i, IsCompact (region i)
  /-- The faces. -/
  face : κ → Set Y
  /-- The regions on the two sides of a face. -/
  side : κ → Bool → ι
  face_subset : ∀ t b, face t ⊆ region (side t b)
  mem_face_of_mem_inter : ∀ i i', i ≠ i' → ∀ y ∈ region i ∩ region i',
    ∃ t, y ∈ face t ∧ ({i, i'} : Set ι) ⊆ range (side t)
  /-- The picture of a region. -/
  picture : ι → Y → SphereThree
  continuousOn_picture : ∀ i, ContinuousOn (picture i) (region i)
  injOn_picture : ∀ i, InjOn (picture i) (region i)
  /-- The chart of a star. -/
  star : ι → E → SphereThree
  isOpenEmbedding_star : ∀ i, IsOpenEmbedding (star i)
  /-- The chart of the outside of a star. -/
  outer : ι → E → SphereThree
  isOpenEmbedding_outer : ∀ i, IsOpenEmbedding (outer i)
  outer_eq_star : ∀ i, ∀ v ∈ sphere (0 : E) 1, outer i v = star i v
  image_outer : ∀ i, outer i '' ball 0 1 = (star i '' closedBall 0 1)ᶜ
  disjoint_star : Pairwise fun i i' =>
    Disjoint (star i '' closedBall 0 1) (star i' '' closedBall 0 1)
  cutTubes_subset : A.cutTubes ⊆ ⋃ i, star i '' closedBall 0 1
  cone_subset : ∀ t b, A.openCone t b ∪ A.coneBoundary t b ⊆ star (side t b) '' closedBall 0 1
  image_picture : ∀ i, picture i '' region i =
    ((⋃ (t) (b) (_ : side t b = i), A.openCone t b) ∪ (A.cutTubes ∩ star i '' closedBall 0 1))ᶜ
  disjoint_outer_cone : ∀ t b,
    Disjoint (range (outer (side t b))) (A.openCone t b ∪ A.coneBoundary t b)
  disjoint_outer_cutTubes : ∀ i,
    Disjoint (range (outer i)) (A.cutTubes ∩ star i '' closedBall 0 1)
  /-- A face is what a region carries to the boundary of a cone. -/
  mem_face_iff : ∀ t b, ∀ y ∈ region (side t b),
    (y ∈ face t ↔ picture (side t b) y ∈ A.coneBoundary t b)
  face_match : ∀ t, ∀ y ∈ face t, ∃ x ∈ coneBoundaryModel true,
    picture (side t true) y = A.archMap t x ∧
      picture (side t false) y = A.archMap t (archReflection x)
  /-- The component of a torus. -/
  strand : τ → Fin L.numComponents
  injective_strand : Injective strand
  range_strand : range strand = (range A.ring)ᶜ
  /-- The solid tori. -/
  torus : τ → Circle × ℂ → Y
  continuousOn_torus : ∀ Δ, ContinuousOn (torus Δ) {p | ‖p.2‖ ≤ 1}
  torus_eq_imp : ∀ Δ Δ', ∀ p ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1}, ∀ p' ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1},
    torus Δ p = torus Δ' p' → Δ = Δ' ∧ p = p'
  exists_region : ∀ Δ p, ‖(p : Circle × ℂ).2‖ = 1 → ∃ i, torus Δ p ∈ region i
  /-- Only boundary points of a torus lie in regions, and they keep their meridional angle. -/
  picture_torus : ∀ i Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 → torus Δ p ∈ region i →
    ‖p.2‖ = 1 ∧ picture i (torus Δ p) ∉ range (outer i) ∧ picture i (torus Δ p) ∉ A.middle ∧
      ∃ b : Circle, picture i (torus Δ p) = sphereTube A.tube (strand Δ) (b, (p.1 : ℂ))
  cover : ∀ y, (∃ i, y ∈ region i) ∨ ∃ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 ∧ torus Δ p = y

end Canon.CraneYetter

end
