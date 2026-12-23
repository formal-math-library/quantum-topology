import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Carvings of a 3-manifold

A carving of a compact 3-manifold with boundary is a compact surface with a band, proper in the
manifold and injective on fundamental groups, together with slabs that cut what is left off the
band into balls, one in each component. The surface left off the band is painted in two colours:
the boundary of the manifold and the two sides of the band. The rims of the slabs cross the
curves between the colours.

## Main definitions

* `Canon.Carving`
* `Canon.Carving.outer`, `Canon.Carving.bandSides`, `Canon.Carving.seam`: the colours and the
  curves between them.
* `Canon.Carving.IsTransverse`, `Canon.Carving.crossingCount`
* `Canon.Carving.IsTight`: what makes every piece a prism.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- A surface with a band in `W` and slabs cutting what is left into balls, one in each
component. -/
structure Carving (W : Type) [TopologicalSpace W] where
  /-- The surface. -/
  surface : Type
  /-- Its topology. -/
  [topology : TopologicalSpace surface]
  isSurface : IsTopologicalManifoldWithBoundary 2 surface
  isCompact_surface : CompactSpace surface
  /-- The band. -/
  band : surface × Icc (-1 : ℝ) 1 → W
  isEmbedding_band : IsEmbedding band
  band_mem_boundary_iff : ∀ q, band q ∈ manifoldBoundary 3 W ↔ q.1 ∈ manifoldBoundary 2 surface
  injective_core : ∀ g, Injective (FundamentalGroup.map
    (⟨fun g => band (g, ⟨0, by norm_num⟩),
      isEmbedding_band.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(surface, W)) g)
  /-- The number of slabs. -/
  numSlabs : ℕ
  /-- The slabs. -/
  slab : Fin numSlabs → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → W
  slabsInBody : SlabsInBody slab (band '' {q | |(q.2 : ℝ)| < 1})ᶜ
    ((manifoldBoundary 3 W \ band '' {q | |(q.2 : ℝ)| < 1}) ∪ band '' {q | |(q.2 : ℝ)| = 1})
  nonempty_homeomorph_ball : ∀ z ∈ slabComplement slab (band '' {q | |(q.2 : ℝ)| < 1})ᶜ,
    Nonempty (connectedComponentIn (slabComplement slab (band '' {q | |(q.2 : ℝ)| < 1})ᶜ) z ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  subset_ball : ∀ z ∈ slabComplement slab (band '' {q | |(q.2 : ℝ)| < 1})ᶜ,
    connectedComponentIn (band '' {q | |(q.2 : ℝ)| < 1})ᶜ z ∩
        slabComplement slab (band '' {q | |(q.2 : ℝ)| < 1})ᶜ ⊆
      connectedComponentIn (slabComplement slab (band '' {q | |(q.2 : ℝ)| < 1})ᶜ) z

namespace Carving

variable {W : Type} [TopologicalSpace W] (K : Carving W)

instance : TopologicalSpace K.surface := K.topology

instance : CompactSpace K.surface := K.isCompact_surface

/-- What is left off the open band. -/
def body : Set W := (K.band '' {q | |(q.2 : ℝ)| < 1})ᶜ

/-- What is left off the open band and the open slabs: the balls. -/
def balls : Set W := slabComplement K.slab K.body

/-- The colour of the boundary of the manifold. -/
def outer : Set W := manifoldBoundary 3 W \ K.band '' {q | |(q.2 : ℝ)| < 1}

/-- The colour of the two sides of the band. -/
def bandSides : Set W := K.band '' {q | |(q.2 : ℝ)| = 1}

/-- The curves between the colours. -/
def seam : Set W :=
  K.band '' {q | |(q.2 : ℝ)| = 1 ∧ q.1 ∈ manifoldBoundary 2 K.surface}

/-- The rim of the slab `i` at the height `t`. -/
def rim (i : Fin K.numSlabs) (t : Icc (-1 : ℝ) 1) : Set W :=
  K.slab i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ w.2 = t}

/-- The crossings of the middle rim of the slab `i`, as points of its circle. -/
def crossings (i : Fin K.numSlabs) : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {z | ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ K.slab i (z, ⟨0, by norm_num⟩) ∈ K.seam}

/-- The rims cross the seam at finitely many points, and straight through their bands. -/
structure IsTransverse : Prop where
  finite_crossings : ∀ i, (K.crossings i).Finite
  slab_mem_seam_iff : ∀ i (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) t,
    ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 →
    (K.slab i (z, t) ∈ K.seam ↔ K.slab i (z, ⟨0, by norm_num⟩) ∈ K.seam)

/-- The number of crossings. -/
def crossingCount : ℕ := ∑ i, (K.crossings i).ncard

/-- A transverse carving in which each rim crosses the seam four times or more, each piece of the
seam in a ball runs from one face to another, and each ball has at most two pieces of the
boundary. -/
structure IsTight : Prop where
  isTransverse : K.IsTransverse
  four_le_crossings : ∀ i, 4 ≤ (K.crossings i).ncard
  seam_meets_slab : ∀ x ∈ K.seam,
    (connectedComponentIn K.seam x ∩ ⋃ i, range (K.slab i)).Nonempty
  seam_ends_ne : ∀ p q z w, slabFace K.slab q w ∈
      connectedComponentIn (K.seam ∩ K.balls) (slabFace K.slab p z) →
    slabFace K.slab p z ∈ K.seam → slabFace K.slab q w ≠ slabFace K.slab p z → p ≠ q
  encard_outer_pieces : ∀ z ∈ K.balls, ∀ s : Set W,
    s ⊆ connectedComponentIn K.balls z ∩ K.outer →
    (∀ x ∈ s, ∀ y ∈ s, y ∈ connectedComponentIn (connectedComponentIn K.balls z ∩ K.outer) x →
      x = y) → s.encard ≤ 2

end Carving

end Canon

end
