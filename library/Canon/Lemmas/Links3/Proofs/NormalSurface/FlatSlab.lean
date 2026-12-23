import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.Published3.Topology.BicollarSlab
import Canon.Published3.Triangulation.CharacteristicMap

/-!
# The slabs about a flat surface

A flat surface in a triangulation has in every tetrahedron the parallel discs at small distances
from its discs, and these fill the slabs about the surface.  If the surface has two sides, its slabs
are those of a product neighbourhood.

## Main results

* `Published3.Links.FlatSlab.toSpace_eq`: the map of a tetrahedron into the glued space.
* `Published3.Links.FlatSlab.exists_flatSlab_eq`: the slabs of a surface with two sides.
-/

open NormalSurfaces Set Topology

namespace Published3.Links.FlatSlab

variable {τ : Type} {g : TetrahedralGluing τ}

/-- **The map of a tetrahedron into the glued space is the characteristic map.** -/
theorem toSpace_eq (t : τ) : toSpace g t = characteristicMap g t := rfl

variable {x : τ × Fin 10 → ℕ} {ν : τ × Fin 10 × ℕ → ZMod 2} {η : ℝ}

/-- A larger set of heights has a larger slab. -/
theorem flatSlab_mono {R R' : Set ℝ} (h : R ⊆ R') : flatSlab g x R ⊆ flatSlab g x R' := by
  refine iUnion_mono fun t => image_mono ?_
  rintro y ⟨k, j, hj, hy⟩
  exact ⟨k, j, hj, h hy⟩

/-- The offset of a point in the slab of a symmetric set of heights is in that set, whichever side
is the positive one. -/
theorem flatOffset_mem (hx : IsFlatCoordinates g x) (hν : IsSideChoice g x ν) {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hR : ∀ r ∈ R, |r| < 1 / 2) {z : g.space} (hz : z ∈ flatSlab g x R) :
    flatOffset g x ν z ∈ R := by
  obtain ⟨t, y, ⟨k, j, hj, hy⟩, rfl⟩ : ∃ t, z ∈ toSpace g t '' flatBand x t R := mem_iUnion.1 hz
  rw [hx.flatOffset_toSpace hν hj (hR _ hy), signedBy]
  split_ifs
  exacts [hy, hneg _ hy]

/-- **The slabs about a flat surface with two sides are those of a product neighbourhood.**  The
collar of half width `η` is a product neighbourhood of the surface, with the heights scaled from
`(-η, η)` to the real line, and the slab of a symmetric set `R` of heights below `η` is its part
over `R`. -/
theorem exists_flatSlab_eq [Finite τ] (hx : IsFlatCoordinates g x) (hν : IsSideChoice g x ν)
    (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ C : (⟨Subtype.val, continuous_subtype_val⟩ : C(flatSurface x g, g.space)).Bicollar,
      ⇑C.toFun = flatCollar g x ν η ∧ ∀ R : Set ℝ, (∀ r ∈ R, -r ∈ R) → (∀ r ∈ R, |r| < η) →
        flatSlab g x R = Bicollar.slab C (collarHeight η ⁻¹' R) := by
  obtain ⟨ho, hr, h0⟩ := hx.isOpenEmbedding_flatCollar hν hη hη'
  refine ⟨⟨⟨flatCollar g x ν η, ho.continuous⟩, ho, h0⟩, rfl, fun R hneg hR => ?_⟩
  have hsmall : ∀ r : ℝ, |collarHeight η r| < 1 / 2 := fun r =>
    (abs_collarHeight_lt hη r).trans hη'
  have hS : ∀ z : flatSurface x g, (z : g.space) ∈ flatSlab g x {r | |r| ≤ 0} := fun z =>
    flatSlab_mono (by simp) (hx.flatSlab_singleton.ge z.2)
  ext z
  constructor
  · intro hz
    obtain ⟨⟨w, s⟩, rfl⟩ := hr.ge (flatSlab_mono hR hz)
    refine ⟨(w, s), ⟨mem_univ _, ?_⟩, rfl⟩
    have h := flatOffset_mem hx hν hneg (fun r hr => (hR r hr).trans hη') hz
    rwa [flatCollar, ((hx.flatShift_spec hν (by norm_num) (hS w)).2.2 _ (hsmall s)).1] at h
  · rintro ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩
    exact ((hx.flatShift_spec hν (by norm_num) (hS w)).2.2 _ (hsmall s)).2.2 R hs (hneg _ hs)

end Published3.Links.FlatSlab
