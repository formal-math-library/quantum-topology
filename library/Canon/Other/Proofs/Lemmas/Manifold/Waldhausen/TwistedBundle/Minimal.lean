import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.RankWeight
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Carving

/-!
# Least carvings

Carvings are compared by the rank weight of their surfaces: it falls when a surface is cut along
an essential arc or loses a piece that is not simply connected. Among those with one band and one number of slabs the crossings are to be fewest.
A half disc is a circle in the sphere of one ball that runs once through each colour.

## Main definitions

* `Canon.Carving.IsLean`: no piece of the surface is simply connected.
* `Canon.Carving.complexity`: the measure.
* `Canon.Carving.IsCrossingMinimal`
* `Canon.Carving.HalfDisc`, `Canon.Carving.HalfDisc.IsEssential`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Carving

variable {W : Type} [TopologicalSpace W] (K : Carving W)

/-- No piece of the surface is simply connected. -/
def IsLean : Prop :=
  ∀ g : K.surface, Nontrivial (FundamentalGroup K.surface g)

/-- The rank weight of the surface. -/
def complexity : ℕ :=
  surfaceRankWeight K.surface

/-- The rims are transverse to the seam and no system of slabs of as many slabs for the same
body and colours crosses it less. -/
structure IsCrossingMinimal : Prop where
  isTransverse : K.IsTransverse
  crossingCount_le : ∀ K' : Carving W, K'.body = K.body → K'.bandSides = K.bandSides →
    K'.seam = K.seam → K'.numSlabs = K.numSlabs → K'.IsTransverse →
    K.crossingCount ≤ K'.crossingCount

/-- Two arcs in one ball from one point of the seam to another, one in each colour, otherwise off
the seam and apart, and off the slabs. -/
structure HalfDisc where
  /-- The first corner. -/
  source : W
  /-- The second corner. -/
  target : W
  /-- The arc in the boundary of the manifold. -/
  outerArc : Path source target
  /-- The arc in the sides of the band. -/
  bandArc : Path source target
  source_mem : source ∈ K.seam
  target_mem : target ∈ K.seam
  source_ne : source ≠ target
  injective_outerArc : Injective outerArc
  injective_bandArc : Injective bandArc
  outerArc_mem : ∀ t, outerArc t ∈ connectedComponentIn K.balls source ∩ K.outer
  bandArc_mem : ∀ t, bandArc t ∈ connectedComponentIn K.balls source ∩ K.bandSides
  outerArc_notMem_seam : ∀ t, t ≠ 0 → t ≠ 1 → outerArc t ∉ K.seam
  bandArc_notMem_seam : ∀ t, t ≠ 0 → t ≠ 1 → bandArc t ∉ K.seam
  outerArc_notMem_slab : ∀ t i, outerArc t ∉ range (K.slab i)
  bandArc_notMem_slab : ∀ t i, bandArc t ∉ range (K.slab i)

/-- The arc of a half disc in the band is not homotopic to a path of the seam in the sides of the
band with its ends fixed. -/
def HalfDisc.IsEssential {K : Carving W} (H : K.HalfDisc) : Prop :=
  ¬ ∃ η : Path (⟨H.source, H.bandArc.source ▸ (H.bandArc_mem 0).2⟩ : K.bandSides)
      ⟨H.target, H.bandArc.target ▸ (H.bandArc_mem 1).2⟩,
    (∀ t, (η t : W) ∈ K.seam) ∧
      η.Homotopic
        { toFun := fun t => ⟨H.bandArc t, (H.bandArc_mem t).2⟩
          continuous_toFun := H.bandArc.continuous.subtype_mk _
          source' := Subtype.ext H.bandArc.source
          target' := Subtype.ext H.bandArc.target }

end Canon.Carving

end
