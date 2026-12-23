import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarBandPaths
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.TreeModel

/-!
# A cut surface read in the shell cut along edges

A map of a surface to the shell of a thickened graph may carry the loops off the cores of a cut
system, up to homotopy in the shell, to loops of the shell cut along edges, so that the two sides
of each band go to the meridians of the two sides of the band's edge, in either direction.

## Main definitions

* `Canon.GraphThickening.coreEdge`: the edge of a band at a height off zero, off the cores;
* `Canon.GraphThickening.EndModel`: such a reading.
-/

noncomputable section

open Set Function Topology
open scoped Manifold
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] {T : GraphThickening X} {S : ClosedOrientedManifold 2}
  {ι : Type*} {e : ι → ℝ × ℝ → S.carrier}

/-- The edge of a band on a side of its core, as a loop off the cores. -/
def coreEdge (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (i : ι) {u : ℝ} (hu : u ≠ 0) :
    Path (⟨e i (0, u), apply_mem_coreCompl he hd i hu⟩ : coreCompl e)
      ⟨e i (0, u), apply_mem_coreCompl he hd i hu⟩ :=
  pathInSet (bandEdge (he i) u) fun _ => apply_mem_coreCompl he hd i hu

/-- A cut system with a homomorphism to the group of the cut shell which the inclusion carries to
the map, and which takes each side to the meridian of a side of the edge of its band. -/
structure EndModel (p : C(S.carrier, T.shell)) (E : Finset (Fin T.edgeCount)) where
  /-- The bands. -/
  band : Fin E.card → ℝ × ℝ → S.carrier
  /-- The edge of each band. -/
  edge : Fin E.card ≃ E
  isAnnularBand : ∀ k, IsAnnularBand (𝓡 2) (band k)
  disjoint : Pairwise (Disjoint on fun k => range (band k))
  isConnected : IsConnected (coreCompl band)
  /-- The base point off the cores. -/
  base : coreCompl band
  /-- Its base point in the cut shell. -/
  target : T.cutShell (E : Set (Fin T.edgeCount))
  /-- The path between them. -/
  track : Path (p base) ⟨target, target.2.1⟩
  /-- The loops off the cores as loops in the cut shell. -/
  hom : FundamentalGroup (coreCompl band) base →*
    FundamentalGroup (T.cutShell (E : Set (Fin T.edgeCount))) target
  hom_eq : ∀ a, FundamentalGroup.map (setInclusion (B := T.shell) sdiff_subset) target (hom a) =
    FundamentalGroup.fundamentalGroupMulEquivOfPath track
      (FundamentalGroup.map (p.comp ⟨Subtype.val, continuous_subtype_val⟩) base a)
  isEndClass : ∀ k b u, (hu : 0 < coreSide b * u) → ∀ a : FundamentalGroup (coreCompl band) base,
    IsLoopClass a (cls (coreEdge isAnnularBand disjoint k (u := u) (right_ne_zero_of_mul hu.ne'))) →
      T.IsEndClass (hom a) ((edge k).1, b)

end GraphThickening

end Canon
