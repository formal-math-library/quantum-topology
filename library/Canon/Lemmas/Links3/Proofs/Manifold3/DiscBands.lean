/-
Systems of discs are product neighbourhoods of discs.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscSystem
import Canon.Published3.Topology.ProductNeighbourhood

/-!
# Systems of discs

The system of discs of the proofs is the product neighbourhood of finitely many disjoint discs whose
rims lie in the boundary of the manifold.

## Main results

* `Published3.Links.DiscBands.isProductNeighbourhood_iff`: the bands of the systems of discs are the
  product neighbourhoods.
-/

open Set
open Canon (manifoldBoundary)
open LowDimensionalTopology.CylinderPush (Disc)

namespace Published3.Links.DiscBands

variable {X : Type} [TopologicalSpace X]

/-- **Systems of discs agree**: bands over `n` discs are the bands of a system of discs exactly when
they are a product neighbourhood of the discs in the middle, with the rims in the boundary. -/
theorem isProductNeighbourhood_iff {n : ℕ} {band : Fin n × Disc × ℝ → X} :
    IsProductNeighbourhood {q : Fin n × Disc | ‖(q.2 : ℂ)‖ = 1} (manifoldBoundary 3 X)
        (fun q => band (q.1, q.2, 0)) (fun p => band (p.1.1, p.1.2, p.2)) ↔
      ∃ D : LowDimensionalTopology.DiscSystem X,
        (⟨D.num, D.band⟩ : Σ m, Fin m × Disc × ℝ → X) = ⟨n, band⟩ := by
  constructor
  · rintro ⟨h, -, hb⟩
    refine ⟨⟨n, band, ?_, fun p => ?_⟩, rfl⟩
    · exact h.comp (Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding
    · have := Set.ext_iff.1 hb ((p.1, p.2.1), p.2.2)
      simpa using this
  · rintro ⟨D, h⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    refine ⟨D.isOpenEmbedding.comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding, fun _ => rfl, ?_⟩
    ext p
    simp [D.band_mem_boundary]

end Published3.Links.DiscBands
