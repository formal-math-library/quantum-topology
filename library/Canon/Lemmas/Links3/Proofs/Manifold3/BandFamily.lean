/-
Families of bands and systems of thickened incompressible tori.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.BandFamily
import Canon.Published3.Manifold3.ThickenedTori

/-!
# Families of bands

The proof of the torus decomposition cuts a 3-manifold along a family of bands.

## Main results

* `Published3.Links.BandFamily.isThickenedTorusSystem_iff`: the families of bands are the numbered
  systems of thickened incompressible tori.
-/

open NormalSurfaces.TorusUniqueness Set Topology
open scoped Manifold ContDiff

namespace Published3.Links.BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **The bands of a family** are a system of thickened incompressible tori, and every numbered
system is the system of the bands of a family. -/
theorem isThickenedTorusSystem_iff {n : ℕ} {b : Fin n → (Circle × Circle) × ℝ → M} :
    IsThickenedTorusSystem (𝓡∂ 3) b ↔
      ∃ S : BandFamily M, ∃ h : n = S.n, b = S.band ∘ Fin.cast h := by
  have himage : ∀ f : (Circle × Circle) × ℝ → M, f '' {p | p.2 = 0} = range fun k => f (k, 0) := by
    intro f
    ext x
    exact ⟨fun ⟨⟨k, t⟩, ht, hx⟩ => ⟨k, by rw [← hx, show t = 0 from ht]⟩,
      fun ⟨k, hx⟩ => ⟨(k, 0), rfl, hx⟩⟩
  constructor
  · intro hb
    refine ⟨{
      n := n
      band := b
      isOpenEmbedding := fun i => .of_continuous_injective_isOpenMap
        (hb.isLocalDiffeomorph i).contMDiff.continuous
        (fun p q h => (Prod.ext_iff.1 (@hb.injective (i, p) (i, q) h)).2)
        (hb.isLocalDiffeomorph i).isOpenMap
      isLocalDiffeomorphAt := hb.isLocalDiffeomorph
      pairwise_disjoint := fun i j hij => disjoint_left.2 (by
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        exact hij (Prod.ext_iff.1 (@hb.injective (i, p) (j, q) hq.symm)).1)
      range_subset_interior := fun i => by
        rintro _ ⟨p, rfl⟩
        exact ((hb.isLocalDiffeomorph i p).isInteriorPoint_iff (by simp)).1
          BoundarylessManifold.isInteriorPoint
      isPi1Injective := fun i => himage (b i) ▸ hb.isPi1Injective i }, rfl, rfl⟩
  · rintro ⟨S, rfl, rfl⟩
    exact
      { finite := inferInstance
        isLocalDiffeomorph := S.isLocalDiffeomorphAt
        injective := fun p q h => Prod.ext_iff.2 (S.eq_of_band_eq h)
        isPi1Injective := fun i => (himage _).symm ▸ S.isPi1Injective i }

end Published3.Links.BandFamily
