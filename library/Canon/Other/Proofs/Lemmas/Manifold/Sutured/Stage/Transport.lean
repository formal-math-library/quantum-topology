import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Polar

/-!
# Polar pieces under changes of coordinates and functions

Being polar depends on the edge, the sutures and the filled sutures alone, and is carried by
diffeomorphisms.

## Main results

* `Canon.Sutured.IsPolar.comap`, `Canon.Sutured.IsPolar.of_hasSameSets`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']

/-- A diffeomorphism pulls a polar piece back to a polar piece. -/
theorem IsPolar.comap {P : Piece N'} (h : IsPolar P) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    IsPolar (P.comap e) := by
  intro x hx y hy
  have hc : connectedComponentIn (P.comap e).sutures x =
      e ⁻¹' connectedComponentIn P.sutures (e x) := by
    rw [Piece.comap_sutures, connectedComponentIn_preimage]
  have hset : (P.comap e).edge \ ((P.comap e).filled ∪ connectedComponentIn (P.comap e).sutures x) =
      e ⁻¹' (P.edge \ (P.filled ∪ connectedComponentIn P.sutures (e x))) := by
    rw [hc]
    rfl
  rw [hset] at hy ⊢
  rw [connectedComponentIn_preimage, ← e.coe_toHomeomorph, ← e.toHomeomorph.preimage_closure]
  exact preimage_mono (h (e x) hx (e y) hy)

/-- Being polar depends on the sets alone. -/
theorem IsPolar.of_hasSameSets {P Q : Piece N} (h : IsPolar P) (hPQ : P.HasSameSets Q) :
    IsPolar Q := by
  rwa [IsPolar, hPQ.sutures_eq, hPQ.edge_eq, hPQ.filled_eq]

end Canon.Sutured

end
