import Canon.Lemmas.NormalSurfaces.OrbitCount.Cells
import Canon.Published3.NormalSurface.EdgeCount

/-!
# How often a disc crosses an edge

The proofs that count the components of a normal surface find the crossings of a disc with an edge
of its tetrahedron from the arcs in one face at that edge.  The official number of points is defined
for all coordinate vectors; for the coordinates of a single disc the two agree.

## Main results

* `Published3.Links.DiscCrossings.edgeCount_eq_sum`: the points of a surface on an edge.
* `Published3.Links.DiscCrossings.crossings_eq`: the crossings of a single disc.
-/

open NormalSurfaces.OrbitCount Published3.NormalSurface

namespace Published3.Links.DiscCrossings

variable {τ : Type*} {b c : Fin 4}

/-- The points of a surface on an edge are the crossings of its pieces. -/
theorem edgeCount_eq_sum {R : Type*} [AddCommMonoid R] (x : τ × Fin 10 → R) (t : τ) (h : b ≠ c) :
    edgeCount x t ⟨s(b, c), by simpa using h⟩ = ∑ k, crossings k b c • x (t, k) := by
  have key : ∀ (b c : Fin 4) (h : b ≠ c) (k : Fin 10),
      edgePoints k ⟨s(b, c), by simpa using h⟩ = crossings k b c := by
    decide +kernel
  simp only [edgeCount, key b c h]

/-- **The crossings of a disc with an edge** are the official ones, those of the surface that
consists of this disc alone. -/
theorem crossings_eq [DecidableEq τ] (t : τ) (k : Fin 10) (h : b ≠ c) :
    crossings k b c = edgeCount (Pi.single (t, k) 1) t ⟨s(b, c), by simpa using h⟩ := by
  rw [edgeCount_eq_sum _ t h, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro l _ hl
    rw [Pi.single_eq_of_ne (fun e => hl (congrArg Prod.snd e)), smul_zero]
  · exact fun hk => absurd (Finset.mem_univ k) hk

end Published3.Links.DiscCrossings
