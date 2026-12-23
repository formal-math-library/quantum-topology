import Canon.Other.Proofs.Algebra.AdicSum
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Linear maps and adic sums

Linear maps take sums of families in the adic topology to the sums of the images.

## Main results

* `Canon.HasAdicSum.map`: the image of a sum.
-/

namespace Canon

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {t : R}

/-- A linear map takes the sum of a family to the sum of the image family. -/
theorem HasAdicSum.map {f : ι → M} {x : M} (h : HasAdicSum t f x) (L : M →ₗ[R] N) :
    HasAdicSum t (fun i ↦ L (f i)) (L x) := fun n ↦ by
  obtain ⟨s, hs⟩ := h n
  refine ⟨s, fun s' h' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs s' h'
  exact ⟨L y, by rw [← map_sum, ← map_sub, hy, map_smul]⟩

end Canon
