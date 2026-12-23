import Canon.Lemmas.Port.Manifold.Surgery.SlamDunk

/-!
# Thin tubes with the same gluing map

The squeeze of the disc commutes with the exchange of circles, so the tubes of a surgery may be
squeezed into given neighbourhoods of their cores without changing the gluing map.

## Main results

* `Port.IsFramedSurgeryGluing.exists_thin`
-/

noncomputable section

open Topology Set Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port

open UnknotTube (V)
open BorromeanTubes (squeeze squeezeCoord)

/-- The squeeze of the disc factor in coordinates. -/
theorem solidTorusCoord_squeezeCoord (δ : ℝ) (v : V) :
    ((solidTorusCoord v).1, squeeze δ (solidTorusCoord v).2) =
      solidTorusCoord (squeezeCoord δ v) := by
  refine Prod.ext (by simp [solidTorusCoord, squeezeCoord]) ?_
  apply Complex.ext <;>
    simp [solidTorusCoord, squeeze, squeezeCoord, OpenPartialHomeomorph.univUnitBall_apply,
      Complex.sq_norm, Complex.normSq_apply, ← pow_two] <;> field_simp <;> tauto

end Port
