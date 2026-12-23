/-
The level spheres of height functions on closed 3-manifolds, as meridional surfaces.
-/
import Canon.Lemmas.Published5.TubeLevel
import Canon.Models.Published5.MeridionalSurface

/-!
# Level spheres of closed manifolds

A level sphere of a height function on a closed 3-manifold that crosses a knot in meridian discs of
a tubular neighbourhood leaves a meridional surface in the exterior, with the points above it on its
positive side.

## Main definitions

* `Published5.MeridionalSurface.ofLevel`: the meridional surface.
* `Published5.MeridionalSurface.Coorientation.ofLevel`: its coorientation.
-/

open Metric Topology TopManifold

namespace Published5

variable {M : Type*} [TopologicalSpace M] {ν : Circle × ℂ → M} {h : M → ℝ}

section Boundary

variable [T2Space M] (hν : IsOpenEmbedding ν) (hM : boundary 3 M = ∅) (hc : IsTube.Crosses ν 2 h)
include hc

/-- A level that crosses the knot meets the boundary torus of the exterior. -/
theorem IsTube.Crosses.exists_boundaryTorus (hK : ∃ z, h (ν (z, 0)) = 0) :
    ∃ p, h ((IsTube.of_isOpenEmbedding hν).boundaryTorus hM p : IsTube.Exterior ν) = 0 := by
  obtain ⟨z, hz⟩ := hK
  exact ⟨(z, 1), hc.eq_zero (w := 0) (by simp) ((IsTube.of_isOpenEmbedding hν).norm_coe_lt 1) hz⟩

/-- The height changes its sign across its zeros on the boundary torus. -/
theorem IsTube.Crosses.boundaryTorus (p : Circle × Circle)
    (hp : h ((IsTube.of_isOpenEmbedding hν).boundaryTorus hM p : IsTube.Exterior ν) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w,
      SignType.sign (h ((IsTube.of_isOpenEmbedding hν).boundaryTorus hM
        (p.1 * Circle.exp s, w) : IsTube.Exterior ν)) = SignType.sign (c * s) := by
  have he := IsTube.of_isOpenEmbedding hν
  obtain ⟨c, hc0, hc⟩ := hc (p.1, (p.2 : ℂ)) (he.norm_coe_lt _) hp
  exact ⟨c, hc0, hc.mono fun s hs w => hs w (he.norm_coe_lt _)⟩

end Boundary

namespace MeridionalSurface

variable (hM : IsClosedManifold 3 M) (hν : IsOpenEmbedding ν)
  (hS : IsProperSubmanifold 3 2 {x | h x = 0})
  (φ : {x | h x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hK : ∃ z, h (ν (z, 0)) = 0)
  (hc : IsTube.Crosses ν 2 h)

/-- The surface that a level sphere of a height function leaves in the exterior of a knot. -/
noncomputable def ofLevel : MeridionalSurface ν (Knot.neighbourhoodExterior ν) :=
  have := hM.t2Space
  have := hM.compactSpace
  have he := IsTube.of_isOpenEmbedding hν
  have hM' : boundary 3 M = ∅ := (isClosedManifold_iff_isTopologicalManifold.1 hM).2.2
  ofZeros (h := fun x => h x) hM hν (.refl _) (fun _ => rfl)
    (he.isProperSubmanifold_exterior hM' hS hc) (he.isPlanar_exterior hS.2.1 φ hK hc).2
    (hc.exists_boundaryTorus hν hM' hK) (hc.boundaryTorus hν hM')

/-- The coorientation of a level sphere that has the points above it on its positive side. -/
noncomputable def Coorientation.ofLevel (hcont : ∀ᶠ x in 𝓝ˢ {x | h x = 0}, ContinuousAt h x) :
    (MeridionalSurface.ofLevel hM hν hS φ hK hc).Coorientation :=
  have := hM.t2Space
  have hM' : boundary 3 M = ∅ := (isClosedManifold_iff_isTopologicalManifold.1 hM).2.2
  ofCrosses (h := fun x : IsTube.Exterior ν => h x) rfl
    (((continuous_subtype_val.tendsto_nhdsSet fun _ hx => hx).eventually
      hcont).mono fun _ hx => hx.comp continuous_subtype_val.continuousAt)
    (hc.exists_boundaryTorus hν hM' hK) (hc.boundaryTorus hν hM')

end MeridionalSurface

end Published5
