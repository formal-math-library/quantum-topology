/-
Properly embedded surfaces of the solid torus that are not boundary-incompressible.
-/
import Canon.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.DiameterAnnulus
import Canon.Lemmas.Manifold3.MoebiusInessential

/-!
# Two surfaces of the solid torus that are not boundary-incompressible

A surface fails `Manifold3.IsBoundaryIncompressible` as soon as one embedded arc of it between
two of its boundary points can be pushed into the boundary of the manifold, end points fixed, but
not into the boundary of the surface.  In the solid torus `D² × S¹` every path between two points
of the boundary torus can be pushed into that torus, so it is enough to find an embedded arc that
is not parallel to the boundary of the surface.

## Main statements

* `Manifold3.BoundaryArcs.not_isBoundaryIncompressible_diameterAnnulus`: the annulus
  `{(z, w) | re z = 0}`; the arc across it joins its two boundary circles.
* `Manifold3.not_isBoundaryIncompressible_moebiusBandIn_closedBall`: the compact Möbius band,
  whose boundary is one circle; the arc across it in the meridian disc `w = 1` joins two points of
  that circle, but it is not homotopic in the band to a path of the circle.
-/

open Topology Set Metric unitInterval

namespace Manifold3

namespace BoundaryArcs

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹` is not boundary-incompressible: the
embedded arc `t ↦ (i (1 - 2 t), 1)` across it is homotopic in the solid torus, with fixed end
points, to an arc of the boundary torus, but its end points lie on different boundary circles of
the annulus. -/
theorem not_isBoundaryIncompressible_diameterAnnulus :
    ¬ IsBoundaryIncompressible diameterAnnulus := by
  intro h
  obtain ⟨β', hβ', -⟩ := h.exists_homotopic_of_injective diameterArc injective_diameterArc
    (by rw [boundary_diameterAnnulus]; simp [diameterTop, discI])
    (by rw [boundary_diameterAnnulus]; simp [diameterBottom, discNegI]) ⟨boundaryArc, by
      rw [TopManifold.boundary_solidTorus]
      rintro _ ⟨t, rfl⟩
      exact norm_boundaryArc t, homotopic_map_diameterArc_boundaryArc⟩
  refine not_forall_norm_eq_one (β'.map continuous_subtype_val) rfl rfl (fun t => (β' t).2)
    fun t => ?_
  have ht := hβ' t
  rw [boundary_diameterAnnulus] at ht
  exact ht

end BoundaryArcs

/-- The compact Möbius band of the solid torus `D² × S¹` is not boundary-incompressible, although
its boundary is connected: the arc `t ↦ (2 t - 1, 1)` across the band, in the meridian disc
`w = 1`, is embedded and can be pushed into the boundary torus, since the disc is convex, but it
is not homotopic in the band, with fixed end points, to a path of the boundary circle of the
band. -/
theorem not_isBoundaryIncompressible_moebiusBandIn_closedBall :
    ¬ IsBoundaryIncompressible (moebiusBandIn (closedBall (0 : ℂ) 1)) := by
  intro hb
  have hmemI : ∀ t : I, ((2 * (t : ℝ) - 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  have hmemS : ∀ t : I, ((⟨((2 * (t : ℝ) - 1 : ℝ) : ℂ), hmemI t⟩, 1) :
      closedBall (0 : ℂ) 1 × Circle) ∈ moebiusBandIn (closedBall (0 : ℂ) 1) := fun t => by
    rw [moebiusBandIn_eq]
    exact ⟨2 * (t : ℝ) - 1, 1, by simp, by simp⟩
  let a : C(I, moebiusBandIn (closedBall (0 : ℂ) 1)) :=
    ⟨fun t => ⟨(⟨((2 * (t : ℝ) - 1 : ℝ) : ℂ), hmemI t⟩, 1), hmemS t⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
      · fun_prop
      · fun_prop⟩
  let α : Path (a 0) (a 1) := ⟨a, rfl, rfl⟩
  have hinj : Function.Injective α := fun s t hst => by
    have h2 : ((2 * (s : ℝ) - 1 : ℝ) : ℂ) = ((2 * (t : ℝ) - 1 : ℝ) : ℂ) :=
      congrArg (fun q : moebiusBandIn (closedBall (0 : ℂ) 1) =>
        ((q : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)) hst
    exact Subtype.ext (by linarith [Complex.ofReal_injective h2])
  have h0 : a 0 ∈ TopManifold.boundary 2 (moebiusBandIn (closedBall (0 : ℂ) 1)) := by
    rw [boundary_moebiusBandIn_closedBall]
    simp [a]
  have h1 : a 1 ∈ TopManifold.boundary 2 (moebiusBandIn (closedBall (0 : ℂ) 1)) := by
    rw [boundary_moebiusBandIn_closedBall]
    simp [a]
    norm_num
  obtain ⟨β, hβ, hαβ⟩ := exists_homotopic_norm_eq_one (α.map continuous_subtype_val)
    (by simp [a]) (by simp [a]; norm_num)
  obtain ⟨β', hβb, hh⟩ := hb.exists_homotopic_of_injective α hinj h0 h1 ⟨β, by
    rw [TopManifold.boundary_solidTorus]
    rintro _ ⟨t, rfl⟩
    exact hβ t, hαβ⟩
  have key := fst_eq_of_homotopic_moebiusBandIn α β' hh (fun _ => rfl) fun t => by
    have ht := hβb t
    rw [boundary_moebiusBandIn_closedBall] at ht
    exact ht
  have key' : (((2 * ((0 : I) : ℝ) - 1 : ℝ) : ℂ)) = (((2 * ((1 : I) : ℝ) - 1 : ℝ) : ℂ)) := key
  norm_num at key'

end Manifold3
