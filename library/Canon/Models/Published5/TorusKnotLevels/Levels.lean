/-
Two meridional surfaces in the exterior of a torus knot, and their intersection graphs.
-/
import Canon.Lemmas.Published5.TorusKnotLevels.Arcs
import Canon.Lemmas.Published5.TorusKnotLevels.DualKnot
import Canon.Models.Published5.IntersectionGraph

/-!
# Two meridional surfaces in the exterior of a torus knot

The level sphere of the height `im b` in the 3-sphere crosses the knot of the points `(z, z²) / √2`
four times.  The Clifford torus contains this knot and leaves an annulus in its exterior.  Its
boundary circles are meridians of the knot that the surgery yields which exchanges the two
coordinates of the boundary torus.

## Main definitions

* `Published5.TorusKnotLevels.sphereSurface`: the sphere with four punctures.
* `Published5.TorusKnotLevels.annulusSurface`: the annulus.
* `Published5.TorusKnotLevels.meetEssentially`: the two surfaces meet essentially.
* `Published5.TorusKnotLevels.graphs`: the pair of their intersection graphs.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.TorusKnotLevels

open MeridionalSurface

/-- The level sphere `im b = 0`, which crosses the knot four times. -/
def sphereSurface : MeridionalSurface knotTube Exterior :=
  ofZeros (isClosedManifold_sphere 3) isOpenEmbedding_knotTube knotHomeomorph
    knotHomeomorph_boundaryTorus isProperSubmanifold_sphereHeight isPlanar_sphereHeight.2
    ⟨_, (sphereRoot 0).2⟩ crosses_sphereHeight

/-- The level sphere with the points above it on its positive side. -/
def sphereSide : sphereSurface.Coorientation :=
  .ofCrosses rfl (.of_forall fun _ => sphereHeight.continuous.continuousAt) ⟨_, (sphereRoot 0).2⟩
    crosses_sphereHeight

theorem torus_sphereSurface (p : Circle × Circle) : sphereSurface.torus p = boundaryTorus p :=
  sphereSurface.torus_eq_of_coe_exterior (knotHomeomorph_boundaryTorus p)

/-- The annulus in which the Clifford torus meets the exterior. -/
def annulusSurface : MeridionalSurface dualTube Exterior :=
  ofZeros isClosedManifold_surgery (Surgery.isOpenEmbedding_tube _ _) dualHomeomorph
    dualHomeomorph_exchangedTorus isProperSubmanifold_annulusHeight isPlanar_annulusHeight.2
    ⟨_, (annulusRoot 0).2⟩ crosses_annulusHeight

/-- The annulus with the points where `|a| < |b|` on its positive side. -/
def annulusSide : annulusSurface.Coorientation :=
  .ofCrosses rfl (.of_forall fun _ => annulusHeight.continuous.continuousAt) ⟨_, (annulusRoot 0).2⟩
    crosses_annulusHeight

theorem torus_annulusSurface (p : Circle × Circle) : annulusSurface.torus p = exchangedTorus p :=
  annulusSurface.torus_eq_of_coe_exterior (dualHomeomorph_exchangedTorus p)

/-- The punctures of the sphere are the fourth roots of unity. -/
def spherePuncture : ZMod 4 ≃ sphereSurface.punctures :=
  sphereRoot.trans (.setCongr (by
    ext z
    show _ ↔ sphereSurface.torus (z, 1) ∈ sphereSurface.surface
    rw [torus_sphereSurface]
    rfl))

/-- The punctures of the annulus are `1` and `-1`. -/
def annulusPuncture : ZMod 2 ≃ annulusSurface.punctures :=
  annulusRoot.trans (.setCongr (by
    ext z
    show _ ↔ annulusSurface.torus (z, 1) ∈ annulusSurface.surface
    rw [torus_annulusSurface]
    rfl))

theorem coe_spherePuncture (k : ZMod 4) : (spherePuncture k : Circle) = sphereRoot k := by
  rw [spherePuncture, Equiv.trans_apply, Equiv.setCongr_apply]

theorem coe_annulusPuncture (i : ZMod 2) : (annulusPuncture i : Circle) = annulusRoot i := by
  rw [annulusPuncture, Equiv.trans_apply, Equiv.setCongr_apply]

open Classical in
/-- The signs of the punctures of the sphere alternate along the knot. -/
theorem sign_spherePuncture (k : ZMod 4) :
    sphereSurface.sign sphereSide (spherePuncture k) = if Even k.val then 1 else -1 := by
  rw [sign, coe_spherePuncture, show sphereSide.side = sphereHeight from rfl]
  simp only [torus_sphereSurface, eventually_pos_sphereHeight_iff]

open Classical in
/-- The punctures of the annulus have different signs. -/
theorem sign_annulusPuncture (i : ZMod 2) :
    annulusSurface.sign annulusSide (annulusPuncture i) = if Even i.val then 1 else -1 := by
  rw [sign, coe_annulusPuncture, show annulusSide.side = annulusHeight from rfl]
  simp only [torus_annulusSurface, eventually_pos_annulusHeight_iff]

theorem isTransverse : IsTransverse sphereSurface annulusSurface := fun _ hx =>
  exists_transverse_chart hx.1 hx.2

/-- If two surfaces differ by the exchange of the coordinates of the boundary torus, then a boundary
circle of the first runs along the knot of the second. -/
theorem eventually_torus_eq {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {ν : Circle × ℂ → M} {ν' : Circle × ℂ → M'} {P : MeridionalSurface ν Exterior}
    {Q : MeridionalSurface ν' Exterior} (h : ∀ p, P.torus p = Q.torus p.swap) {z w w' q : Circle}
    (hq : P.torus (z, w) = Q.torus (q, w')) : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ t ∈ Ico 0 π, ∃ w',
      P.torus (z, w * Circle.exp s) =
        Q.torus (q * Circle.exp ((1 : ℤˣ) * SignType.sign s * t), w') := by
  obtain rfl : w = q := congrArg Prod.fst (Q.injective_torus ((h (z, w)).symm.trans hq))
  filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (gt_mem_nhds Real.pi_pos)]
    with s hs
  exact ⟨|s|, ⟨abs_nonneg s, hs⟩, z, by simp [h, sign_mul_abs]⟩

theorem corner_eq_sphereSurface (k : ZMod 4) (i : ZMod 2) :
    corner k i = sphereSurface.torus (spherePuncture k, ZMod.toCircle i) := by
  rw [torus_sphereSurface, coe_spherePuncture]
  rfl

theorem corner_eq_annulusSurface (k : ZMod 4) (i : ZMod 2) :
    corner k i = annulusSurface.torus (annulusPuncture i, ZMod.toCircle k) := by
  rw [torus_annulusSurface, coe_annulusPuncture]
  rfl

theorem torus_sphereSurface_eq (p : Circle × Circle) :
    sphereSurface.torus p = annulusSurface.torus p.swap := by
  rw [torus_sphereSurface, torus_annulusSurface]
  rfl

/-- The intersection graph on the sphere with four punctures: every arc joins two opposite vertices
and two different labels. -/
def sphereGraph : IntersectionGraph sphereSurface annulusSurface (ZMod 4) 2 where
  isTransverse := isTransverse
  puncture := spherePuncture
  label := annulusPuncture
  endpoint d := corner d.1 d.2
  range_endpoint := range_corner
  exists_angle k := by
    simp only [torus_sphereSurface, coe_spherePuncture]
    exact exists_angle_corner k
  exists_eq_torus k i := ⟨_, corner_eq_annulusSurface k i⟩
  exists_sense := ⟨1, fun k i _ hw => eventually_torus_eq torus_sphereSurface_eq
    (hw.symm.trans (corner_eq_annulusSurface k i))⟩
  partner d := (d.1 + 2, d.2 + 1)
  partner_ne := by decide
  component_inter d := component_corner_inter d.1 d.2

/-- The two surfaces meet essentially: each arc joins different boundary circles of both. -/
theorem meetEssentially : MeetEssentially sphereSurface annulusSurface where
  isTransverse := isTransverse
  essential x hx := by
    obtain ⟨⟨k, i⟩, rfl⟩ := sphereGraph.range_endpoint.ge hx
    refine ⟨sphereGraph.not_isInessential_of_fst_ne ?_,
      sphereGraph.not_isInessential_of_label_ne ?_⟩
    · exact (by decide : ∀ k : ZMod 4, k + 2 ≠ k) k
    · exact annulusPuncture.injective.ne ((by decide : ∀ i : ZMod 2, i + 1 ≠ i) i)

/-- The intersection graph on the annulus. -/
def annulusGraph : IntersectionGraph annulusSurface sphereSurface (ZMod 2) 4 where
  isTransverse := isTransverse.symm
  puncture := annulusPuncture
  label := spherePuncture
  endpoint d := corner d.2 d.1
  range_endpoint := by
    rw [inter_comm annulusSurface.surface]
    exact range_corner_swap
  exists_angle i := by
    simp only [torus_annulusSurface, coe_annulusPuncture]
    exact exists_angle_corner_swap i
  exists_eq_torus i k := ⟨_, corner_eq_sphereSurface k i⟩
  exists_sense := ⟨1, fun i k _ hw => eventually_torus_eq
    (fun p => (torus_sphereSurface_eq p.swap).symm) (hw.symm.trans (corner_eq_sphereSurface k i))⟩
  partner d := (d.1 + 1, d.2 + 2)
  partner_ne := by decide
  component_inter d := by
    rw [component, inter_comm annulusSurface.surface]
    exact component_corner_inter d.2 d.1

/-- The two intersection graphs, which have the same edges. -/
def graphs : IntersectionGraphs sphereSurface annulusSurface (ZMod 4) (ZMod 2) 2 4 where
  graph := sphereGraph
  dual := annulusGraph

end Published5.TorusKnotLevels
