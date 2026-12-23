import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation

/-!
# The setting of the surgery theorem of Gordon and Luecke

Two knots in the three-sphere with Seifert framed tubes and a diffeomorphism of their complements
which turns the tubes into each other by `(z, r u) ↦ (z u⁻ⁿ, r u)`: surgery of slope `1 / n` on the
first knot gives the sphere with the second knot as the core of the new solid torus. A level for a
tube is a collared sphere meeting it in meridian discs; two levels, one for each knot, are good
when their traces are transverse and no arc of intersection is trivial on either of them.

## Main definitions

* `Port.GordonLuecke.SurgeryPair`
* `Port.GordonLuecke.SphereLevel`, `Port.GordonLuecke.SphereLevel.IsTrivialArc`
* `Port.GordonLuecke.SurgeryPair.GoodLevels`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port.GordonLuecke

/-- Surgery of slope `1 / n` from one knot in the three-sphere to another: the diffeomorphism of
the complements, read in Seifert framed tubes. -/
structure SurgeryPair where
  /-- The knot surgery is done on. -/
  knot : Knot
  /-- The knot at the core of the new solid torus. -/
  dual : Knot
  /-- The number of longitudes in the surgery slope. -/
  framing : ℤ
  framing_ne_zero : framing ≠ 0
  /-- The tube about the knot. -/
  tube : Circle × ℂ → SphereThree
  /-- The tube about the dual knot. -/
  dualTube : Circle × ℂ → SphereThree
  seifert : IsSeifertFramedTube (ManifoldOrientation.sphere 3) knot.1.sphereImage tube
  dual_seifert : IsSeifertFramedTube (ManifoldOrientation.sphere 3) dual.1.sphereImage dualTube
  /-- The map of the complement of the knot onto that of the dual knot. -/
  map : SphereThree → SphereThree
  contMDiffOn_map : ContMDiffOn (𝓡 3) (𝓡 3) ∞ map (coreCircle tube)ᶜ
  injOn_map : InjOn map (coreCircle tube)ᶜ
  image_map : map '' (coreCircle tube)ᶜ = (coreCircle dualTube)ᶜ
  orientation_map : ∀ p ∉ coreCircle tube, PreservesOrientation
    (differential (𝓡 3) (𝓡 3) map p).toLinearMap
    ((ManifoldOrientation.sphere 3).orient p) ((ManifoldOrientation.sphere 3).orient (map p))
  map_tube : ∀ (z : Circle) (w : ℂ), w ≠ 0 →
    map (tube (z, w)) = dualTube (z * Circle.exp w.arg ^ (-framing), w)

/-- A collared sphere, the zero set of `side`, which meets a tube in meridian discs and is crossed
by its core. -/
structure SphereLevel (f : Circle × ℂ → SphereThree) where
  /-- A function with the sphere as its zero set. -/
  side : SphereThree → ℝ
  /-- The sphere, with a collar. -/
  collar : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereThree
  contMDiff_side : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ side
  collar_isOpenEmbedding : IsOpenEmbedding collar
  collar_isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar
  side_eq_zero_iff : ∀ x, side x = 0 ↔ x ∈ range fun y => collar (y, 0)
  side_collar_pos : ∀ y t, 0 < side (collar (y, t)) ↔ 0 < t
  /-- The points of the core on the sphere, in the parameter of the tube. -/
  points : Finset Circle
  points_nonempty : points.Nonempty
  tube_mem_iff : ∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 → (side (f (z, w)) = 0 ↔ z ∈ points)
  crossing : ∀ z ∈ points, deriv (fun t => side (f (z * Circle.exp t, 0))) 0 ≠ 0

/-- A disc in the sphere that meets the tube of radius one half exactly in its lower half circle
and has its open upper half circle in `A`: an arc of `A` cuts it off. -/
structure SphereLevel.IsTrivialArc {f : Circle × ℂ → SphereThree} (L : SphereLevel f)
    (A : Set SphereThree) (D : ℂ → SphereThree) : Prop where
  continuousOn : ContinuousOn D (closedBall 0 1)
  injOn : InjOn D (closedBall 0 1)
  side_eq_zero : ∀ w ∈ closedBall (0 : ℂ) 1, L.side (D w) = 0
  mem_tube_iff : ∀ w ∈ closedBall (0 : ℂ) 1,
    D w ∈ f '' (univ ×ˢ closedBall 0 (1 / 2)) ↔ ‖w‖ = 1 ∧ w.im ≤ 0
  upper : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → D w ∈ A

namespace SurgeryPair

/-- Good levels of a surgery pair: one sphere for each knot, with transverse traces, such that no
arc of intersection is trivial on either sphere. -/
structure GoodLevels (S : SurgeryPair) where
  /-- The level of the knot. -/
  level : SphereLevel S.tube
  /-- The level of the dual knot. -/
  dualLevel : SphereLevel S.dualTube
  transverse : ∀ x ∉ coreCircle S.tube, level.side x = 0 → dualLevel.side (S.map x) = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (level.side y, dualLevel.side (S.map y))) x)
  no_trivialArc : ∀ D, ¬ level.IsTrivialArc
    ((coreCircle S.tube)ᶜ ∩ {x | dualLevel.side (S.map x) = 0}) D
  no_dual_trivialArc : ∀ D, ¬ dualLevel.IsTrivialArc
    (S.map '' ((coreCircle S.tube)ᶜ ∩ {x | level.side x = 0})) D

end SurgeryPair

end Port.GordonLuecke

end
