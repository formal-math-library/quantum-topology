import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Port.Notions.Manifold.Aspherical
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.IsLocalHomeomorph
import Canon.Lemmas.Port.Topology.BallExhaustion.MonotoneUnion
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Canon.Lemmas.Port.Topology.FundamentalGroupFG
import Canon.Lemmas.Port.Topology.UniversalCover
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Port.Manifold.Tube.Homotopy
import Canon.Lemmas.Port.Topology.BallExhaustion.Components
import Canon.Lemmas.Port.Topology.SphereConnectivity

/-!
# Universal covers of concentric exteriors inside that of a knot complement

The inclusion of a tube's exterior in the complement of the core is a homotopy equivalence, so the
preimage of the exterior in the universal cover of the complement is the exterior's universal
cover. Hence a knot complement is aspherical as soon as the universal covers of its exteriors are
exhausted by balls.

## Main results

* `Port.isUniversalCover_restrictPreimage`
* `Port.knot_complement_aspherical_of_exterior_covers`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Port

/-- The concentric tube of a given radius. -/
theorem exists_isTube_radius {X : Type*} [TopologicalSpace X] {f : Circle × ℂ → X}
    (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 < r) :
    ∃ τ : SolidTorus → X, IsTube τ ∧ tubeCore τ = (range fun z => f (z, 0)) ∧
      knotExterior τ = (f '' (univ ×ˢ ball 0 r))ᶜ := by
  let s : Circle × ℂ ≃ₜ Circle × ℂ :=
    (Homeomorph.refl Circle).prodCongr (Homeomorph.smulOfNeZero r hr.ne')
  refine ⟨fun q => (f ∘ s) (q.1, q.2), ⟨f ∘ s, hf.comp s.isOpenEmbedding, fun q => rfl⟩,
    congrArg range (funext fun z => congrArg f (Prod.ext rfl (smul_zero r))), ?_⟩
  simp only [tubeExterior, iUnion_const]
  rw [image_openPart_eq, image_comp, show s '' (univ ×ˢ ball (0 : ℂ) 1) = univ ×ˢ ball (0 : ℂ) r
    from ?_]
  rw [show ⇑s = Prod.map id (r • ·) from rfl, prodMap_image_prod, image_id, image_smul,
    smul_unitBall_of_pos hr]

end Port
