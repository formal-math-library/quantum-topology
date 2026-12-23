import Canon.Lemmas.Port.Notions.Knot.Sphere.Unknot
import Canon.Lemmas.Port.Knot.Linking.LocalMeridianTurns
import Canon.Lemmas.Port.Manifold.ConvexBody
import Canon.Lemmas.Port.Topology.CircleMapLoop
import Canon.Lemmas.Port.Topology.FundamentalGroupFG
import Canon.Lemmas.Port.Knot.CompanionTorus.SolidTorusMotion
import Canon.Lemmas.Port.Knot.CompanionTorus.TorusCurve
import Canon.Lemmas.Port.Knot.SolidTorusPattern
import Canon.Lemmas.Port.Knot.CompanionTorus.SatelliteTorus
import Canon.Lemmas.Port.Manifold.Bicollar
import Canon.Lemmas.Port.Manifold.ProjectivePlane
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Port.Manifold.ProductLine
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible
import Canon.Lemmas.Port.Knot.CompanionTorus.TorusTheorem
import Canon.Lemmas.Port.Knot.CompanionTorus.UnknotKernel
import Canon.Lemmas.Port.Topology.SphereDegree
import Canon.Lemmas.Port.Knot.CompanionTorus.NestedTubes

/-!
# An essential torus in the exterior makes a knot a satellite

An essential torus bounds a solid torus in the sphere. The knot lies in it, the core of that solid
torus is knotted, and the knot is a satellite pattern there.

## Main results

* `Port.IsEssentialTorus.isSatelliteKnot`
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Port

open SolidTorus

variable {g f : Circle × ℂ → SphereThree}

/-- The meridian of the boundary torus is not null-homotopic in it. -/
theorem not_nullhomotopic_meridianCurve :
    ¬ (⟨fun z : Circle => ((1, z) : Torus), by fun_prop⟩ : C(Circle, Torus)).Nullhomotopic :=
  fun h => by
    have := h.comp_right (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle))
    exact not_nullhomotopic_id_sphere (E := ℂ) this

/-- Two parametrisations of one embedded torus differ by a homeomorphism of the torus. -/
theorem exists_homeomorph_of_range_eq {a b : Torus → SphereThree} (ha : IsEmbedding a)
    (hb : Continuous b) (hbi : Injective b) (h : range a = range b) :
    ∃ M : Torus ≃ₜ Torus, ∀ u, a (M u) = b u := by
  have hmem : ∀ u, b u ∈ range a := fun u => h.ge (mem_range_self u)
  choose m hm using hmem
  have hmc : Continuous m := ha.continuous_iff.2 (hb.congr fun v => (hm v).symm)
  have hmi : Injective m := fun u v e => hbi ((hm u).symm.trans ((congrArg a e).trans (hm v)))
  have hms : Surjective m := fun v => by
    obtain ⟨u, hu⟩ : a v ∈ range b := h.le (mem_range_self v)
    exact ⟨u, ha.injective ((hm u).trans hu)⟩
  exact ⟨hmc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective m ⟨hmi, hms⟩), hm⟩

end Port

end
