/-
The winding of a zero surgery round its new solid torus.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.CapHomology

/-!
# The winding of a zero surgery

The core of the new solid torus carries the first homology of a zero surgery, so maps to the
circle that are the core coordinate there have the same winding on every class, and it is onto.

## Main results

* `FarTopology.CG.exists_surgeryCore`: the core.
* `FarTopology.CG.map_eq_of_newTorus`: the winding is determined.
-/

open CategoryTheory AlgebraicTopology Metric SingularHomology Knot Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

open Knot.CappedTube (Sphere₃)

variable {K : Link (𝓡 3) Sphere₃ 1} {T : Tube K}

/-- **The core generates.** -/
theorem exists_surgeryCore (hT : T.IsZeroFramed) :
    ∃ m : C(Circle, T.ZeroSurgerySpace), Function.Surjective (integralH1.map m) ∧
      ∀ {U : C(T.ZeroSurgerySpace, Circle)}, (∀ q, U (T.newTorus q) = q.2) →
        U.comp m = ContinuousMap.id Circle := by
  let μ : C(Circle, T.exterior) :=
    ⟨fun u => T.framingTorus (1, u), T.isClosedEmbedding_framingTorus.continuous.comp (by fun_prop)⟩
  have hμ : ∀ u, (μ u : Sphere₃) = T 0 (0, (u : ℂ)) := fun u => by
    show (T.framingTorus (1, u) : Sphere₃) = _
    rw [← Circle.exp_zero, T.framingTorus_exp]
  let m : C(Circle, T.ZeroSurgerySpace) := T.toSurgery.comp μ
  refine ⟨m, (isDehnSurgeryVia_zeroSurgerySpace.bijective_map_meridian
    T.isDehnSurgery_zeroSurgerySpace hT μ hμ m fun u => rfl).2, fun {U} hU =>
    ContinuousMap.ext fun u => ?_⟩
  show U (T.toSurgery (μ u)) = u
  have h : T.toSurgery (μ u) = T.newTorus (⟨1, by simp⟩, u) :=
    T.toSurgery_eq_newTorus_iff.2 ⟨0, hμ u, by simp⟩
  rw [h, hU]

/-- **The winding is determined.** -/
theorem map_eq_of_newTorus (hT : T.IsZeroFramed) {U U' : C(T.ZeroSurgerySpace, Circle)}
    (hU : ∀ q, U (T.newTorus q) = q.2) (hU' : ∀ q, U' (T.newTorus q) = q.2) :
    integralH1.map U = integralH1.map U' := by
  obtain ⟨m, hm, hUm⟩ := exists_surgeryCore hT
  refine LinearMap.ext fun c => ?_
  obtain ⟨x, rfl⟩ := hm c
  rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, hUm hU, hUm hU']

end FarTopology.CG
