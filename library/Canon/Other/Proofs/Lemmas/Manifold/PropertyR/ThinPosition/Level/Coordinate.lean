import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.Trace
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.GoodLevel

/-!
# The collar coordinate of a surgery sphere

Where the collar of the sphere is seen in the complement of the knot the coordinate is smooth, it
is the height in the collar, and the trace is its zero set.

## Main results

* `Canon.PropertyR.SurgerySphere.mem_planar_iff_coordinate`
* `Canon.PropertyR.SurgerySphere.contMDiffAt_coordinate`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

local instance coordinate_nonempty : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} (S : SurgerySphere K)

/-- On the collar the coordinate is the height. -/
theorem coordinate_eq_collarHeight {x : SphereThree} (hx : x ∈ S.collarDomain) :
    S.coordinate x = S.collarHeight x := by
  obtain ⟨q, hq⟩ := hx.2
  rw [S.collarHeight_eq hq.symm, coordinate, ← hq,
    leftInverse_invFun S.collar_isOpenEmbedding.injective]

/-- The trace is the zero set of the coordinate on the collar. -/
theorem mem_planar_iff_coordinate {x : SphereThree} :
    x ∈ S.planar ↔ x ∈ S.collarDomain ∧ S.coordinate x = 0 := by
  rw [S.planar_eq]
  exact ⟨fun h => ⟨h.1, (S.coordinate_eq_collarHeight h.1).trans h.2⟩,
    fun h => ⟨h.1, (S.coordinate_eq_collarHeight h.1).symm.trans h.2⟩⟩

/-- Read in the collar, the map of the surgery is smooth. -/
private theorem contMDiffAt_invFun_collar {x : SphereThree} (hx : x ∈ S.collarDomain) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (fun y => invFun S.collar (S.map y)) x := by
  have hmap : ContMDiffAt (𝓡 3) (𝓡 3) ∞ S.map x := by
    have := S.gluing.contMDiffOn
    rw [iUnion_const] at this
    exact this.contMDiffAt (S.isOpen_compl_core.mem_nhds hx.1)
  have hev : S.collar ∘ (fun y => invFun S.collar (S.map y)) =ᶠ[𝓝 x] S.map :=
    eventually_of_mem (S.isOpen_collarDomain.mem_nhds hx) fun y hy => invFun_eq (f := S.collar) hy.2
  exact (S.collar_isLocalDiffeomorph _).contMDiffAt_of_comp_o
    (S.collar_isOpenEmbedding.isEmbedding.isInducing.continuousAt_iff.2
      (hmap.continuousAt.congr hev.symm)) (hmap.congr_of_eventuallyEq hev)

/-- The coordinate is smooth on the collar. -/
theorem contMDiffAt_coordinate {x : SphereThree} (hx : x ∈ S.collarDomain) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ S.coordinate x :=
  contMDiffAt_snd.comp x (S.contMDiffAt_invFun_collar hx)

end Canon.PropertyR.SurgerySphere

end
