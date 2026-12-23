import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Drawing
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.TraceLevel

/-!
# From a good level to the surgery sphere

On the trace the map of the surgery is read as a map from the level to the surgery sphere, which
takes regular curves to regular curves.

## Main definitions

* `Canon.PropertyR.SurgerySphere.GoodLevel.transport`

## Main results

* `Canon.PropertyR.SurgerySphere.GoodLevel.contDiff_transport_comp`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

local instance transport_nonempty : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

namespace Canon.PropertyR.SurgerySphere.GoodLevel

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {K : Knot} {S : SurgerySphere K} (L : S.GoodLevel)

private theorem contMDiffAt_gluing {x : SphereThree} (hx : x ∈ (coreCircle S.tube)ᶜ) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ S.map x := by
  have h := S.gluing.contMDiffOn
  rw [iUnion_const] at h
  exact h.contMDiffAt (S.isOpen_compl_core.mem_nhds hx)

/-- The point of the surgery sphere under a point of the level, meaningful on the trace. -/
def transport : Sphere2 → Sphere2 := sphereTransfer L.collar S.collar S.map

theorem transport_eq {y y' : Sphere2} (h : S.map (L.collar (y, 0)) = S.collar (y', 0)) :
    L.transport y = y' :=
  sphereTransfer_of_eq S.collar_isOpenEmbedding h

/-- On the trace the transport is given by the map of the surgery. -/
theorem collar_transport {y : Sphere2} (hy : y ∈ L.pointZeros) :
    S.collar (L.transport y, 0) = S.map (L.collar (y, 0)) := by
  obtain ⟨u, hu⟩ := hy.2
  rw [L.transport_eq hu.symm]
  exact hu

theorem injOn_transport : InjOn L.transport L.pointZeros := fun y hy y' hy' h => by
  refine congrArg Prod.fst (L.collar_isOpenEmbedding.injective
    (a₁ := (y, (0 : ℝ))) (a₂ := (y', (0 : ℝ))) (S.gluing.injOn ?_ ?_ ?_))
  · rw [iUnion_const]; exact hy.1
  · rw [iUnion_const]; exact hy'.1
  · rw [← L.collar_transport hy, h, L.collar_transport hy']

theorem continuousOn_transport : ContinuousOn L.transport L.pointZeros := fun _ hy =>
  (contMDiffAt_sphereTransfer L.collar_isLocalDiffeomorph S.collar_isOpenEmbedding
    S.collar_isLocalDiffeomorph (contMDiffAt_gluing hy.1)
    ⟨_, L.collar_transport hy⟩).continuousAt.continuousWithinAt

theorem markZeros_eq : L.markZeros = L.transport '' L.pointZeros := by
  ext y'
  constructor
  · rintro ⟨x, hx, hside, hmap⟩
    obtain ⟨y, rfl⟩ := (L.side_eq_zero_iff x).1 hside
    exact ⟨y, hx, L.transport_eq hmap⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, (L.side_eq_zero_iff _).2 (mem_range_self y), (L.collar_transport hy).symm⟩

/-- The transport of a smooth regular curve on the trace is one. -/
theorem contDiff_transport_comp {α : ℝ → Sphere2} (hα : ContDiff ℝ ∞ fun t => (α t).1)
    (hne : ∀ t, deriv (fun s => (α s).1) t ≠ 0) (hmem : ∀ t, α t ∈ L.pointZeros) :
    ContDiff ℝ ∞ (fun t => (L.transport (α t)).1) ∧
      ∀ t, deriv (fun s => (L.transport (α s)).1) t ≠ 0 := by
  classical
  have : Nonempty SphereThree := ⟨L.collar (α 0, 0)⟩
  let g := invFunOn S.map (coreCircle S.tube)ᶜ
  have hinv : ∀ x ∈ (coreCircle S.tube)ᶜ, g (S.map x) = x := fun _ hx => by
    have h := S.gluing.injOn
    rw [iUnion_const] at h
    exact h.leftInvOn_invFunOn hx
  refine contDiff_sphereTransfer_comp (g' := g) L.collar_isOpenEmbedding
    L.collar_isLocalDiffeomorph S.collar_isOpenEmbedding S.collar_isLocalDiffeomorph hα hne
    (fun t => contMDiffAt_gluing (hmem t).1) (fun t => ?_) (fun t => hinv _ (hmem t).1)
    fun t => ⟨_, L.collar_transport (hmem t)⟩
  have hcore : L.collar (α t, 0) ∈ (⋃ _ : Unit, coreCircle S.tube)ᶜ := by
    rw [iUnion_const]; exact (hmem t).1
  exact (S.gluing.isLocalDiffeomorphAt hcore).contMDiffAt_comp_iff_o.1
    (contMDiffAt_id.congr_of_eventuallyEq
      (eventually_of_mem (S.isOpen_compl_core.mem_nhds (hmem t).1) hinv))

end Canon.PropertyR.SurgerySphere.GoodLevel

end
