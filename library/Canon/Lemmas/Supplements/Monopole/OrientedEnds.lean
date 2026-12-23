/-
Framings of two critical points orient the trajectories between them.
-/
import Canon.Lemmas.Supplements.Monopole.GluingSign
import Canon.Lemmas.MonopoleFloer.CriticalKinds
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits

/-!
# Oriented ends of trajectories

A trajectory from one critical point to a gauge transform of another is oriented at its ends by
framings of the operators of the two points.  So its sign is found by gluing.

## Main results

* `Supplements.orientsTrajectory_of_isFraming`: the ends of a trajectory are oriented.
* `Supplements.isTrajectory_of_mem_gaugeOrbit`,
  `Supplements.isTrajectory_of_mem_unparametrisedOrbit`: the classes of trajectories.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Filter
open SingularInstanton (Border)

namespace Supplements

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
include hu hu0 hq

section Orbits

variable (hγ : IsTrajectory he u q a b γ)
include hγ

/-- **Gauge transforms of a trajectory** are trajectories between the same classes. -/
theorem isTrajectory_of_mem_gaugeOrbit :
    ∀ γ' ∈ gaugeOrbit (e := e) he u γ, IsTrajectory he u q a b γ' := by
  rintro _ ⟨g, hg, rfl⟩
  exact hγ.gauge hu hu0 hq hg

/-- The same holds with translations of time. -/
theorem isTrajectory_of_mem_unparametrisedOrbit :
    ∀ γ' ∈ unparametrisedOrbit (e := e) he u γ, IsTrajectory he u q a b γ' := by
  rintro γ' ⟨s, hs⟩
  exact isTrajectory_of_mem_gaugeOrbit hu hu0 hq (hγ.comp_add_const s) γ' hs

end Orbits

variable {x y : BlownUp Y} (hx : IsCriticalPoint he u q x) (hy : IsCriticalPoint he u q y)
  {f f' : Border (ExtendedPath Y) (ExtendedPath Y)}
  (hf : f.IsFraming (endOperator he u q x) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
  (hf' : f'.IsFraming (endOperator he u q y) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
include hx hy hf hf'

/-- **Framings of two critical points** orient the ends of a trajectory from the first to a gauge
transform of the second. -/
theorem orientsTrajectory_of_isFraming (hγ : IsTrajectory he u q a b γ) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) (h₀ : TendsToPoint e atBot γ x)
    (h₁ : TendsToPoint e atTop γ (y.gauge (e := e) he u g))
    {β : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hβ : β.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y)) :
    OrientsTrajectory he u q γ β f (f'.transport (gaugePath (e := e) he u g)
      (gaugePath (e := e) he u fun y => (g y)⁻¹)) :=
  ⟨hu, hu0, ⟨a, b, hγ⟩, hβ, ⟨x, hx, h₀, hf⟩, _, hy.gauge hu hu0 hq hg, h₁,
    isFraming_endOperator_gauge hu hu0 hq hg hy.1 hf'⟩

end Supplements
