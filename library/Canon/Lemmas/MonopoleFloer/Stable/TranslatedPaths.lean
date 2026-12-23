/-
Paths of pairs which are near each other, gauge transformations and translations.
-/
import Canon.Lemmas.MonopoleFloer.Push.Paths
import Canon.Lemmas.MonopoleFloer.Stable.Basic

/-!
# Near paths of pairs

Paths of pairs stay near each other if both are moved in time and the first one is turned by a gauge
transformation which does not depend on the time.

## Main result

* `MonopoleFloer.IsNearPath.gaugeField_shift`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten Set
open scoped ContDiff Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {r : ℝ} {y z : ℝ → MonopoleFloer.Field Y}

/-- Paths stay near each other if the first one is turned and both are moved in time. -/
theorem IsNearPath.gaugeField_shift (hu0 : ∀ y, u y ≠ 0) (h : IsNearPath he u r y z) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) (c : ℝ) :
    IsNearPath he u r (fun t => gaugeField he u g (y (t + c))) fun t => z (t + c) := by
  obtain ⟨h, hh, hyz⟩ := h
  refine ⟨fun t p => h (t + c) p * g p, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
    (hh.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)) (hg.1.comp contMDiff_snd),
      fun t => ⟨mul_mem_gaugeGroup (hyz _).1 hg, fun p => ?_⟩⟩
  have h1 := (hyz (t + c)).2 p
  have h2 := norm_gaugeField_sub (he := he) hu0 hg (gaugeField he u (h (t + c)) (z (t + c)))
    (y (t + c)) p
  rw [← gaugeField_gaugeField hu0 hg (hyz _).1, h2.1, h2.2, deriv_mul_const_field, norm_mul,
    hg.2 p, mul_one, deriv_comp_add_const (fun s => h s p)]
  exact h1

/-- Translates of a path have the same unparametrised orbit. -/
theorem unparametrisedOrbit_shift (hu0 : ∀ y, u y ≠ 0) (γ : ℝ → BlownUp Y) (c : ℝ) :
    unparametrisedOrbit (e := e) he u (fun t => γ (t + c)) =
      unparametrisedOrbit (e := e) he u γ :=
  unparametrisedOrbit_eq hu0 ⟨c, mem_gaugeOrbit_self hu0 _⟩

end MonopoleFloer
