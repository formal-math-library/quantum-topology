/-
One dimension of the vacua for all pointed curves on a marked surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Holomorphic
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicPolar
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SegmentDimension

/-!
# The dimension of the vacua

Along the real line of a holomorphic family the expansions of the functions regular off the points
move in analytic families and the fields of motions have analytic series, so the dimension of the
vacua is constant along segments, hence one for all pointed curves on a marked surface.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsHolomorphicFamily.exists_analytic_transport`: the
  inputs along the real line.
* `FarTopology.ConformalBlocks.finrank_vacua_eq_of_pointedCurves`: one dimension.
-/

noncomputable section

open BordismB CFT Filter Set Metric Module
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- Moving spaces of functions restrict to smaller sets of parameters. -/
theorem HasFunctionFamilies.mono {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} {J J' : Set P} {ι : Type*} [DecidableEq ι]
    {X : P → Submodule ℂ (ι → LaurentSeries ℂ)} (h : HasFunctionFamilies n J X) (hJ : J' ⊆ J) :
    HasFunctionFamilies n J' X := by
  have hmono : ∀ φ ∈ functionFamilies n J X, φ ∈ functionFamilies n J' X := fun φ hφ =>
    ⟨fun i => (hφ.1 i).mono hJ, fun t ht => hφ.2 t (hJ ht)⟩
  obtain ⟨r, E, hE, hp⟩ := h.exists_polar
  refine ⟨fun t ht f hf => ?_, r, E, hE, fun p => ?_⟩
  · obtain ⟨φ, hφ, he⟩ := h.exists_eq t (hJ ht) f hf
    exact ⟨φ, hmono φ hφ, he⟩
  · obtain ⟨φ, hφ, β, hβ, he⟩ := hp p
    exact ⟨φ, hmono φ hφ, β, hβ.mono hJ, fun t ht => he t (hJ ht)⟩

variable {S : MarkedSurface}

/-- **Transport along the real line of a holomorphic family is analytic**: round each parameter an
interval carries analytic families of functions and an analytic motion series. -/
theorem PointedCurve.IsHolomorphicFamily.exists_analytic_transport {m : ℕ}
    [DecidableEq (PointIndex S m)] {c : ℂ → PointedCurve S m} {C₀ : ComplexStructure S.surface}
    {U : Set ℂ} (hc : IsHolomorphicFamily c C₀ U) (t : ℝ) (ht : (t : ℂ) ∈ U) :
    ∃ (I : Set ℝ) (ℓ : ℝ → PointIndex S m → LaurentSeries ℂ), IsOpen I ∧ t ∈ I ∧
      IsPreconnected I ∧ HasFunctionFamilies ω I (fun s : ℝ => (c s).insertion.expansions) ∧
      IsMotionSeries ω I 1 (fun s : ℝ => (c s).insertion.expansions) ℓ := by
  obtain ⟨δ, hδ, hX⟩ := hc.exists_hasFunctionFamilies ht
  obtain ⟨d, V, hV, htV, -, hd⟩ := hc.exists_holomorphicExtension ht
  obtain ⟨I, ℓ, hI, htI, -, hℓ⟩ := hc.exists_isMotionSeries ht
    ⟨d, V, hV, htV, fun N hN => hd N hN _ htV⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (hI.inter isOpen_ball) t ⟨htI, mem_ball_self hδ⟩
  exact ⟨ball t ε, ℓ, isOpen_ball, mem_ball_self hε, (convex_ball t ε).isPreconnected,
    hX.mono fun s hs => (hεsub hs).2, hℓ _ (fun s hs => (hεsub hs).1) isOpen_ball⟩

/-- **One dimension of the vacua** for all pointed curves on a marked surface. -/
theorem finrank_vacua_eq_of_pointedCurves {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {m m' : ℕ}
    (c : PointedCurve S m) (c' : PointedCurve S m') (l : S.points → Weight N K) :
    finrank ℂ (vacua hN c l) = finrank ℂ (vacua hN c' l) :=
  finrank_vacua_eq_of_holomorphicFamilies hN
    (fun hγ t ht => hγ.exists_analytic_transport t ht) c c' l

end FarTopology.ConformalBlocks

end
