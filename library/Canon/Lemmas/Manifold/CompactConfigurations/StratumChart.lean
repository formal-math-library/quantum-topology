/-
Coordinates of the compactified space of configurations around a point of a stratum.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Main

/-!
# Coordinates around a point of a stratum

Every point of the compactified space of configurations has coordinates in which it is a point of a
stratum, all scales of the family being zero.  The positions, the screens and the scales of the
points near it are smooth functions, and a map to the compactified space is smooth near such a point
if they depend smoothly on its argument.

## Main definitions

* `Manifold.CompactConfigurations.StratumChart`: coordinates around a point of a stratum.
* `Manifold.CompactConfigurations.StratumChart.parameters`: positions, screens and scales.

## Main results

* `Manifold.CompactConfigurations.exists_stratumChart`: every point has such coordinates.
* `Manifold.CompactConfigurations.StratumChart.contMDiffAt_of_parameters`: smooth maps to the
  compactified space.
-/

open Set Filter Jacobi.PointClusters FurtherNotions.StratumCoordinates
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace Manifold.CompactConfigurations

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {c : CompactConfigurations m M} {x : Fin m → M} {𝒮 : Finset (Finset (Fin m))}
  {u : ↥𝒮 → Fin m → E3}

variable (c x 𝒮 u) in
/-- Coordinates of the compactified space around the point `c` of the stratum of the family `𝒮` with
the points `x` and the screens `u`. -/
structure StratumChart where
  isStratumPoint : IsStratumPoint 𝒮 x u
  /-- The coordinates of the configurations with these screens. -/
  chart : isStratumPoint.screenFamily.Chart
  /-- The coordinates of the point. -/
  center : (configurationPieces m M).dom (isStratumPoint.piece (c := x) (fun _ _ e => e) chart)
  toFun_center : chart.toFun center.1.1 = (fun i => extChartAt (𝓡 3) (x i) (x i), u, 0)
  ofPiece_center : ofPiece _ center = c

theorem exists_stratumChart (hx : points c = x) :
    ∃ (𝒮 : Finset (Finset (Fin m))) (u : ↥𝒮 → Fin m → E3), Nonempty (StratumChart c x 𝒮 u) := by
  subst hx
  obtain ⟨𝒮, u, h, χ, w, hχ, hw⟩ := exists_incl_eq c
  exact ⟨𝒮, u, ⟨⟨h, χ, w, hχ, hw⟩⟩⟩

namespace StratumChart

variable (K : StratumChart c x 𝒮 u)

/-- The piece of the compactified space with these coordinates. -/
abbrev piece : ConfigurationPiece m M :=
  K.isStratumPoint.piece (c := x) (fun _ _ e => e) K.chart

instance : Nonempty ((configurationPieces m M).dom K.piece) := ⟨K.center⟩

/-- The positions, screens and scales of a point of the compactified space. -/
def parameters (c : CompactConfigurations m M) : StratumParameters 𝒮 :=
  K.chart.toFun (coordinates K.piece c)

theorem isCoordinates (c' : CompactConfigurations m M) :
    K.isStratumPoint.screenFamily.IsCoordinates (K.parameters c') :=
  K.chart.isCoordinates _

theorem parameters_ofPiece (w : (configurationPieces m M).dom K.piece) :
    K.parameters (ofPiece _ w) = K.chart.toFun w.1.1 :=
  congrArg K.chart.toFun (coordinates_ofPiece K.piece w)

theorem parameters_self : K.parameters c = (fun i => extChartAt (𝓡 3) (x i) (x i), u, 0) :=
  (congrArg K.parameters K.ofPiece_center.symm).trans
    ((K.parameters_ofPiece K.center).trans K.toFun_center)

theorem contMDiffAt_parameters :
    ContMDiffAt (configurationModel m) 𝓘(ℝ, StratumParameters 𝒮) ∞ K.parameters c := by
  have h := contMDiffAt_coordinates K.piece K.center
  rw [K.ofPiece_center] at h
  exact K.chart.contDiff_toFun.contMDiff.contMDiffAt.comp c h

theorem eventually_mem_range : ∀ᶠ c' in 𝓝 c, c' ∈ range (ofPiece K.piece) := by
  have h := eventually_mem_range_ofPiece K.piece K.center
  rwa [K.ofPiece_center] at h

/-- The configurations near the point. -/
theorem eventually_points : ∀ᶠ c' in 𝓝 c, (∀ S, 0 ≤ (K.parameters c').2.2 S) ∧
    ∀ i, placement (K.parameters c') i ∈ (extChartAt (𝓡 3) (x i)).target ∧
      points c' i = (extChartAt (𝓡 3) (x i)).symm (placement (K.parameters c') i) := by
  filter_upwards [K.eventually_mem_range] with c' hc'
  obtain ⟨w, rfl⟩ := hc'
  rw [K.parameters_ofPiece]
  exact ⟨fun S => (w.1.2 _).trans_eq (K.chart.scale_toFun _ S).symm, fun i => ⟨w.2.2.1 i, rfl⟩⟩

include K in
theorem points_eq : points c = x := funext fun i => by
  have h := (K.eventually_points.self_of_nhds.2 i).2
  rwa [K.parameters_self, placement_zero, extChartAt_to_inv] at h

/-- A map to the compactified space is smooth if positions, screens and scales are. -/
theorem contMDiffAt_of_parameters {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {L : Type*}
    [TopologicalSpace L] {J : ModelWithCorners ℝ D L} {N : Type*} [TopologicalSpace N]
    [ChartedSpace L N] {φ : N → CompactConfigurations m M} {n : N} (hφ : ContinuousAt φ n)
    (hn : φ n = c)
    (h : ContMDiffAt J 𝓘(ℝ, StratumParameters 𝒮) ∞ (fun a => K.parameters (φ a)) n) :
    ContMDiffAt J (configurationModel m) ∞ φ n := by
  let I := configurationModel m
  let ψ : N → EuclideanQuadrant (3 * m) := fun a =>
    (configurationPieces m M).chart I K.piece (φ a)
  have hφn : φ n = ofPiece K.piece K.center := hn.trans K.ofPiece_center.symm
  have hψn : ψ n = K.center :=
    (congrArg ((configurationPieces m M).chart I K.piece) hφn).trans
      (GluingPieces.chart_incl (P := configurationPieces m M) K.piece K.center)
  have hs : ∀ {c'}, c' ∈ range (ofPiece K.piece) →
      c' ∈ ((configurationPieces m M).chart I K.piece).source := fun h =>
    (GluingPieces.chart_source (P := configurationPieces m M) (I := I) K.piece).ge h
  have hψ : ContMDiffAt J I ∞ ψ n := by
    refine contMDiffAt_iff_target.2 ⟨?_, ?_⟩
    · exact (((configurationPieces m M).chart I K.piece).continuousAt
        (hs ⟨K.center, hφn.symm⟩)).comp hφ
    · exact (K.chart.contDiff_invFun.contMDiff.contMDiffAt.comp n h).congr_of_eventuallyEq
        (.of_forall fun a => (K.chart.left_inv _).symm)
  have h1 := contMDiffAt_atCoordinates K.piece K.center
  rw [← hψn] at h1
  refine (h1.comp n hψ).congr_of_eventuallyEq ?_
  filter_upwards [(hn ▸ hφ.tendsto : Tendsto φ (𝓝 n) (𝓝 c)).eventually K.eventually_mem_range]
    with a ha
  exact (((configurationPieces m M).chart I K.piece).left_inv (hs ha)).symm

end StratumChart

end Manifold.CompactConfigurations

end
