/-
Paths of monopoles that are the only ones in a set.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TransferLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic

/-!
# Paths of monopoles

Along a path of data there may be one monopole in a given set at each time, up to gauge
transformations. If it is nondegenerate and moves continuously, then we speak of a path of
monopoles.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath`

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.reverse`: the other direction.
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A path of monopoles.** For the data at the point `τ t`, the pair `z t` is a nondegenerate
monopole in `Z`, and all others there are gauge transforms of it. -/
def IsMonopolePath (P : DataPath Y V) (τ : ℝ → V) (Z : Set (MonopoleFloer.Field Y))
    (z : ℝ → MonopoleFloer.Field Y) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, z t ∈ Z ∧ (P.datum (τ t)).IsNondegenerate (z t) ∧ ∀ x ∈ Z,
    IsStationary (P.isLocalFrameOn (τ t)) (P.datum (τ t)).field (P.datum (τ t)).perturbation x →
      ∃ γ ∈ gaugeGroup Y, gaugeField (P.isLocalFrameOn (τ t)) (P.datum (τ t)).field γ (z t) = x) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ k,
    Tendsto (fun s => fieldNorm (P.datum (τ 0)).frame k (z s - z t)) (𝓝[Icc 0 1] t) (𝓝 0)

/-- The same path in the other direction. -/
theorem IsMonopolePath.reverse {P : DataPath Y V} {τ : ℝ → V} {Z : Set (MonopoleFloer.Field Y)}
    {z : ℝ → MonopoleFloer.Field Y} (h : P.IsMonopolePath τ Z z) :
    P.IsMonopolePath (fun t => τ (1 - t)) Z fun t => z (1 - t) := by
  have h1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t ht => h.1 _ (h1 ht), fun t ht k => ?_⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h2 : Tendsto (fun s : Icc (0 : ℝ) 1 => 1 - (s : ℝ)) (𝓝 ⟨t, ht⟩) (𝓝[Icc 0 1] (1 - t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.sub continuous_subtype_val).tendsto' _ _ rfl)
      (.of_forall fun s => h1 s.2)
  rw [nhdsWithin_eq_map_subtype_coe ht, tendsto_map'_iff]
  have h3 := tendsto_fieldNorm_of_frame (P.isLocalFrameOn (τ 0)) (P.isLocalFrameOn (τ (1 - 0)))
    (fun s : Icc (0 : ℝ) 1 => (h.1 _ (h1 s.2)).2.1.1.smooth) (h.1 _ (h1 ht)).2.1.1.smooth
    (fun k => by exact (h.2 _ (h1 ht) k).comp h2) k
  exact h3

end FurtherProofs.MonopoleKnot.DataPath
