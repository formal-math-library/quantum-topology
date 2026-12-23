/-
Gauge transforms and reparametrisations of paths of monopoles.
-/
import Canon.Lemmas.MonopoleFloer.Levels.OnlyMonopoles
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Clusters

/-!
# Gauge transforms of paths of monopoles

A gauge transformation of the slice carries a path of monopoles to another one. So paths over
neighbouring parts of a way can be chosen such that they have the same monopole where they meet. We
can also run through a path of monopoles at another speed.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.comp`: another speed.
* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.gaugeField`: **gauge transforms**.
* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.exists_apply_zero_eq`: the path begins at a
  given monopole.
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {τ : ℝ → V}
  {Z : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y}

/-- **The same path of monopoles** at another speed. -/
theorem IsMonopolePath.comp (h : P.IsMonopolePath τ Z z) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (hI : MapsTo ψ (Icc 0 1) (Icc 0 1)) :
    P.IsMonopolePath (fun t => τ (ψ t)) Z fun t => z (ψ t) := by
  refine ⟨fun t ht => h.1 _ (hI ht), fun t ht k => ?_⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h1 : Tendsto (fun s : Icc (0 : ℝ) 1 => ψ s) (𝓝 ⟨t, ht⟩) (𝓝[Icc 0 1] (ψ t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousOn_iff_continuous_domRestrict.1 hψ).tendsto ⟨t, ht⟩,
      .of_forall fun s => hI s.2⟩
  rw [nhdsWithin_eq_map_subtype_coe ht, tendsto_map'_iff]
  have h2 := tendsto_fieldNorm_of_frame (P.isLocalFrameOn (τ 0)) (P.isLocalFrameOn (τ (ψ 0)))
    (fun s : Icc (0 : ℝ) 1 => (h.1 _ (hI s.2)).2.1.1.smooth) (h.1 _ (hI ht)).2.1.1.smooth
    (fun k => by exact (h.2 _ (hI ht) k).comp h1) k
  exact h2

variable (h : P.IsMonopolePath τ Z z) (hτ : ContinuousOn τ (Icc 0 1))
  (hZ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Z, IsSmoothField x → ∀ γ ∈ gaugeGroup Y,
    MonopoleFloer.gaugeField (P.isLocalFrameOn (τ t)) (P.datum (τ t)).field γ x ∈ Z)
include h hτ hZ

/-- **Gauge transforms** of a path of monopoles. -/
theorem IsMonopolePath.gaugeField {γ : Y → ℂ} (hγ : γ ∈ gaugeGroup Y) :
    P.IsMonopolePath τ Z fun t =>
      MonopoleFloer.gaugeField (P.isLocalFrameOn (τ t)) (P.datum (τ t)).field γ (z t) := by
  refine ⟨fun t ht => ⟨hZ t ht _ (h.1 t ht).1 (h.1 t ht).2.1.1.smooth γ hγ,
    (h.1 t ht).2.1.gaugeField hγ, fun x hx hxs => ?_⟩, fun t ht k => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := (h.1 t ht).2.2 x hx hxs
    exact ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hγ) hg,
      (gaugeField_gaugeField (P.datum (τ t)).field_ne_zero hg (inv_mem_gaugeGroup hγ) _).symm.trans
        (congrArg (MonopoleFloer.gaugeField (P.isLocalFrameOn (τ t)) (P.datum (τ t)).field g)
          (gaugeField_inv_gaugeField (P.datum (τ t)).field_ne_zero hγ _))⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hn := SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have h1 : Tendsto (fun s : Icc (0 : ℝ) 1 => τ s) (𝓝 ⟨t, ht⟩) (𝓝 (τ t)) :=
    (continuousOn_iff_continuous_domRestrict.1 hτ).tendsto ⟨t, ht⟩
  have hs (s : Icc (0 : ℝ) 1) : IsSmoothField (z s) := (h.1 s s.2).2.1.1.smooth
  have h2 (k : ℕ) : Tendsto (fun s : Icc (0 : ℝ) 1 => fieldNorm (P.frame (τ 0)) k (z s - z t))
      (𝓝 ⟨t, ht⟩) (𝓝 0) := by
    have h3 := h.2 t ht k
    rw [nhdsWithin_eq_map_subtype_coe ht, tendsto_map'_iff] at h3
    exact h3
  have h3 := P.tendsto_fieldNorm_transfer (P.isLocalFrameOn (τ 0)) h1
    (tendsto_const_nhds (x := (0 : V))) hs (hs ⟨t, ht⟩) h2
  have h4 (k : ℕ) := tendsto_fieldNorm_gaugeField (he := P.isLocalFrameOn 0)
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero hγ
    (fun s => isSmoothField_transfer (hs s)) (isSmoothField_transfer (hs ⟨t, ht⟩)) k
    (tendsto_fieldNorm_of_frame (P.isLocalFrameOn (τ 0)) (P.isLocalFrameOn 0)
      (fun s => isSmoothField_transfer (hs s)) (isSmoothField_transfer (hs ⟨t, ht⟩)) h3 k)
  have h5 := P.tendsto_fieldNorm_transfer (P.isLocalFrameOn 0) (tendsto_const_nhds (x := (0 : V)))
    h1 (fun s => isSmoothField_gaugeField hn hγ (isSmoothField_transfer (hs s)))
    (isSmoothField_gaugeField hn hγ (isSmoothField_transfer (hs ⟨t, ht⟩))) h4
  simp only [transfer_gaugeField, transfer_transfer, transfer_self] at h5
  rw [nhdsWithin_eq_map_subtype_coe ht, tendsto_map'_iff]
  have hn' (s : Icc (0 : ℝ) 1) : IsSmoothField (MonopoleFloer.gaugeField
      (P.isLocalFrameOn (τ s)) (P.datum (τ s)).field γ (z s)) :=
    ((h.1 s s.2).2.1.gaugeField hγ).1.smooth
  exact tendsto_fieldNorm_of_frame (P.isLocalFrameOn 0) (P.isLocalFrameOn (τ 0)) hn'
    (hn' ⟨t, ht⟩) h5 k

/-- **A path of monopoles can begin** at any monopole in its set. -/
theorem IsMonopolePath.exists_apply_zero_eq {x : MonopoleFloer.Field Y} (hx : x ∈ Z)
    (hxs : IsStationary (P.isLocalFrameOn (τ 0)) (P.datum (τ 0)).field
      (P.datum (τ 0)).perturbation x) : ∃ z', P.IsMonopolePath τ Z z' ∧ z' 0 = x := by
  obtain ⟨γ, hγ, h1⟩ := (h.1 0 (left_mem_Icc.2 zero_le_one)).2.2 x hx hxs
  exact ⟨_, h.gaugeField hτ hZ hγ, h1⟩

end FurtherProofs.MonopoleKnot.DataPath
