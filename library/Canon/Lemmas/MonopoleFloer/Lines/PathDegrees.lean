/-
The degree along a path of monopoles.
-/
import Canon.Lemmas.MonopoleFloer.Levels.OnlyMonopoles
import Canon.Lemmas.MonopoleFloer.Lines.NearDegrees

/-!
# The degree along a path of monopoles

If a nondegenerate monopole moves continuously with the metric and the one-form, then its degree
does not change.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.exists_forall_hasDegree`
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The perturbation by a one-form is the limit of a constant sequence. -/
private theorem SliceDatum.tendsToForm_const (D : SliceDatum) (w : D.Slice → Fin 3 → ℝ) :
    D.TendsToForm (fun _ _ => (w, 0)) w := by
  let Q : TameFamily D.isLocalFrameOn D.field ℝ :=
    ⟨0, fun _ => FramedSlice.isTame_zero (Y := ⟨D.Slice, D.frame, D.isLocalFrameOn⟩)
      D.contMDiff_field D.field_ne_zero,
      fun k _ _ => ⟨0, fun _ => ((pathNormNat_zero_right k).trans (zero_mul _).symm).le⟩⟩
  exact ⟨ℝ, _, _, inferInstance, Q, fun _ => 0, tendsto_const_nhds, fun _ _ => by simp⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The degree does not change** along a path of monopoles. -/
theorem IsMonopolePath.exists_forall_hasDegree {P : DataPath Y V} {τ : ℝ → V}
    {Z : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y} (h : P.IsMonopolePath τ Z z)
    (hτ : ContDiff ℝ ∞ τ) : ∃ k, ∀ t ∈ Icc (0 : ℝ) 1, (P.datum (τ t)).HasDegree (z t) k := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h1 (t : Icc (0 : ℝ) 1) := (h.1 t t.2).2.1
  choose k hk using fun t : Icc (0 : ℝ) 1 => SliceDatum.exists_hasFlow (D := P.datum (τ t))
    (SliceDatum.zeroPart_mem_symmOps (h1 t).1.smooth)
  have h2 : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨ρ, hρ, h2⟩ := (P.comp hτ).exists_hasDegree_and_hasDegree t (h1 t)
    have hs (s : Icc (0 : ℝ) 1) : IsSmoothField (z s) := (h1 s).1.smooth
    have h3 (k : ℕ) : Tendsto (fun s : Icc (0 : ℝ) 1 => fieldNorm (P.frame (τ t)) k (z s - z t))
        (𝓝 t) (𝓝 0) := by
      refine tendsto_fieldNorm_of_frame (P.isLocalFrameOn (τ 0)) (P.isLocalFrameOn (τ t)) hs (hs t)
        (fun k => ?_) k
      have h4 := h.2 t t.2 k
      rwa [nhdsWithin_eq_map_subtype_coe t.2, tendsto_map'_iff] at h4
    have h4 := (P.comp hτ).tendsto_fieldNorm_transfer (P.isLocalFrameOn (τ t))
      (continuous_subtype_val.tendsto t) (tendsto_const_nhds (x := (t : ℝ))) hs (hs t) h3 7
    filter_upwards [h4.eventually_le_const hρ, (continuous_subtype_val.tendsto t).eventually
      (Metric.closedBall_mem_nhds _ hρ)] with s h5 h6
    obtain ⟨n, h7⟩ := (h2 (s := s) (s' := t) h6 (by simpa using hρ.le)
      (SliceDatum.tendsToForm_const _ (P.form (τ s)))
      (SliceDatum.tendsToForm_const _ (P.form (τ t)))).exists
    rw [transfer_self] at h5
    obtain ⟨l, hl, hl'⟩ := h7 ⟨_, (P.datum (τ s)).isTame, _, (P.datum (τ s)).gaugeField_mem⟩
      ⟨_, (P.datum (τ t)).isTame, _, (P.datum (τ t)).gaugeField_mem⟩ rfl rfl (h1 s) (h1 t) h5 (by
        rw [transfer_self, sub_self]
        exact (fieldNorm_zero_right (Y := Y) 7).trans_le hρ.le)
    exact (SliceDatum.HasDegree.eq (hk s) hl).trans (SliceDatum.HasDegree.eq hl' (hk t))
  exact ⟨k ⟨0, by simp⟩, fun t ht => h2.apply_eq_of_preconnectedSpace ⟨t, ht⟩ _ ▸ hk ⟨t, ht⟩⟩

end DataPath

end FurtherProofs.MonopoleKnot
