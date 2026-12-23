/-
Generators near a single monopole with a label, for a family of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TransferLimits
import Canon.Lemmas.MonopoleFloer.Lines.OneGenerator

/-!
# Generators near a monopole

Let the monopoles for a one-form lie in clusters, and let a cluster consist of one nondegenerate
monopole, up to gauge transformations.  Then near perturbations have one generator with this label,
and it is represented by a pair near the monopole, in all norms.  For a family of data with a
continuous family of such monopoles this pair is near all of them at near points.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_tendsto_isRepresentedBy`: one
  datum.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_eventually_isRepresentedBy`: **a family.**
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Pairs that tend to a monopole** represent the only generators with its label. -/
theorem SliceDatum.IsClusterLabelling.exists_tendsto_isRepresentedBy {D : SliceDatum} {Λ : Type*}
    {A : Λ → ℝ} {w : ℝ → D.Slice → Fin 3 → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {κ a η E t : ℝ} {b : ℝ → ℝ}
    (h : D.IsClusterLabelling lab w κ b a η E) (ht : t ∈ Icc 0 1)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.TendsToForm q (w t))
    {x : MonopoleFloer.Field D.Slice} (hx : (D.perturb (h.isTame t)).IsNondegenerate x)
    {m : GradedLabel A} (hm : x ∈ lab m) (hma : A m.label ≤ a)
    (hu : ∀ {y l}, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) y → y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x) :
    ∃ y : ℕ → MonopoleFloer.Field D.Slice, (∀ n, IsSmoothField (y n)) ∧
      (∀ k, Tendsto (fun n => fieldNorm D.frame k (y n - x)) atTop (𝓝 0)) ∧
        ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q n →
          ∃ σ, (∀ g, X.label g = m.label ↔ g = σ) ∧ σ.IsRepresentedBy (y n) := by
  have h1 := h.eventually_exists_isRepresentedBy ht hq hx hm hma hu one_pos
  obtain ⟨F, _, _, _, Q, ε, hε, hqQ⟩ := hq
  obtain rfl : q = fun i => (fun _ => (w t, 0)) + Q.map (ε i) := funext₂ hqQ
  obtain ⟨y, hy, hyx, hyN, -⟩ :=
    IsNondegenerate.exists_tendsto (D := D.perturb (h.isTame t)) (Q := Q) hε hx
  obtain ⟨k, r, hr, h2⟩ := h.isLabelling.exists_forall_mem hm hx.1.smooth
  refine ⟨y, hy, hyx, ?_⟩
  filter_upwards [h1, hyN, (hyx k).eventually_lt_const hr] with n h1 h3 h4 X hX
  obtain ⟨σ, h5, h6, -⟩ := h1 X hX
  have h7 : IsMonopole D.isLocalFrameOn D.field X.perturbation (y n) := hX ▸ h3.1
  have h8 := h2 _ (hy n) h4
  obtain ⟨c, hc⟩ := IsGenerator.exists_isRepresentedBy (D := X.datum)
    ⟨h7, X.mem_allowed h7.toIsStationary h8 hma⟩
  obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.datum) (hy n))
  obtain rfl := h6 c (X.hasClusters.eq_of_mem hc hj h8).1
  exact ⟨c, fun g => ⟨h6 g, fun hg => hg ▸ h5⟩, hc⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {C : Set V}
  {t : V} {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {κ a η E : ℝ}
  {b : V → ℝ} {l : Λ} {z : V → MonopoleFloer.Field Y}

/-- **The only generators with a label**, for near data of a family, are near the monopole with this
label, in all norms, if these monopoles depend continuously on the parameter. -/
theorem DataPath.exists_forall_eventually_isRepresentedBy
    (h : ∀ p ∈ C, (P.datum p).IsClusterLabelling lab (fun _ => P.form p) κ (fun _ => b p) a η E)
    (hl : A l ≤ a) (hz : ∀ p ∈ C, (P.datum p).IsNondegenerate (z p) ∧
      (∃ m, z p ∈ lab m ∧ m.label = l) ∧ ∀ y, IsStationary (P.isLocalFrameOn p) (P.datum p).field
        (P.datum p).perturbation y → ∀ m, y ∈ lab m → m.label = l → ∃ g ∈ gaugeGroup Y,
          gaugeField (P.isLocalFrameOn p) (P.datum p).field g (z p) = y)
    (ht : t ∈ C) (hzt : ∀ k, Tendsto (fun p => fieldNorm (P.datum 0).frame k (z p - z t)) (𝓝[C] t)
      (𝓝 0)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ p ∈ C, ‖p - t‖ ≤ δ →
      ∀ {q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
        (P.datum p).TendsToForm q (P.form p) → ∀ᶠ n in atTop,
          ∀ X : (P.datum p).LabelledDatum lab a, X.perturbation = q n →
            ∃ σ, (∀ g, X.label g = l ↔ g = σ) ∧ ∃ y, σ.IsRepresentedBy y ∧
              fieldNorm (P.frame t) k (P.transfer p t y - z t) ≤ ε := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have he := P.isLocalFrameOn t
  have hzs (p : V) (hp : p ∈ C) : IsSmoothField (z p) := (hz p hp).1.1.smooth
  -- the monopoles at near points are near
  have h0 (k : ℕ) : Tendsto (fun p : C => fieldNorm (P.frame 0) k (z p - z t)) (𝓝 ⟨t, ht⟩) (𝓝 0) :=
    (tendsto_nhdsWithin_iff_subtype ht _ _).1 (hzt k)
  have h1 := P.tendsto_fieldNorm_transfer he (t := fun _ => t) continuous_subtype_val.continuousAt
    tendsto_const_nhds (fun p : C => hzs p p.2) (hzs t ht) (tendsto_fieldNorm_of_frame
      (P.isLocalFrameOn 0) he (fun p : C => hzs p p.2) (hzs t ht) h0) k
  obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (h1.eventually_le_const (half_pos hε))
  rw [P.transfer_self] at h2
  refine ⟨δ, hδ, fun p hp hpt q hq => ?_⟩
  obtain ⟨h3, ⟨m, hm, rfl⟩, hu⟩ := hz p hp
  obtain ⟨y, hy, hyz, h4⟩ : ∃ y : ℕ → MonopoleFloer.Field Y, (∀ n, IsSmoothField (y n)) ∧
      (∀ k, Tendsto (fun n => fieldNorm (P.frame p) k (y n - z p)) atTop (𝓝 0)) ∧ ∀ᶠ n in atTop,
        ∀ X : (P.datum p).LabelledDatum lab a, X.perturbation = q n →
          ∃ σ, (∀ g, X.label g = m.label ↔ g = σ) ∧ σ.IsRepresentedBy (y n) :=
    (h p hp).exists_tendsto_isRepresentedBy (t := 0) ⟨le_rfl, zero_le_one⟩ hq h3 hm hl
      fun hy hyl hlm => by
        obtain ⟨g, hg, rfl⟩ := hu _ hy _ hyl hlm
        exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField (P.datum p).field_ne_zero hg _⟩
  have h5 := P.tendsto_fieldNorm_transfer he (s := fun _ => p) (t := fun _ => t) tendsto_const_nhds
    tendsto_const_nhds hy (hzs p hp) (tendsto_fieldNorm_of_frame (P.isLocalFrameOn p) he hy
      (hzs p hp) hyz) k
  filter_upwards [h4, h5.eventually_le_const (half_pos hε)] with n h4 h5 X hX
  obtain ⟨σ, h6, h7⟩ := h4 X hX
  refine ⟨σ, h6, _, h7, ?_⟩
  have h8 {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) : IsSmoothField (P.transfer p t y) :=
    isSmoothField_transfer hy
  have h9 := fieldNorm_add_le he k (isSmoothField_sub (h8 (hy n)) (h8 (hzs p hp)))
    (isSmoothField_sub (h8 (hzs p hp)) (hzs t ht))
  rw [sub_add_sub_cancel] at h9
  have h10 := h2 (x := ⟨p, hp⟩) (by simpa [Subtype.dist_eq, dist_eq_norm] using hpt)
  linarith

end FurtherProofs.MonopoleKnot
