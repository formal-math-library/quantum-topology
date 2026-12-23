/-
The limits of trajectories with the label of one monopole.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.NearPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic

/-!
# The ends of trajectories with labels

If up to gauge transformations there is only one monopole with a label, then all trajectories of
finite energy which have this label at early or at late times tend to it.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_tendsToField`
-/

open Filter MeasureTheory MonopoleFloer Set Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ}
  {κ a η E : ℝ} {b : ℝ → ℝ}

/-- The limits of pairs with the label `l`, of any degree. -/
private def closurePairs (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)) (l : Λ) :
    Set (MonopoleFloer.Field D.Slice) :=
  {x | IsSmoothField x ∧ ∀ k, ∀ r > 0, ∃ m, m.label = l ∧ ∃ y ∈ lab m, IsSmoothField y ∧
    fieldNorm D.frame k (y - x) < r}

/-- The limits of pairs with one label form a region. -/
private theorem IsClusterLabelling.isRegion_closurePairs
    (h : D.IsClusterLabelling lab w κ b a η E) (l : Λ) :
    IsRegion D.isLocalFrameOn D.field (closurePairs lab l) where
  gaugeField_mem g hg x hx := by
    have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero
    refine ⟨isSmoothField_gaugeField hn hg hx.1, fun k r hr => ?_⟩
    choose m hm y hy hys hyx using fun n : ℕ =>
      hx.2 k _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    have h1 := tendsto_fieldNorm_gaugeField (he := D.isLocalFrameOn) D.contMDiff_field
      D.field_ne_zero hg hys hx.1 k (squeeze_zero (fun _ => Real.sqrt_nonneg _)
        (fun n => (hyx n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨n, hn'⟩ := (h1.eventually_lt_const hr).exists
    have h2 := isSmoothField_gaugeField hn hg (hys n)
    obtain ⟨i, hi⟩ : ∃ i, D.HasDegree (y n) i := exists_hasFlow (zeroPart_mem_symmOps (hys n))
    obtain ⟨j, hj⟩ : ∃ j, D.HasDegree (gaugeField D.isLocalFrameOn D.field g (y n)) j :=
      exists_hasFlow (zeroPart_mem_symmOps h2)
    exact ⟨_, by exact hm n, _, h.gaugeField_mem hg (hy n) (hys n) hi hj, h2, hn'⟩
  mem_of_near y hy h := by
    refine ⟨hy, fun k r hr => ?_⟩
    obtain ⟨x, hx, hxs, hxy⟩ := h k (r / 2) (half_pos hr)
    obtain ⟨m, hm, z, hz, hzs, hzx⟩ := hx.2 k (r / 2) (half_pos hr)
    exact ⟨m, hm, z, hz, hzs,
      (fieldNorm_sub_le D.isLocalFrameOn hzs hxs hy k).trans_lt (by linarith)⟩

/-- **Trajectories with the label of one monopole** tend to a gauge transform of it. -/
theorem IsClusterLabelling.exists_tendsToField (h : D.IsClusterLabelling lab w κ b a η E) {s : ℝ}
    (hs : s ∈ Icc 0 1) {x : MonopoleFloer.Field D.Slice}
    (hx : (D.perturb (h.isTame s)).IsNondegenerate x) {l : GradedLabel A}
    (hu : ∀ y, IsStationary D.isLocalFrameOn D.field (fun _ => (w s, 0)) y → ∀ m, y ∈ lab m →
      m.label = l.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x = y)
    {f : Filter ℝ} (hf : f = atBot ∨ f = atTop) {I : Set ℝ} (hI : I ∈ f)
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ _ => (w s, 0)) I z) {E₀ : ℝ}
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E₀)
    (hl : ∀ᶠ t in f, z t ∈ lab l) :
    ∃ g ∈ gaugeGroup D.Slice, TendsToField D.frame f z
      (gaugeField D.isLocalFrameOn D.field g x) := by
  have he := D.isLocalFrameOn
  have hq := h.isTame s
  have hzs := isSmoothField_slice hz.1
  have hR := h.isRegion_closurePairs l.label
  -- stationary limits of pairs with the label are gauge transforms of the monopole
  have key (y) (hy : y ∈ closurePairs lab l.label)
      (hy0 : IsStationary D.isLocalFrameOn D.field (fun _ => (w s, 0)) y) :
      ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x = y := by
    obtain ⟨m, hm⟩ := (h.keepsLabels hs 0 0).exists_mem (w := fun _ => 1) (fun _ => zero_le_one)
      (by simp) (by simpa using hy0) fun k r hr => (hy.2 k r hr).imp fun _ => And.right
    obtain ⟨k, r, hr, h1⟩ := h.isLabelling.exists_forall_mem hm hy.1
    obtain ⟨m', hm', y', hy', hys, h2⟩ := hy.2 k r hr
    exact hu y hy0 m hm (h.isLabelling.eq_of_mem hy' (h1 y' hys h2) ▸ hm')
  have hM : IsMorse D.isLocalFrameOn D.field (fun _ => (w s, 0)) (closurePairs lab l.label) := by
    refine ⟨hR, fun y hy hy0 => ?_⟩
    obtain ⟨g, hg, rfl⟩ := key y hy hy0
    exact hx.isMorseAt.gaugeField D.contMDiff_field D.field_ne_zero hq hg
  have hl' : ∀ᶠ t in f, z t ∈ closurePairs lab l.label := hl.mono fun t ht =>
    ⟨hzs t, fun k r hr => ⟨l, rfl, z t, ht, hzs t, by rwa [sub_self, fieldNorm_zero_right]⟩⟩
  obtain ⟨y, hy, hzy⟩ : ∃ y, IsStationary D.isLocalFrameOn D.field (fun _ => (w s, 0)) y ∧
      TendsToField D.frame f z y := by
    rcases hf with rfl | rfl
    · obtain ⟨_, -, h1⟩ := hM.exists_tendsToField_atBot D.contMDiff_field D.field_ne_zero hq
      obtain ⟨b, hb⟩ := eventually_atBot.1 (hl'.and hI)
      obtain ⟨y, hy, hzy, -⟩ := h1 z b E₀ fun a ha =>
        ⟨⟨hz.mono fun t ht => (hb t ht.2).2, fun t ht => (hb t ht.2).1⟩, hE a b ha⟩
      exact ⟨y, hy, hzy⟩
    · obtain ⟨_, -, h1⟩ := hM.exists_tendsToField_atTop D.contMDiff_field D.field_ne_zero hq
      obtain ⟨a, ha⟩ := eventually_atTop.1 (hl'.and hI)
      obtain ⟨y, hy, hzy, -⟩ := h1 z a E₀ fun b hb =>
        ⟨⟨hz.mono fun t ht => (ha t ht.1).2, fun t ht => (ha t ht.1).1⟩, hE a b hb⟩
      exact ⟨y, hy, hzy⟩
  have hf' : f.NeBot := by
    rcases hf with rfl | rfl <;> infer_instance
  obtain ⟨g, hg, rfl⟩ := key y (hR.mem_of_near y hy.smooth fun k ε hε =>
    let ⟨t, ht, hty⟩ := (hl'.and
      (((tendsToField_iff he hzs hy.smooth).1 hzy k).eventually_le_const hε)).exists
    ⟨z t, ht, hzs t, hty⟩) hy
  exact ⟨g, hg, hzy⟩

end FurtherProofs.MonopoleKnot.SliceDatum
