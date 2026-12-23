/-
Sup bounds for one-forms over four-orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevGain
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SupBound

/-!
# Sup bounds over an orbifold with ends

On a four-orbifold with finitely many cylindrical ends the covariant derivatives of a one-form up to
the order `m` are bounded by those up to the order `m + 4` in `L²`.  On the compact part this is the
inequality of Sobolev, and on an end it is that on one strip, moved in time.

## Main result

* `RefinedNotions.exists_orderSize_le_eLpNorm_univ`
-/

open scoped ENNReal NNReal Quaternion Manifold Topology
open MeasureTheory Set
open FurtherProofs.Orbifold
open FurtherProofs.InstantonKnot (isClosed_strip isCompact_strip mem_strip strip
  strip_subset_interior translate)
open FurtherProofs.PropertyP (FormSpace contDiff_stepCutoff stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero)

noncomputable section

namespace RefinedNotions

section Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Sup bounds on strips** of a cylinder, with one constant for all of them. -/
private theorem exists_orderSize_le_strip (F : MetricBundle T V) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ b : ℝ × N → PiLp 2 fun _ : Fin 4 => V, F.cylinder.forms.IsSmooth b → ∀ p : ℝ × N,
      F.cylinder.forms.orderSize m b p ≤ C * eLpNorm (F.cylinder.forms.orderSize (m + 4) b) 2
        (T.cylinder.volume.restrict (strip N 1 p.1)) := by
  have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient I N
  rcases isEmpty_or_nonempty N with _ | _
  · exact ⟨0, fun b _ p => isEmptyElim p.2⟩
  obtain ⟨C, hC⟩ := F.cylinder.forms.exists_orderSize_le_eLpNorm
    (isCompact_strip (N := N) (r := 0) (s := 0)) (strip_subset_interior one_pos) m
  rw [show Module.finrank ℝ (ℝ × E) = 4 from T.cylinder.finrank_eq] at hC
  refine ⟨C, fun b hb p => ?_⟩
  have hI := F.isIdentification_translate p.1
  have hb' : F.cylinder.forms.IsSmooth (b ∘ translate N p.1) := MetricBundle.isSmooth_iff.2
    fun q => (hI.forms.isSmoothAt_comp_iff (mem_univ q)).2 (hb.isSmoothAt _)
  have h2 (k : ℕ) : F.cylinder.forms.orderSize k (b ∘ translate N p.1) =
      fun q => F.cylinder.forms.orderSize k b (q.1 + p.1, q.2) :=
    funext fun q => hI.forms.orderSize_comp k (mem_univ q) (hb.isSmoothAt _)
  have h1 := hC _ hb' (0, p.2) (by simp [mem_strip])
  rw [h2, h2, T.eLpNorm_strip_add (F.cylinder.forms.orderSize (m + 4) b)] at h1
  simpa only [zero_add] using h1

end Strip

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **Sup bounds** far out on an end. -/
private theorem exists_orderSize_le_end {e : F.End J} {τ : M → ℝ} (hτ : IsSmoothFunction I τ)
    (hτe : ∀ p ∈ e.toEnd.map.source, τ (e.toEnd.map p) = e.toEnd.sign * p.1) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ w : M → FormSpace, F.forms.IsSmooth w → ∀ p, 4 ≤ e.toEnd.sign * p.1 →
      F.forms.orderSize m w (e.toEnd.map p) ≤
        C * eLpNorm (F.forms.orderSize (m + 4) w) 2 T.volume := by
  obtain ⟨C, hC⟩ := exists_orderSize_le_strip e.bundle.toMetricBundle m
  refine ⟨C, fun w hw p hp => ?_⟩
  set b : ℝ × e.toEnd.Slice → FormSpace := e.toEnd.pull fun x => (1 - stepCutoff 1 (τ x)) • w x
  have hφ : IsSmoothFunction I fun x => 1 - stepCutoff 1 (τ x) :=
    (contDiff_const.sub (contDiff_stepCutoff 1)).contMDiff.comp hτ
  have hb : e.bundle.cylinder.forms.IsSmooth b :=
    MetricFrame.End.isSmooth_pull e.isIdentification.forms (hw.smul hφ) one_pos fun p hp h => by
      rw [hτe p hp, stepCutoff_eq_one h, sub_self, zero_smul]
  have h1 (k : ℕ) {q : ℝ × e.toEnd.Slice} (hq : 2 < e.toEnd.sign * q.1) :
      e.bundle.cylinder.forms.orderSize k b q = F.forms.orderSize k w (e.toEnd.map q) := by
    refine (MetricBundle.orderSize_congr_of_eventuallyEq k ?_).trans
      (e.isIdentification.forms.orderSize_comp k ((e.toEnd.mem_source_map q).2 (two_pos.trans hq))
        (hw.isSmoothAt _))
    have h1 : Continuous fun q : ℝ × e.toEnd.Slice => e.toEnd.sign * q.1 := by fun_prop
    filter_upwards [(isOpen_Ioi.preimage h1).mem_nhds hq] with q hq
    have hq' := (e.toEnd.mem_source_map q).2 (two_pos.trans hq)
    refine (MetricFrame.End.pull_apply _ hq').trans ?_
    rw [Function.comp_apply, hτe q hq', stepCutoff_eq_zero (le_of_eq_of_le (by norm_num)
      (le_of_lt hq)), sub_zero, one_smul]
  have hlate {q : ℝ × e.toEnd.Slice} (hq : q ∈ strip e.toEnd.Slice 1 p.1) :
      2 < e.toEnd.sign * q.1 := by
    have h3 : |e.toEnd.sign * q.1 - e.toEnd.sign * p.1| ≤ 1 := by
      rw [← mul_sub, abs_mul, e.toEnd.abs_sign, one_mul]
      exact mem_strip.1 hq
    linarith [(abs_le.1 h3).1]
  have hf : Measurable (F.forms.orderSize (m + 4) w) := MetricBundle.measurable_orderSize (m + 4) hw
  have hp' : 2 < e.toEnd.sign * p.1 := by linarith
  refine (h1 m hp').symm.trans_le ((hC b hb p).trans (mul_le_mul' le_rfl ?_))
  have hI := e.toEnd.isIdentification
  have hs : strip e.toEnd.Slice 1 p.1 ⊆ e.toEnd.map.source := fun q hq =>
    (e.toEnd.mem_source_map q).2 (two_pos.trans (hlate hq))
  calc eLpNorm (e.bundle.cylinder.forms.orderSize (m + 4) b) 2
        (e.toEnd.frame.cylinder.volume.restrict (strip e.toEnd.Slice 1 p.1))
      = eLpNorm (F.forms.orderSize (m + 4) w ∘ e.toEnd.map) 2
          (e.toEnd.frame.cylinder.volume.restrict (strip e.toEnd.Slice 1 p.1)) :=
        eLpNorm_congr_ae ((ae_restrict_iff' isClosed_strip.measurableSet).2
          (.of_forall fun q hq => h1 _ (hlate hq)))
    _ ≤ eLpNorm (F.forms.orderSize (m + 4) w ∘ e.toEnd.map) 2
          (e.toEnd.frame.cylinder.volume.restrict e.toEnd.map.source) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)
    _ = eLpNorm (F.forms.orderSize (m + 4) w) 2 (T.volume.restrict e.toEnd.map.target) := by
        rw [← hI.map_restrict, eLpNorm_map_measure hf.aestronglyMeasurable hI.aemeasurable]
    _ ≤ eLpNorm (F.forms.orderSize (m + 4) w) 2 T.volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Sup bounds** over an orbifold with cylindrical ends. -/
theorem exists_orderSize_le_eLpNorm_univ {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    (W : F.Ends N ε) (m : ℕ) : ∃ C : ℝ≥0, ∀ w : M → FormSpace, F.forms.IsSmooth w → ∀ x,
      F.forms.orderSize m w x ≤ C * eLpNorm (F.forms.orderSize (m + 4) w) 2 T.volume := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨0, fun w _ x => isEmptyElim x⟩
  obtain ⟨C₀, hC₀⟩ := F.forms.exists_orderSize_le_eLpNorm (W.isEndSystem.isCompact_le 4)
    (K' := univ) (by simp) m
  rw [T.finrank_eq, Measure.restrict_univ] at hC₀
  choose C hC using fun k => exists_orderSize_le_end (e := W.toEnd k) W.isEndSystem.contMDiff
    (W.isEndSystem.apply_map k) m
  obtain ⟨C₁, hC₁⟩ := (finite_range C).bddAbove
  refine ⟨max C₀ C₁, fun w hw x => ?_⟩
  rcases le_or_gt (W.time x) 4 with hx | hx
  · exact (hC₀ w hw x hx).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) le_rfl)
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((by norm_num : (0 : ℝ) < 4).trans hx)
    rw [W.isEndSystem.apply_map k p hp] at hx
    exact (hC k w hw p hx.le).trans (mul_le_mul' (ENNReal.coe_le_coe.2
      ((hC₁ ⟨k, rfl⟩).trans (le_max_right _ _))) le_rfl)

end RefinedNotions
