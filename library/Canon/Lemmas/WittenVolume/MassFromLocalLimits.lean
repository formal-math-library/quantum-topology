/-
The total mass of a measure that is locally the limit of a family of measures.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Regular

/-!
# The mass of a measure from local limits

Let `ν i` be finite measures on a compact metrisable space whose masses tend to `S`, which put
small mass near a closed set `B` and which near every point of an open set `R`, and near every
point outside `R ∪ B`, tend to a measure `m` carried by `R`.  Then `m` has mass `S`.

* `WittenVolume.measure_univ_eq_of_local_limits`: this statement.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace WittenVolume

/-- The measure `m` is the limit of `ν` near the set `O`. -/
def IsLocalLimit {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] {α : Type*} (l : Filter α)
    (ν : α → Measure Q) (m : Measure Q) (O : Set Q) : Prop :=
  ∀ F : C(Q, ℝ), tsupport F ⊆ O → Integrable F m ∧
    Tendsto (fun i => ∫ q, F q ∂ν i) l (𝓝 (∫ q, F q ∂m))

variable {Q : Type*} [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]

omit [CompactSpace Q] [BorelSpace Q] in
/-- A set where the measures eventually vanish and which misses the carrier of `m` is a set of
local limit. -/
theorem isLocalLimit_of_eventually_zero {α : Type*} {l : Filter α} {ν : α → Measure Q}
    {m : Measure Q} {O : Set Q} (hν : ∀ᶠ i in l, ν i O = 0) (hm : m O = 0) :
    IsLocalLimit l ν m O := by
  intro F hF
  have hzero : ∀ μ : Measure Q, μ O = 0 → ⇑F =ᵐ[μ] (0 : Q → ℝ) := fun μ hμ => by
    filter_upwards [show ∀ᵐ q ∂μ, q ∉ O from measure_eq_zero_iff_ae_notMem.1 hμ] with q hq
    exact image_eq_zero_of_notMem_tsupport fun h => hq (hF h)
  refine ⟨(integrable_zero _ _ _).congr (hzero m hm).symm, ?_⟩
  rw [integral_congr_ae (hzero m hm)]
  simp only [Pi.zero_apply, integral_zero]
  exact tendsto_const_nhds.congr' (hν.mono fun i hi => by simp [integral_congr_ae (hzero _ hi)])

/-- A function whose support is covered by sets of local limit has a limit. -/
theorem isLocalLimit_iUnion {α : Type*} {l : Filter α} {ν : α → Measure Q}
    [∀ i, IsFiniteMeasure (ν i)] {m : Measure Q} {ι : Type*} (O : ι → Set Q)
    (hO : ∀ k, IsOpen (O k)) (h : ∀ k, IsLocalLimit l ν m (O k)) :
    IsLocalLimit l ν m (⋃ k, O k) := by
  intro F hF
  obtain ⟨t, ht⟩ := (isClosed_tsupport F).isCompact.elim_finite_subcover O hO hF
  let U : {k // k ∈ t} → Set Q := fun k => O k
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate (isClosed_tsupport F) U (fun k => hO _)
    (fun q hq => by
      obtain ⟨k, hk, hqk⟩ := Set.mem_iUnion₂.1 (ht hq)
      exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, hqk⟩)
  have hsum : ∀ q, F q = ∑ k, p k q * F q := fun q => by
    by_cases hq : q ∈ tsupport F
    · rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, p.sum_eq_one hq, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hq]
  have hk : ∀ k, Integrable (fun q => p k q * F q) m ∧
      Tendsto (fun i => ∫ q, p k q * F q ∂ν i) l (𝓝 (∫ q, p k q * F q ∂m)) := fun k =>
    h k ⟨fun q => p k q * F q, (p k).continuous.mul F.continuous⟩
      ((tsupport_mul_subset_left (f := ⇑(p k)) (g := ⇑F)).trans (hp k))
  refine ⟨(integrable_finsetSum _ fun k _ => (hk k).1).congr
    (.of_forall fun q => (hsum q).symm), ?_⟩
  have hν : ∀ i, ∫ q, F q ∂ν i = ∑ k, ∫ q, p k q * F q ∂ν i := fun i => by
    have hi : ∀ k, Integrable (fun q => p k q * F q) (ν i) := fun k =>
      ((p k).continuous.mul F.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum _ fun k _ => hi k]
    exact integral_congr_ae (.of_forall hsum)
  simp only [hν]
  rw [integral_congr_ae (.of_forall hsum), integral_finsetSum _ fun k _ => (hk k).1]
  exact tendsto_finsetSum _ fun k _ => (hk k).2

omit [MeasurableSpace Q] [BorelSpace Q] [CompactSpace Q] in
/-- An open set is exhausted by the level sets at `1` of cut-off functions supported inside it. -/
theorem exists_cutoff {R : Set Q} (hR : IsOpen R) :
    ∃ w : ℕ → C(Q, ℝ), (∀ n q, 0 ≤ w n q) ∧ (∀ n q, w n q ≤ 1) ∧ (∀ n, tsupport (w n) ⊆ R) ∧
      Monotone (fun n => {q | w n q = 1}) ∧ ∀ q ∈ R, ∃ n, w n q = 1 := by
  rcases Set.eq_empty_or_nonempty Rᶜ with h | h
  · exact ⟨fun _ => 1, fun _ _ => zero_le_one, fun _ _ => le_rfl,
      fun _ => by simp [Set.compl_empty_iff.1 h], monotone_const, fun q _ => ⟨0, rfl⟩⟩
  let w : ℕ → C(Q, ℝ) := fun n => ⟨fun q => max 0 (min 1 ((n : ℝ) * Metric.infDist q Rᶜ - 1)),
    continuous_const.max (continuous_const.min
      ((continuous_const.mul (Metric.continuous_infDist_pt _)).sub continuous_const))⟩
  refine ⟨w, fun n q => le_max_left _ _, fun n q => max_le zero_le_one (min_le_left _ _),
    fun n q hq => ?_, fun a b hab q (hq : w a q = 1) => ?_, fun q hq => ?_⟩
  · by_contra hqR
    have hsub : Function.support (w n) ⊆ {q | 1 ≤ (n : ℝ) * Metric.infDist q Rᶜ} := fun x hx => by
      by_contra hlt
      rw [Set.mem_ofPred_eq, not_le] at hlt
      exact hx (max_eq_left ((min_le_right _ _).trans (by linarith)))
    have h1 : 1 ≤ (n : ℝ) * Metric.infDist q Rᶜ := closure_minimal hsub
      (isClosed_le continuous_const (continuous_const.mul (Metric.continuous_infDist_pt _))) hq
    rw [Metric.infDist_zero_of_mem hqR, mul_zero] at h1
    norm_num at h1
  · have hmul : (a : ℝ) * Metric.infDist q Rᶜ ≤ (b : ℝ) * Metric.infDist q Rᶜ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) Metric.infDist_nonneg
    refine le_antisymm (max_le zero_le_one (min_le_left _ _)) (hq ▸ ?_)
    show max 0 (min 1 _) ≤ max 0 (min 1 _)
    exact max_le_max_left _ (min_le_min_left _ (by linarith))
  · have hpos : 0 < Metric.infDist q Rᶜ :=
      (hR.isClosed_compl.notMem_iff_infDist_pos h).1 (not_not.2 hq)
    obtain ⟨n, hn⟩ := exists_nat_ge (2 / Metric.infDist q Rᶜ)
    rw [div_le_iff₀ hpos] at hn
    refine ⟨n, ?_⟩
    show max 0 (min 1 ((n : ℝ) * Metric.infDist q Rᶜ - 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- **The mass from local limits.**  If the masses of the finite measures `ν i` tend to `S`, the
measures are small near the closed set `B`, and `m`, carried by the open set `R`, is their limit
near every point of `R` and near every point outside `R ∪ B`, then `m` has mass `S`. -/
theorem measure_univ_eq_of_local_limits {α : Type*} {l : Filter α} [l.NeBot]
    {ν : α → Measure Q} [∀ i, IsFiniteMeasure (ν i)] {m : Measure Q} {S : ℝ} {B R : Set Q}
    (hR : IsOpen R) (hmR : m Rᶜ = 0)
    (hmass : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 S))
    (hsmall : ∀ ε > (0 : ℝ), ∃ φ : C(Q, ℝ), (∀ q, 0 ≤ φ q) ∧ (∀ q, φ q ≤ 1) ∧
      (∃ U, IsOpen U ∧ B ⊆ U ∧ ∀ q ∈ U, φ q = 1) ∧ ∀ᶠ i in l, ∫ q, φ q ∂ν i ≤ ε)
    (hloc : ∀ q ∈ R ∪ Bᶜ, ∃ O, IsOpen O ∧ q ∈ O ∧ IsLocalLimit l ν m O) :
    m Set.univ = ENNReal.ofReal S := by
  choose O hOo hqO hOl using hloc
  have hall : IsLocalLimit l ν m (R ∪ Bᶜ) := by
    intro F hF
    refine isLocalLimit_iUnion (fun q : ↥(R ∪ Bᶜ) => O q q.2) (fun q => hOo _ _)
      (fun q => hOl _ _) F fun q hq => ?_
    exact Set.mem_iUnion.2 ⟨⟨q, hF hq⟩, hqO q (hF hq)⟩
  have hintν : ∀ (i : α) (F : C(Q, ℝ)), Integrable F (ν i) := fun i F =>
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintm : ∀ F : C(Q, ℝ), tsupport F ⊆ R ∪ Bᶜ → Integrable F m := fun F hF => (hall F hF).1
  apply le_antisymm
  · -- cut off functions inside `R` have integral at most `S`
    obtain ⟨w, hw0, hw1, hws, hwm, hwR⟩ := exists_cutoff hR
    have hbound : ∀ n, m {q | w n q = 1} ≤ ENNReal.ofReal S := by
      intro n
      have hs : tsupport (w n) ⊆ R ∪ Bᶜ := (hws n).trans Set.subset_union_left
      have hle : ∫ q, w n q ∂m ≤ S := le_of_tendsto_of_tendsto (hall (w n) hs).2 hmass
        (.of_forall fun i => by
          refine (integral_mono (hintν i (w n)) (integrable_const 1) (hw1 n)).trans_eq ?_
          simp)
      calc m {q | w n q = 1} ≤ m {q | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (w n q)} :=
            measure_mono fun q (hq : w n q = 1) => by simp [hq]
        _ ≤ ∫⁻ q, ENNReal.ofReal (w n q) ∂m := by
            simpa using mul_meas_ge_le_lintegral (μ := m)
              (ENNReal.measurable_ofReal.comp (w n).continuous.measurable) 1
        _ = ENNReal.ofReal (∫ q, w n q ∂m) :=
            (ofReal_integral_eq_lintegral_ofReal (hintm _ hs) (.of_forall (hw0 n))).symm
        _ ≤ ENNReal.ofReal S := ENNReal.ofReal_le_ofReal hle
    calc m Set.univ ≤ m R + m Rᶜ := by
          rw [← Set.union_compl_self R]
          exact measure_union_le _ _
      _ = m R := by rw [hmR, add_zero]
      _ ≤ m (⋃ n, {q | w n q = 1}) := measure_mono fun q hq => Set.mem_iUnion.2 (hwR q hq)
      _ = ⨆ n, m {q | w n q = 1} := hwm.measure_iUnion
      _ ≤ ENNReal.ofReal S := iSup_le hbound
  · -- functions equal to one outside a small neighbourhood of `B` have integral nearly `S`
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
    obtain ⟨φ, hφ0, hφ1, ⟨U, hUo, hBU, hU⟩, hφ⟩ := hsmall ε hε
    let F : C(Q, ℝ) := 1 - φ
    have hs : tsupport F ⊆ R ∪ Bᶜ := by
      have hsupp : Function.support F ⊆ Uᶜ := fun q hq hqU => hq (by simp [F, hU q hqU])
      exact fun q hq => Or.inr fun hqB =>
        closure_minimal hsupp hUo.isClosed_compl hq (hBU hqB)
    have hlim : S - ε ≤ ∫ q, F q ∂m := by
      refine le_of_tendsto_of_tendsto (hmass.sub_const (ε : ℝ)) (hall F hs).2 (hφ.mono fun i hi => ?_)
      show (ν i).real Set.univ - ε ≤ ∫ q, F q ∂ν i
      simp only [F, ContinuousMap.sub_apply, ContinuousMap.one_apply]
      rw [integral_sub (integrable_const _) (hintν i φ), integral_const, smul_eq_mul, mul_one]
      linarith
    calc ENNReal.ofReal S ≤ ENNReal.ofReal (∫ q, F q ∂m + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (∫ q, F q ∂m) + ε := by
          refine ENNReal.ofReal_add_le.trans ?_
          rw [ENNReal.ofReal_coe_nnreal]
      _ ≤ m Set.univ + ε := by
          refine add_le_add_left ?_ _ |>.trans_eq rfl
          rw [ofReal_integral_eq_lintegral_ofReal (hintm F hs)
            (.of_forall fun q => sub_nonneg.2 (hφ1 q))]
          refine (lintegral_mono (g := fun _ => 1) fun q => ENNReal.ofReal_le_one.2 ?_).trans ?_
          · simpa [F] using hφ0 q
          · simp

end WittenVolume
