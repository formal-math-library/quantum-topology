import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Regular levels of functions of one variable and the number of their hits

The critical values of countably many differentiable functions of one variable form a null set, and
the number of times a continuously differentiable function takes a level integrates to
at most its variation, so some regular level is taken at most variation divided by length times.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal Function

namespace Canon

/-- The critical values of countably many differentiable functions of one variable form a null
set. -/
theorem volume_iUnion_critical_eq_zero {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ} {s : ι → Set ℝ}
    (hf : ∀ i, ∀ x ∈ s i, DifferentiableAt ℝ (f i) x) :
    volume (⋃ i, f i '' {x ∈ s i | deriv (f i) x = 0}) = 0 :=
  measure_iUnion_null fun i => Skein.null_image_of_not_surjective volume le_rfl (f i)
    (fun x hx => hf i x hx.1) fun x hx hsurj => by
      obtain ⟨u, hu⟩ := hsurj 1
      have h := fderiv_eq_deriv_mul (f := f i) (x := x) (y := u)
      simp [hu, hx.2] at h

/-- The regular points of a continuously differentiable function split into countably many
measurable pieces on each of which it is injective, and the images of these pieces have total
measure at most the variation. -/
theorem exists_injOn_pieces {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ B : ℕ → Set ℝ, (∀ k, MeasurableSet (f '' B k)) ∧ (∀ k, InjOn f (B k)) ∧
      {x ∈ Icc (0 : ℝ) 1 | deriv f x ≠ 0} ⊆ ⋃ k, B k ∧
      ∑' k, volume (f '' B k) ≤ ENNReal.ofReal (∫ x in (0 : ℝ)..1, |deriv f x|) := by
  have hd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hloc : ∀ x : {x | deriv f x ≠ 0}, ∃ r > 0, InjOn f (Metric.ball x.1 r) := fun ⟨x, hx⟩ => by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hd.continuousAt (x := x)).eventually_ne hx)
    refine ⟨r, hr, fun y hy y' hy' he => ?_⟩
    by_contra hyy
    wlog hlt : y < y' generalizing y y'
    · exact this y' hy' y hy he.symm (Ne.symm hyy) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hyy))
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt hf.continuous.continuousOn he
    exact hball ((convex_ball x r).ordConnected.out hy hy' (Ioo_subset_Icc_self hc)) hc0
  choose r hr hinj using hloc
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : {x | deriv f x ≠ 0} => Metric.ball x.1 (r x)) fun _ => Metric.isOpen_ball
  rcases T.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, by simp, by simp, fun x hx => ?_, by simp⟩
    exact absurd (hTu.ge (mem_iUnion.2 ⟨⟨x, hx.2⟩, Metric.mem_ball_self (hr _)⟩)) (by simp)
  obtain ⟨e, rfl⟩ := hT.exists_eq_range hne
  set W : ℕ → Set ℝ := fun n => Metric.ball (e n).1 (r (e n)) ∩ Icc 0 1 with hW
  have hWm : ∀ n, MeasurableSet (disjointed W n) := fun n =>
    MeasurableSet.disjointed (fun m => measurableSet_ball.inter measurableSet_Icc) n
  have hsub : ∀ n, disjointed W n ⊆ W n := disjointed_le W
  have hi : ∀ n, InjOn f (disjointed W n) := fun n =>
    (hinj (e n)).mono ((hsub n).trans inter_subset_left)
  refine ⟨disjointed W, fun n => (hWm n).image_of_continuousOn_injOn
    hf.continuous.continuousOn (hi n), hi, fun x hx => ?_, ?_⟩
  · rw [iUnion_disjointed]
    obtain ⟨y, hy⟩ := mem_iUnion.1 (hTu.ge (mem_iUnion.2 ⟨⟨x, hx.2⟩, Metric.mem_ball_self (hr _)⟩))
    obtain ⟨⟨n, rfl⟩, hxn⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨n, hxn, hx.1⟩
  have hvol : ∀ n, volume (f '' disjointed W n) =
      ∫⁻ x in disjointed W n, ENNReal.ofReal |deriv f x| := fun n => by
    simpa using lintegral_image_eq_lintegral_abs_deriv_mul (hWm n)
      (fun x _ => (hdiff x).hasDerivAt.hasDerivWithinAt) (hi n) 1
  simp_rw [hvol]
  rw [← lintegral_iUnion hWm (disjoint_disjointed W), intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
      (hd.abs.continuousOn.integrableOn_Icc) (ae_of_all _ fun x => abs_nonneg _)]
  exact lintegral_mono_set (by
    rw [iUnion_disjointed]
    exact iUnion_subset fun n => inter_subset_right)

/-- Finitely many continuously differentiable functions have a level in a given interval, outside
a given null set, which all of them take only regularly in the unit interval, together at most
their total variation divided by the length of the interval times. -/
theorem exists_regular_level_ncard_le_notMem {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {a b : ℝ} (hab : a < b) {Z₀ : Set ℝ} (hZ₀ : volume Z₀ = 0) :
    ∃ t ∈ Ioo a b, t ∉ Z₀ ∧ (∀ i, {x ∈ Icc (0 : ℝ) 1 | f i x = t}.Finite) ∧
      (∀ i, ∀ x ∈ Icc (0 : ℝ) 1, f i x = t → deriv (f i) x ≠ 0) ∧
      (∑ i, {x ∈ Icc (0 : ℝ) 1 | f i x = t}.ncard : ℝ) * (b - a) ≤
        ∑ i, ∫ x in (0 : ℝ)..1, |deriv (f i) x| := by
  classical
  set V := ∑ i, ∫ x in (0 : ℝ)..1, |deriv (f i) x| with hV
  have hV0 : 0 ≤ V :=
    Finset.sum_nonneg fun i _ =>
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  choose B hBm hBi hBc hBv using fun i => exists_injOn_pieces (hf i)
  set g : ℝ → ℝ≥0∞ := fun t => ∑ i, ∑' k, (f i '' B i k).indicator 1 t with hg
  have hgint : ∫⁻ t in Ioo a b, g t ≤ ENNReal.ofReal V := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    simp only [hg]
    have hm : ∀ i k, Measurable ((f i '' B i k).indicator (1 : ℝ → ℝ≥0∞)) := fun i k =>
      measurable_one.indicator (hBm i k)
    rw [lintegral_finsetSum _ fun i _ => Measurable.tsum (hm i),
      hV, ENNReal.ofReal_sum_of_nonneg fun i _ =>
        intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_tsum fun k => (hm i k).aemeasurable]
    simpa [lintegral_indicator_one (hBm i _)] using hBv i
  set Z := ⋃ i, f i '' {x ∈ Icc (0 : ℝ) 1 | deriv (f i) x = 0}
  have hZ : volume Z = 0 := volume_iUnion_critical_eq_zero
    fun i x _ => (hf i).differentiable one_ne_zero x
  have hreg : ∀ t ∉ Z, ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, f i x = t → deriv (f i) x ≠ 0 :=
    fun t ht i x hx hxt h0 => ht (mem_iUnion.2 ⟨i, x, ⟨hx, h0⟩, hxt⟩)
  -- a finite set of regular hits is counted by the pieces
  have hcount : ∀ t ∉ Z, ∀ i, ∀ F : Finset ℝ, ↑F ⊆ {x ∈ Icc (0 : ℝ) 1 | f i x = t} →
      (F.card : ℝ≥0∞) ≤ ∑' k, (f i '' B i k).indicator 1 t := by
    intro t ht i F hF
    have hk : ∀ x ∈ F, ∃ k, x ∈ B i k := fun x hx =>
      mem_iUnion.1 (hBc i ⟨(hF hx).1, hreg t ht i x (hF hx).1 (hF hx).2⟩)
    choose! k hk using hk
    calc (F.card : ℝ≥0∞) = ((F.image k).card : ℝ≥0∞) := by
          rw [Finset.card_image_of_injOn fun x hx y hy (h : k x = k y) =>
            hBi i (k x) (hk x hx) (h.symm ▸ hk y hy : y ∈ B i (k x))
              ((hF hx).2.trans (hF hy).2.symm)]
      _ = ∑ m ∈ F.image k, (f i '' B i m).indicator 1 t := by
          rw [Finset.cast_card]
          refine Finset.sum_congr rfl fun m hm => ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
          rw [indicator_of_mem (show t ∈ f i '' B i (k x) from ⟨x, hk x hx, (hF hx).2⟩),
            Pi.one_apply]
      _ ≤ _ := ENNReal.sum_le_tsum _
  obtain ⟨t, ht, htZ₀, htZ, hgt⟩ :
      ∃ t ∈ Ioo a b, t ∉ Z₀ ∧ t ∉ Z ∧ g t ≤ ENNReal.ofReal (V / (b - a)) := by
    have hvol : (volume.restrict (Ioo a b)) univ ≠ 0 := by simpa using hab
    obtain ⟨t, htn, hgt⟩ := exists_notMem_null_le_laverage (μ := volume.restrict (Ioo a b))
      (fun h => hvol (by rw [h]; simp))
      (show Measurable g from Finset.measurable_sum _ fun i _ =>
        Measurable.tsum fun k => measurable_one.indicator (hBm i k)).aemeasurable
      (N := Z₀ ∪ Z ∪ (Ioo a b)ᶜ) (measure_union_null
        (le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_union_null hZ₀ hZ).le) zero_le)
        (by rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]))
    simp only [mem_union, mem_compl_iff, not_or, not_not] at htn
    refine ⟨t, htn.2, htn.1.1, htn.1.2, hgt.trans ?_⟩
    rw [laverage_eq, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.ofReal_div_of_pos (sub_pos.2 hab)]
    exact ENNReal.div_le_div_right hgint _
  have hle : ∀ i, ∀ F : Finset ℝ, ↑F ⊆ {x ∈ Icc (0 : ℝ) 1 | f i x = t} →
      (F.card : ℝ≥0∞) ≤ g t := fun i F hF =>
    (hcount t htZ i F hF).trans (Finset.single_le_sum
      (f := fun i => ∑' k, (f i '' B i k).indicator (1 : ℝ → ℝ≥0∞) t) (fun _ _ => zero_le)
      (Finset.mem_univ i))
  have hfin : ∀ i, {x ∈ Icc (0 : ℝ) 1 | f i x = t}.Finite := fun i => by
    by_contra hinf
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (r := g t)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgt)
    obtain ⟨F, hF, rfl⟩ := Set.Infinite.exists_subset_card_eq hinf n
    exact (hle i F hF).not_gt hn
  refine ⟨t, ht, htZ₀, hfin, hreg t htZ, ?_⟩
  have htot : (∑ i, ({x ∈ Icc (0 : ℝ) 1 | f i x = t}.ncard : ℝ≥0∞)) ≤ g t :=
    Finset.sum_le_sum fun i _ => by
      rw [ncard_eq_toFinset_card _ (hfin i)]
      exact hcount t htZ i _ (by simp)
  rw [← le_div_iff₀ (sub_pos.2 hab)]
  refine (ENNReal.ofReal_le_ofReal_iff (div_nonneg hV0 (sub_pos.2 hab).le)).1 ((le_of_eq ?_).trans
    (htot.trans hgt))
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Nat.cast_nonneg _]
  simp

/-- Finitely many continuously differentiable functions have a level in a given interval which
all of them take only regularly in the unit interval, together at most their total variation
divided by the length of the interval times. -/
theorem exists_regular_level_ncard_le {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, (∀ i, {x ∈ Icc (0 : ℝ) 1 | f i x = t}.Finite) ∧
      (∀ i, ∀ x ∈ Icc (0 : ℝ) 1, f i x = t → deriv (f i) x ≠ 0) ∧
      (∑ i, {x ∈ Icc (0 : ℝ) 1 | f i x = t}.ncard : ℝ) * (b - a) ≤
        ∑ i, ∫ x in (0 : ℝ)..1, |deriv (f i) x| :=
  let ⟨t, ht, _, h⟩ := exists_regular_level_ncard_le_notMem hf hab (Z₀ := ∅) measure_empty
  ⟨t, ht, h⟩

end Canon
