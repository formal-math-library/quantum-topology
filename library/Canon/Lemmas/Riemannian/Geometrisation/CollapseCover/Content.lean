/-
Small content of finite covers by balls, and its slices by spheres.
-/
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Content of dimension `k`

A set has content at most `a` in dimension `k` if finitely many closed balls cover it whose radii
have powers `k` of sum at most `a`.  A set of small content in dimension `k + 1` meets some sphere
about any point, of radius in any given interval, in a set of small content in dimension `k`, and
content less than one in dimension zero is that of the empty set.

Route: the integral over the radius of the sum of the powers of the radii of the balls that meet
the sphere is at most twice the content (Eilenberg's inequality), so some sphere is below the mean;
in the presence of a measure with a density bound from below, Vitali's lemma gives the content.

## Main results

* `CollapseCover.HasContent.exists_sphere`: a sphere with small content.
* `CollapseCover.hasContent_of_measure`: content from measure.
-/

open Set Metric MeasureTheory

namespace CollapseCover

variable {X : Type*} [PseudoMetricSpace X]

/-- Finitely many closed balls cover `s` whose radii have `k`-th powers of sum at most `a`. -/
def HasContent (k : ℕ) (s : Set X) (a : ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → X) (ρ : Fin n → ℝ), (∀ i, 0 ≤ ρ i) ∧
    s ⊆ ⋃ i, closedBall (c i) (ρ i) ∧ ∑ i, ρ i ^ k ≤ a

variable {k : ℕ} {s t : Set X} {a b : ℝ}

theorem HasContent.mono (h : HasContent k s a) (hts : t ⊆ s) (hab : a ≤ b) :
    HasContent k t b := by
  obtain ⟨n, c, ρ, hρ, hs, hsum⟩ := h
  exact ⟨n, c, ρ, hρ, hts.trans hs, hsum.trans hab⟩

theorem hasContent_of_finset {ι : Type*} (J : Finset ι) (c : ι → X) (ρ : ι → ℝ)
    (hρ : ∀ i ∈ J, 0 ≤ ρ i) (hs : s ⊆ ⋃ i ∈ J, closedBall (c i) (ρ i))
    (ha : ∑ i ∈ J, ρ i ^ k ≤ a) : HasContent k s a := by
  let e := J.equivFin.symm
  refine ⟨J.card, fun i => c (e i), fun i => ρ (e i), fun i => hρ _ (e i).2, fun y hy => ?_, ?_⟩
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hs hy)
    refine mem_iUnion.2 ⟨e.symm ⟨i, hi⟩, ?_⟩
    simpa using hyi
  · rw [e.sum_comp fun i : J => ρ i ^ k]
    exact (J.sum_coe_sort fun i => ρ i ^ k).trans_le ha

theorem HasContent.biUnion {ι : Type*} (J : Finset ι) {s : ι → Set X} {a : ι → ℝ}
    (h : ∀ j ∈ J, HasContent k (s j) (a j)) :
    HasContent k (⋃ j ∈ J, s j) (∑ j ∈ J, a j) := by
  classical
  choose n c ρ hρ hs hsum using fun j : J => h j j.2
  refine hasContent_of_finset (Finset.univ : Finset (Σ j : J, Fin (n j)))
    (fun p => c p.1 p.2) (fun p => ρ p.1 p.2) (fun p _ => hρ p.1 p.2) (fun y hy => ?_) ?_
  · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs ⟨j, hj⟩ hyj)
    exact mem_iUnion₂.2 ⟨⟨⟨j, hj⟩, i⟩, Finset.mem_univ _, hi⟩
  · rw [Fintype.sum_sigma]
    exact (Finset.sum_le_sum fun j _ => hsum j).trans_eq (J.sum_coe_sort a)

theorem HasContent.eq_empty (h : HasContent 0 s a) (ha : a < 1) : s = ∅ := by
  obtain ⟨n, c, ρ, -, hs, hsum⟩ := h
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hsum
  obtain rfl : n = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hsum.trans_lt ha)
  simpa using hs

/-- **Eilenberg's inequality** for content: some sphere about a point with radius in `(u, u + r]`
meets a set in content at most `2 / r` times that of the set, one dimension less. -/
theorem HasContent.exists_sphere (h : HasContent (k + 1) s a) (x : X) (u : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∃ t ∈ Ioc u (u + r), HasContent k (s ∩ sphere x t) (2 * a / r) := by
  classical
  obtain ⟨n, c, ρ, hρ, hs, hsum⟩ := h
  let I : Fin n → Set ℝ := fun i => Icc (dist (c i) x - ρ i) (dist (c i) x + ρ i)
  let φ : ℝ → ℝ := fun t => ∑ i, (I i).indicator (fun _ => ρ i ^ k) t
  have hint : ∀ i, IntegrableOn ((I i).indicator fun _ => ρ i ^ k) (Ioc u (u + r)) :=
    fun i => (integrableOn_const (by simp)).indicator measurableSet_Icc
  obtain ⟨t, ht, hφt⟩ := exists_le_setAverage (μ := volume) (s := Ioc u (u + r))
    (by simp [hr]) (by simp) (f := φ) (integrable_finsetSum _ fun i _ => hint i)
  have hle : ∫ t in Ioc u (u + r), φ t ≤ 2 * a := by
    rw [integral_finsetSum _ fun i _ => hint i]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_)
      ((Finset.mul_sum _ _ (2 : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_left hsum zero_le_two))
    rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    calc volume.real (Ioc u (u + r) ∩ I i) * ρ i ^ k ≤ volume.real (I i) * ρ i ^ k :=
          mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right (by simp [I]))
            (pow_nonneg (hρ i) k)
      _ = 2 * ρ i ^ (k + 1) := by
          rw [measureReal_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith [hρ i]), pow_succ]
          ring
  refine ⟨t, ht, hasContent_of_finset (Finset.univ.filter fun i => t ∈ I i) c ρ
    (fun i _ => hρ i) (fun y hy => ?_) ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hy.1)
    refine mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hi⟩
    have h₁ : dist y x = t := hy.2
    have h₂ : dist y (c i) ≤ ρ i := hi
    refine ⟨?_, ?_⟩ <;>
      linarith [dist_triangle (c i) y x, dist_triangle y (c i) x, dist_comm y (c i)]
  · have hav : φ t ≤ 2 * a / r := hφt.trans (by
      rw [setAverage_eq, smul_eq_mul, measureReal_def, Real.volume_Ioc, add_sub_cancel_left,
        ENNReal.toReal_ofReal hr.le, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hle hr.le)
    refine le_of_eq_of_le ?_ hav
    simp only [φ, Finset.sum_filter, Set.indicator_apply]

/-- **Content from measure.**  If at each point of a compact set there are arbitrarily small balls
of measure at least `c ρ ^ k`, its content is at most `4 ^ k / c` times the measure of any set
containing the balls of radius `δ` about it. -/
theorem hasContent_of_measure [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {c δ : ℝ} (hc : 0 < c) (hs : IsCompact s)
    (hdens : ∀ y ∈ s, ∃ ρ ∈ Ioc 0 δ, c * ρ ^ k ≤ μ.real (closedBall y ρ))
    (hU : ∀ y ∈ s, closedBall y δ ⊆ t) : HasContent k s (4 ^ k * μ.real t / c) := by
  classical
  choose! ρ hρ hμ using hdens
  obtain ⟨F, hFs, hFfin, hsF⟩ := hs.elim_finite_subcover_image (b := s)
    (c := fun y => ball y (ρ y)) (fun y _ => isOpen_ball)
    fun y hy => mem_iUnion₂.2 ⟨y, hy, mem_ball_self (hρ y hy).1⟩
  obtain ⟨u, huF, hu, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall F
    id ρ δ (fun y hy => (hρ y (hFs hy)).2) 4 (by norm_num)
  have hufin := hFfin.subset huF
  refine hasContent_of_finset hufin.toFinset id (fun y => 4 * ρ y) (fun y hy => ?_)
    (fun z hz => ?_) ?_
  · linarith [(hρ y (hFs (huF (hufin.mem_toFinset.1 hy)))).1]
  · obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.1 (hsF hz)
    obtain ⟨b, hbu, hb⟩ := hcov y hyF
    exact mem_iUnion₂.2 ⟨b, hufin.mem_toFinset.2 hbu, hb (ball_subset_closedBall hzy)⟩
  · rw [le_div_iff₀ hc, Finset.sum_mul]
    calc ∑ y ∈ hufin.toFinset, (4 * ρ y) ^ k * c
        ≤ ∑ y ∈ hufin.toFinset, 4 ^ k * μ.real (closedBall y (ρ y)) :=
          Finset.sum_le_sum fun y hy => by
            rw [mul_pow, mul_assoc, mul_comm (ρ y ^ k)]
            exact mul_le_mul_of_nonneg_left (hμ y (hFs (huF (hufin.mem_toFinset.1 hy))))
              (by positivity)
      _ = 4 ^ k * μ.real (⋃ y ∈ hufin.toFinset, closedBall y (ρ y)) := by
          rw [← Finset.mul_sum, measureReal_biUnion_finset (f := fun y => closedBall y (ρ y))
            (fun y hy y' hy' hne =>
              hu (hufin.mem_toFinset.1 hy) (hufin.mem_toFinset.1 hy') hne)
            fun _ _ => isClosed_closedBall.measurableSet]
      _ ≤ 4 ^ k * μ.real t := by
          refine mul_le_mul_of_nonneg_left (measureReal_mono (iUnion₂_subset fun y hy => ?_))
            (by positivity)
          have hy' := hFs (huF (hufin.mem_toFinset.1 hy))
          exact (closedBall_subset_closedBall (hρ y hy').2).trans (hU y hy')

end CollapseCover
