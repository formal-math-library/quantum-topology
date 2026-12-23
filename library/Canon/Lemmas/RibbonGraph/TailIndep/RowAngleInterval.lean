/-
A smooth angle of a row of plane vectors without zeros on an interval.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RowInterp

/-!
# The angle of a row of plane vectors on an interval

* `RibbonGraphB.exists_contDiff_forall_mem_Icc`: a smooth map of the line into the interval
  `[a - η, b + η]` that is the identity on `[a, b]`.
* `RibbonGraphB.exists_pos_forall_ne_zero_of_Icc`: a continuous row of vectors without zeros on
  a closed interval has no zeros on a larger interval.
* `RibbonGraphB.exists_contDiff_rowAngle_of_Icc`: a smooth row of plane vectors without zeros
  on a closed interval has a smooth angle function on this interval.
-/

open Set
open scoped ContDiff

namespace RibbonGraphB

/-- A smooth map of the line into the interval `[a - η, b + η]` that is the identity on the
interval `[a, b]`. -/
theorem exists_contDiff_forall_mem_Icc {a b : ℝ} (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t ∈ Icc a b, φ t = t) ∧
      ∀ t, φ t ∈ Icc (a - η) (b + η) := by
  have hS : ContDiff ℝ ∞ fun t : ℝ => smoothStep b (b + η) t := contDiff_smoothStep _ _
  have hR : ContDiff ℝ ∞ fun t : ℝ => smoothStep (a - η) a t := contDiff_smoothStep _ _
  refine ⟨fun t => t * (smoothStep (a - η) a t - smoothStep b (b + η) t) +
    (b + η) * smoothStep b (b + η) t + (a - η) * (1 - smoothStep (a - η) a t),
    ((contDiff_id.mul (hR.sub hS)).add (contDiff_const.mul hS)).add
      (contDiff_const.mul (contDiff_const.sub hR)), fun t ht => ?_, fun t => ?_⟩
  · show t * (smoothStep (a - η) a t - smoothStep b (b + η) t) +
      (b + η) * smoothStep b (b + η) t + (a - η) * (1 - smoothStep (a - η) a t) = t
    rw [smoothStep_of_ge (by linarith) ht.1, smoothStep_of_le (by linarith) ht.2]
    ring
  · show t * (smoothStep (a - η) a t - smoothStep b (b + η) t) +
      (b + η) * smoothStep b (b + η) t + (a - η) * (1 - smoothStep (a - η) a t) ∈ _
    have hR0 := smoothStep_nonneg (a - η) a t
    have hR1 := smoothStep_le_one (a - η) a t
    have hS0 := smoothStep_nonneg b (b + η) t
    have hS1 := smoothStep_le_one b (b + η) t
    rcases le_or_gt t b with htb | htb
    · rw [smoothStep_of_le (by linarith) htb]
      rcases le_or_gt a t with hta | hta
      · rw [smoothStep_of_ge (by linarith) hta]
        constructor <;> linarith
      · rcases le_or_gt t (a - η) with h1 | h1
        · rw [smoothStep_of_le (by linarith) h1]
          constructor <;> linarith
        · constructor <;> nlinarith
    · rw [smoothStep_of_ge (by linarith) (by linarith : a ≤ t)]
      rcases le_or_gt (b + η) t with h1 | h1
      · rw [smoothStep_of_ge (by linarith) h1]
        constructor <;> linarith
      · constructor <;> nlinarith

/-- A continuous row of vectors without zeros on a closed interval has no zeros on a larger
closed interval. -/
theorem exists_pos_forall_ne_zero_of_Icc {w : ℝ → ℝ × ℝ} (hw : Continuous w) {a b : ℝ}
    (h0 : ∀ z ∈ Icc a b, w z ≠ 0) : ∃ η > 0, ∀ z ∈ Icc (a - η) (b + η), w z ≠ 0 := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc (a := a) (b := b)).exists_cthickening_subset_open
      (isOpen_ne_fun hw continuous_const) h0
    refine ⟨δ, hδ, fun z hz => hsub (Metric.mem_cthickening_of_dist_le z (max a (min z b)) δ _
      ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ ?_)⟩
    rw [Real.dist_eq, abs_le]
    rcases le_total z b with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total a z with h2 | h2
      · rw [max_eq_right h2]
        constructor <;> linarith
      · rw [max_eq_left h2]
        constructor <;> linarith [hz.1]
    · rw [min_eq_right h1, max_eq_right hab]
      constructor <;> linarith [hz.2]
  · exact ⟨(a - b) / 4, by linarith, fun z hz => absurd (hz.1.trans hz.2) (by linarith)⟩

/-- **The angle of a row on an interval.** A smooth row of plane vectors without zeros on a
closed interval has a smooth angle function on this interval: the vector at a point `z` of the
interval has the direction `(cos (θ z), sin (θ z))`. -/
theorem exists_contDiff_rowAngle_of_Icc {w : ℝ → ℝ × ℝ} (hw : ContDiff ℝ ∞ w) {a b : ℝ}
    (hab : a ≤ b) (h0 : ∀ z ∈ Icc a b, w z ≠ 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ z ∈ Icc a b,
      w z = (rowLength w z * Real.cos (θ z), rowLength w z * Real.sin (θ z)) := by
  obtain ⟨η, hη, hne⟩ := exists_pos_forall_ne_zero_of_Icc hw.continuous h0
  obtain ⟨φ, hφ, hφid, hφr⟩ := exists_contDiff_forall_mem_Icc hab hη
  obtain ⟨θ, hθ, hθw⟩ := exists_contDiff_isRowAngle (w := fun t => w (φ t)) (hw.comp hφ)
    fun t => hne _ (hφr t)
  refine ⟨θ, hθ, fun z hz => ?_⟩
  have h := hθw z
  simp only [rowLength, hφid z hz] at h
  exact h

end RibbonGraphB
