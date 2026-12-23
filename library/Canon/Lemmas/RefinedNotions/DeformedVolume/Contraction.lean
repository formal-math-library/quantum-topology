/-
Volumes under locally contracting relations.
-/
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Volumes under locally contracting relations

A relation that does not increase small distances does not increase the three-dimensional volume.

## Main results

* `RefinedNotions.measure_le_of_contracting`.
-/

open Set Metric MeasureTheory Topology
open scoped ENNReal NNReal

noncomputable section

namespace RefinedNotions

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A contracting relation does not increase the volume. -/
theorem measure_le_of_dist_le {A B : Set Y} {G : Y → Y → Prop}
    (hsurj : ∀ w ∈ B, ∃ y ∈ A, G y w)
    (hG : ∀ y ∈ A, ∀ y' ∈ A, ∀ w w', G y w → G y' w' → dist w w' ≤ dist y y') :
    (μHE[3] : Measure Y) B ≤ (μHE[3] : Measure Y) A := by
  classical
  set f : Y → Y := fun y => if hy : ∃ w, G y w then hy.choose else y
  have hf : ∀ {y w}, G y w → G y (f y) := fun {y w} hw => by
    have hy : ∃ w, G y w := ⟨w, hw⟩
    simp only [f, dif_pos hy]
    exact hy.choose_spec
  set A' := {y ∈ A | ∃ w, G y w}
  have hsub : B ⊆ f '' A' := fun w hw => by
    obtain ⟨y, hy, hyw⟩ := hsurj w hw
    refine ⟨y, ⟨hy, w, hyw⟩, dist_le_zero.1 ?_⟩
    exact (hG y hy y hy _ _ (hf hyw) hyw).trans_eq (dist_self y)
  have hlip : LipschitzOnWith 1 f A' := LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => by
    obtain ⟨hyA, w, hw⟩ := hy
    obtain ⟨hyA', w', hw'⟩ := hy'
    rw [NNReal.coe_one, one_mul]
    exact hG y hyA y' hyA' _ _ (hf hw) (hf hw')
  have h := hlip.hausdorffMeasure_image_le (d := ((3 : ℕ) : ℝ)) (by positivity)
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h
  have h' := (measure_mono hsub).trans (h.trans (measure_mono fun y hy => hy.1))
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply]
  gcongr

/-- **A locally contracting relation does not increase the volume.** -/
theorem measure_le_of_contracting [SecondCountableTopology Y] {A B : Set Y} {G : Y → Y → Prop}
    (hsurj : ∀ w ∈ B, ∃ y ∈ A, G y w)
    (hG : ∀ y ∈ A, ∃ ε > 0, ∀ y' ∈ A ∩ ball y ε, ∀ y'' ∈ A ∩ ball y ε, ∀ w w', G y' w → G y'' w' →
      dist w w' ≤ dist y' y'') :
    (μHE[3] : Measure Y) B ≤ (μHE[3] : Measure Y) A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · rw [subset_empty_iff.1 fun w hw => (hsurj w hw).elim fun y hy => hy.1]
  choose! ε hε hd using hG
  obtain ⟨t, htA, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := A)
    (f := fun y => ball y (ε y)) fun y hy => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y (hε y hy))
  obtain ⟨x₀, hx₀, -⟩ := mem_iUnion₂.1 (hcov hy₀)
  obtain ⟨u, rfl⟩ := ht.exists_eq_range ⟨x₀, hx₀⟩
  set P := disjointed fun n => ball (u n) (ε (u n))
  have hP : ∀ n, MeasurableSet (P n) := MeasurableSet.disjointed fun n => measurableSet_ball
  have hsub : B ⊆ ⋃ n, {w | ∃ y ∈ A ∩ P n, G y w} := fun w hw => by
    obtain ⟨y, hy, hyw⟩ := hsurj w hw
    have h1 : y ∈ ⋃ n, P n := by
      rw [iUnion_disjointed]
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := mem_iUnion₂.1 (hcov hy)
      exact mem_iUnion.2 ⟨n, hn⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨n, y, ⟨hy, hn⟩, hyw⟩
  calc (μHE[3] : Measure Y) B ≤ ∑' n, μHE[3] {w | ∃ y ∈ A ∩ P n, G y w} :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' n, μHE[3] (P n ∩ A) := ENNReal.tsum_le_tsum fun n => by
        have hn : P n ⊆ ball (u n) (ε (u n)) := disjointed_subset _ n
        rw [inter_comm (P n)]
        exact measure_le_of_dist_le (fun w hw => hw) fun y hy y' hy' w w' hw hw' =>
          hd _ (htA (mem_range_self n)) y ⟨hy.1, hn hy.2⟩ y' ⟨hy'.1, hn hy'.2⟩ w w' hw hw'
    _ = (μHE[3] : Measure Y).restrict A (⋃ n, P n) := by
        rw [measure_iUnion (disjoint_disjointed _) hP]
        exact tsum_congr fun n => (Measure.restrict_apply (hP n)).symm
    _ ≤ μHE[3] A := (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)

end RefinedNotions
