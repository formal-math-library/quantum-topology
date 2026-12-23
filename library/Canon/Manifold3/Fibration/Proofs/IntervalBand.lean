/-
The band over an interval above a regular value.
-/
import Canon.Manifold3.Fibration.Proofs.RootCurve
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The band over an interval above a regular value

An interval of the axis on which a function of two variables is at least a regular value, with
equality at the ends only, is thickened to a band between two curves of the level.

## Main result

* `Real.exists_intervalBand`
-/

open Set Filter
open scoped Topology

namespace Real

/-- An interval of the axis between two crossings of a level, above it inside, extends to a band
between two curves of the level, and near the interval nothing else is above the level. -/
theorem exists_intervalBand {F : ℝ × ℝ → ℝ} (hFc : Continuous F) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hF : ContDiffOn ℝ 1 F V) {u v s : ℝ} (huV : (u, 0) ∈ V) (hvV : (v, 0) ∈ V) (huv : u < v)
    (hu : F (u, 0) = s) (hv : F (v, 0) = s) (hdu : 0 < deriv (fun t => F (t, 0)) u)
    (hdv : deriv (fun t => F (t, 0)) v < 0) (hmid : ∀ t ∈ Ioo u v, s < F (t, 0)) :
    ∃ (δ η : ℝ) (a b : ℝ → ℝ), 0 < δ ∧ 0 < η ∧
      ContinuousOn a (Icc (-η) η) ∧ ContinuousOn b (Icc (-η) η) ∧ a 0 = u ∧ b 0 = v ∧
      ∀ y ∈ Icc (-η) η, a y < b y ∧ u - δ < a y ∧ b y < v + δ ∧ F (a y, y) = s ∧
        F (b y, y) = s ∧ (∀ t ∈ Ioo (a y) (b y), s < F (t, y)) ∧
        ∀ t ∈ Ioo (u - δ) (v + δ), s ≤ F (t, y) → t ∈ Icc (a y) (b y) := by
  obtain ⟨δu, hδu, hru⟩ := exists_rootCurve hV hF huV hu hdu
  let N : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2)
  have hN : ContDiff ℝ 1 N := contDiff_fst.neg.prodMk contDiff_snd
  obtain ⟨δv, hδv, hrv⟩ := exists_rootCurve (F := F ∘ N) (u := -v) (s := s)
    (hV.preimage hN.continuous) (hF.comp hN.contDiffOn fun p hp => hp)
    (show (- -v, (0 : ℝ)) ∈ V by rwa [neg_neg])
    (show F (- -v, 0) = s by rwa [neg_neg])
    (show 0 < deriv (fun t => F (-t, 0)) (-v) by
      rw [deriv_comp_neg (f := fun t => F (t, 0)), neg_neg]
      linarith)
  set δ := min (min δu δv) ((v - u) / 3)
  have hδ : 0 < δ := lt_min (lt_min hδu hδv) (by linarith)
  have hδ3 : 3 * δ ≤ v - u := by linarith [min_le_right (min δu δv) ((v - u) / 3)]
  obtain ⟨η₁, hη₁, a, hac, ha0, ha⟩ := hru δ hδ ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨η₂, hη₂, b, hbc, hb0, hb⟩ := hrv δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  have hmidV : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ t ∈ Icc (u + δ) (v - δ), s < F (t, y) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      ((hFc.comp continuous_swap).tendsto (0, t)).eventually
        (lt_mem_nhds (hmid t ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  obtain ⟨η₃, hη₃, hη⟩ := Metric.eventually_nhds_iff.1 hmidV
  set η := min (min η₁ η₂) (η₃ / 2)
  have hsub1 : Icc (-η) η ⊆ Icc (-η₁) η₁ := Icc_subset_Icc
    (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
    ((min_le_left _ _).trans (min_le_left _ _))
  have hsub2 : Icc (-η) η ⊆ Icc (-η₂) η₂ := Icc_subset_Icc
    (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _)))
    ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨δ, η, a, fun y => -b y, hδ, lt_min (lt_min hη₁ hη₂) (by linarith), hac.mono hsub1,
    (hbc.mono hsub2).neg, ha0, by simp [hb0], fun y hy => ?_⟩
  obtain ⟨hay, hFa, hma⟩ := ha y (hsub1 hy)
  obtain ⟨hby, hFb, hmb⟩ := hb y (hsub2 hy)
  have hmy : ∀ t ∈ Icc (u + δ) (v - δ), s < F (t, y) := hη (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.2 hy) (by linarith [min_le_right (min η₁ η₂) (η₃ / 2)]))
  have hFb' : F (-b y, y) = s := hFb
  refine ⟨by linarith [hay.2, hby.2], hay.1, by linarith [hby.1], hFa, hFb',
    fun t ht => ?_, fun t ht hts => ?_⟩
  · rcases le_or_gt t (u + δ) with h | h
    · exact hFa.symm.trans_lt (hma (Ioo_subset_Icc_self hay) ⟨by linarith [hay.1, ht.1], h⟩ ht.1)
    rcases le_or_gt (v - δ) t with h' | h'
    · have h2 := hmb (Ioo_subset_Icc_self hby) (b := -t)
        ⟨by linarith [hby.1, ht.2], by linarith⟩ (by linarith [ht.2])
      simp only [Function.comp_apply, N, neg_neg] at h2
      linarith
    · exact hmy t ⟨h.le, h'.le⟩
  · refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · have h2 : F (t, y) < F (a y, y) := hma ⟨ht.1.le, by linarith [hay.2]⟩
        (Ioo_subset_Icc_self hay) h
      linarith
    · have h2 : F (- -t, y) < F (-b y, y) := hmb (a := -t) ⟨by linarith [ht.2], by linarith [hby.2]⟩
        (Ioo_subset_Icc_self hby) (by linarith)
      rw [neg_neg] at h2
      linarith

end Real
