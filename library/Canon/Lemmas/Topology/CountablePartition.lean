import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.PartitionOfUnity

/-!
# Countable partitions of unity are numerable

A countable family of continuous functions `tᵢ ≥ 0` on a space, finitely many of them non-zero
at each point, of sum one, need not be locally finite. This file shows that the cover by the
sets `{tᵢ ≠ 0}` is nevertheless numerable: there is a locally finite partition of unity whose
functions have their supports in these sets.

The function `c = ∑ᵢ 2⁻ⁱ⁻¹ tᵢ` is continuous and positive, and at each point some `tᵢ` is at
least `c`. The functions `min 1 (max 0 (4 tᵢ / c - 2))` vanish where `tᵢ ≤ c / 2`, so that
their supports are locally finite and lie in the sets `{tᵢ ≠ 0}`, and each point has a
neighbourhood on which one of them is `1`.

## Main results

* `CountablePartition.exists_partitionOfUnity_isSubordinate`: the locally finite partition of
  unity subordinate to the sets `{tᵢ ≠ 0}`.
-/

open Set Function Topology

namespace CountablePartition

variable {X : Type*}

/-- The function `c = ∑ᵢ 2⁻ⁱ⁻¹ tᵢ` of a countable family of functions `tᵢ`. -/
noncomputable def scale (t : ℕ → X → ℝ) (x : X) : ℝ :=
  ∑' j : ℕ, 1 / 2 / 2 ^ j * t j x

variable {t : ℕ → X → ℝ}

theorem le_one (h0 : ∀ i x, 0 ≤ t i x) (hfin : ∀ x, (support fun i => t i x).Finite)
    (hsum : ∀ x, ∑ᶠ i, t i x = 1) (i : ℕ) (x : X) : t i x ≤ 1 :=
  (single_le_finsum i (hfin x) fun j => h0 j x).trans (hsum x).le

theorem summable_scale (h0 : ∀ i x, 0 ≤ t i x) (hfin : ∀ x, (support fun i => t i x).Finite)
    (hsum : ∀ x, ∑ᶠ i, t i x = 1) (x : X) : Summable fun j : ℕ => 1 / 2 / 2 ^ j * t j x :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (h0 j x))
    (fun j => mul_le_of_le_one_right (by positivity) (le_one h0 hfin hsum j x))
    (summable_geometric_two' 1)

theorem scale_pos (h0 : ∀ i x, 0 ≤ t i x) (hfin : ∀ x, (support fun i => t i x).Finite)
    (hsum : ∀ x, ∑ᶠ i, t i x = 1) (x : X) : 0 < scale t x := by
  have hex : ∃ i, t i x ≠ 0 := by
    by_contra h
    have h' : ∀ i, t i x = 0 := fun i => by_contra fun hi => h ⟨i, hi⟩
    have := hsum x
    simp [h'] at this
  obtain ⟨i, hi⟩ := hex
  exact (summable_scale h0 hfin hsum x).tsum_pos (fun j => mul_nonneg (by positivity) (h0 j x)) i
    (mul_pos (by positivity) (lt_of_le_of_ne (h0 i x) (Ne.symm hi)))

/-- At each point some function `tᵢ` is at least `c`. -/
theorem exists_scale_le (h0 : ∀ i x, 0 ≤ t i x) (hfin : ∀ x, (support fun i => t i x).Finite)
    (hsum : ∀ x, ∑ᶠ i, t i x = 1) (x : X) : ∃ i, scale t x ≤ t i x := by
  have hne : (hfin x).toFinset.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h' : ∀ i, t i x = 0 := fun i => by
      by_contra hi
      have : i ∈ (hfin x).toFinset := (hfin x).mem_toFinset.2 hi
      rw [h] at this
      exact absurd this (Finset.notMem_empty i)
    have := hsum x
    simp [h'] at this
  obtain ⟨i, -, hi⟩ := (hfin x).toFinset.exists_max_image (fun j => t j x) hne
  have hmax : ∀ j, t j x ≤ t i x := fun j => by
    by_cases hj : t j x = 0
    · rw [hj]; exact h0 i x
    · exact hi j ((hfin x).mem_toFinset.2 hj)
  refine ⟨i, ?_⟩
  have h1 : ∑' j : ℕ, 1 / 2 / 2 ^ j * t i x = t i x := by
    rw [(summable_geometric_two' 1).tsum_mul_right, tsum_geometric_two', one_mul]
  rw [← h1]
  exact (summable_scale h0 hfin hsum x).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (hmax j) (by positivity))
    ((summable_geometric_two' 1).mul_right _)

/-- The bump function `min 1 (max 0 (4 tᵢ / c - 2))` of a countable family of functions. -/
noncomputable def bump (t : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ :=
  min 1 (max 0 (4 * t i x / scale t x - 2))

/-- Where the bump function of `tᵢ` does not vanish, `tᵢ` is larger than `c / 2`. -/
theorem lt_of_bump_ne_zero (h0 : ∀ i x, 0 ≤ t i x) (hfin : ∀ x, (support fun i => t i x).Finite)
    (hsum : ∀ x, ∑ᶠ i, t i x = 1) {i : ℕ} {x : X} (h : bump t i x ≠ 0) :
    scale t x / 2 < t i x := by
  have hc := scale_pos h0 hfin hsum x
  by_contra hle
  rw [not_lt] at hle
  apply h
  have h1 : 4 * t i x / scale t x - 2 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hc]
    linarith
  rw [bump, max_eq_left h1]
  exact min_eq_right zero_le_one

variable [TopologicalSpace X]

theorem continuous_scale (ht : ∀ i, Continuous (t i)) (h0 : ∀ i x, 0 ≤ t i x)
    (hfin : ∀ x, (support fun i => t i x).Finite) (hsum : ∀ x, ∑ᶠ i, t i x = 1) :
    Continuous (scale t) := by
  refine continuous_tsum (fun j => continuous_const.mul (ht j)) (summable_geometric_two' 1)
    fun j x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (h0 j x))]
  exact mul_le_of_le_one_right (by positivity) (le_one h0 hfin hsum j x)

theorem continuous_bump (ht : ∀ i, Continuous (t i)) (h0 : ∀ i x, 0 ≤ t i x)
    (hfin : ∀ x, (support fun i => t i x).Finite) (hsum : ∀ x, ∑ᶠ i, t i x = 1) (i : ℕ) :
    Continuous (bump t i) :=
  continuous_const.min (continuous_const.max
    (((continuous_const.mul (ht i)).div (continuous_scale ht h0 hfin hsum)
      fun x => (scale_pos h0 hfin hsum x).ne').sub continuous_const))

/-- A countable family of continuous functions `tᵢ ≥ 0`, finitely many of them non-zero at each
point, of sum one, has a locally finite partition of unity subordinate to the sets
`{tᵢ ≠ 0}`: the cover by these sets is numerable. -/
theorem exists_partitionOfUnity_isSubordinate (ht : ∀ i, Continuous (t i))
    (h0 : ∀ i x, 0 ≤ t i x) (hfin : ∀ x, (support fun i => t i x).Finite)
    (hsum : ∀ x, ∑ᶠ i, t i x = 1) :
    ∃ ρ : PartitionOfUnity ℕ X univ, ρ.IsSubordinate fun i => {x | t i x ≠ 0} := by
  have hc := continuous_scale ht h0 hfin hsum
  have hpos := scale_pos h0 hfin hsum
  let f : BumpCovering ℕ X univ :=
    { toFun := fun i => ⟨bump t i, continuous_bump ht h0 hfin hsum i⟩
      locallyFinite' := by
        intro x
        obtain ⟨N, hN⟩ := (hfin x).bddAbove
        have hS : Continuous fun y => ∑ i ∈ Finset.range (N + 1), t i y :=
          continuous_finsetSum _ fun i _ => ht i
        have hSx : ∑ i ∈ Finset.range (N + 1), t i x = 1 := by
          rw [← hsum x, finsum_eq_sum_of_support_subset]
          intro i hi
          simp only [Finset.coe_range, mem_Iio]
          exact Nat.lt_succ_of_le (hN hi)
        refine ⟨{y | 1 - scale t x / 4 < ∑ i ∈ Finset.range (N + 1), t i y} ∩
          {y | scale t x / 2 < scale t y}, ?_, ?_⟩
        · refine IsOpen.mem_nhds ((isOpen_lt continuous_const hS).inter
            (isOpen_lt continuous_const hc)) ⟨?_, ?_⟩
          · show 1 - scale t x / 4 < ∑ i ∈ Finset.range (N + 1), t i x
            rw [hSx]
            linarith [hpos x]
          · show scale t x / 2 < scale t x
            linarith [hpos x]
        · refine (Finset.range (N + 1)).finite_toSet.subset ?_
          rintro j ⟨y, hy1, hy2, hy3⟩
          simp only [Finset.coe_range, mem_Iio]
          by_contra hj
          have hjN : j ∉ Finset.range (N + 1) := fun h => hj (Finset.mem_range.1 h)
          have h1 : t j y + ∑ i ∈ Finset.range (N + 1), t i y ≤ 1 := by
            have hs : ∑ᶠ i, t i y =
                ∑ i ∈ (hfin y).toFinset ∪ insert j (Finset.range (N + 1)), t i y :=
              finsum_eq_sum_of_support_subset _ fun i hi =>
                Finset.mem_coe.2 (Finset.mem_union_left _ ((hfin y).mem_toFinset.2 hi))
            have hle : ∑ i ∈ insert j (Finset.range (N + 1)), t i y ≤
                ∑ i ∈ (hfin y).toFinset ∪ insert j (Finset.range (N + 1)), t i y :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
                fun i _ _ => h0 i y
            rw [Finset.sum_insert hjN] at hle
            linarith [hsum y]
          have h2 := lt_of_bump_ne_zero h0 hfin hsum hy1
          have hy2' : 1 - scale t x / 4 < ∑ i ∈ Finset.range (N + 1), t i y := hy2
          have hy3' : scale t x / 2 < scale t y := hy3
          linarith
      nonneg' := fun i x => le_min zero_le_one (le_max_left _ _)
      le_one' := fun i x => min_le_left _ _
      eventuallyEq_one' := by
        intro x _
        obtain ⟨i, hi⟩ := exists_scale_le h0 hfin hsum x
        refine ⟨i, ?_⟩
        have hcont : Continuous fun y => 4 * t i y / scale t y - 2 :=
          ((continuous_const.mul (ht i)).div hc fun y => (hpos y).ne').sub continuous_const
        have hx : (1 : ℝ) < 4 * t i x / scale t x - 2 := by
          rw [lt_sub_iff_add_lt, lt_div_iff₀ (hpos x)]
          linarith [hpos x]
        filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hx] with y hy
        have hy' : (1 : ℝ) < 4 * t i y / scale t y - 2 := hy
        show min 1 (max 0 (4 * t i y / scale t y - 2)) = 1
        exact min_eq_left (hy'.le.trans (le_max_right _ _)) }
  refine ⟨f.toPartitionOfUnity, BumpCovering.IsSubordinate.toPartitionOfUnity fun i => ?_⟩
  have hclosed : IsClosed {x | scale t x / 2 ≤ t i x} :=
    isClosed_le (hc.div_const 2) (ht i)
  refine (closure_minimal ?_ hclosed).trans ?_
  · intro x hx
    exact (lt_of_bump_ne_zero h0 hfin hsum hx).le
  · intro x hx
    have hx' : scale t x / 2 ≤ t i x := hx
    have := hpos x
    exact fun h : t i x = 0 => by linarith

end CountablePartition
