/-
Two closed subsets of the plane that form an excisive couple.
-/
import Canon.Lemmas.RelativeCohomology.StepClass
import Canon.Lemmas.SingularHomology.ExcisiveNeighbourhood

/-!
# A closed excisive couple in the plane

The closed subsets `{|x| ≥ 1}` and `{|y| ≥ 1}` of the plane cover the complement of the open square
`(-1, 1) × (-1, 1)`.  Neither is open in their union, and they form an excisive couple: moving both
coordinates away from `0` pushes the neighbourhood `{|x| > 1 / 2}` of the first subset into it, and
likewise for the second.

## Main results

* `AlgebraicTopology.isExcisiveCouple_closedBands`: the two subsets form an excisive couple.
* `AlgebraicTopology.not_isOpen_preimage_closedBand`: the first one is not open in their union.
* `AlgebraicTopology.singularChainBoundary_squareChain_closedBands`: the boundary of the square with
  vertices `(±1, ±1)` is the sum of a chain of the first subset and a chain of the second.
-/

noncomputable section

namespace AlgebraicTopology

/-- The displacement that moves the real numbers of absolute value between `1 / 2` and `1` to
`1` or `-1` and is zero where the absolute value is at least `1`. -/
def outwardShift (x : ℝ) : ℝ :=
  max (min x (1 - x)) 0 - max (min (-x) (1 + x)) 0

theorem continuous_outwardShift : Continuous outwardShift := by
  unfold outwardShift
  fun_prop

theorem outwardShift_eq_zero {x : ℝ} (h : 1 ≤ |x|) : outwardShift x = 0 := by
  rcases le_abs.1 h with h | h
  · rw [outwardShift, max_eq_right ((min_le_right _ _).trans (by linarith)),
      max_eq_right ((min_le_left _ _).trans (by linarith)), sub_zero]
  · rw [outwardShift, max_eq_right ((min_le_left _ _).trans (by linarith)),
      max_eq_right ((min_le_right _ _).trans (by linarith)), sub_zero]

theorem one_le_abs_add_outwardShift {x : ℝ} (h : 1 / 2 < |x|) : 1 ≤ |x + outwardShift x| := by
  rcases le_or_gt 1 |x| with h1 | h1
  · rw [outwardShift_eq_zero h1, add_zero]
    exact h1
  · obtain ⟨h2, h3⟩ := abs_lt.1 h1
    rcases lt_abs.1 h with h | h
    · rw [outwardShift, min_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right ((min_le_left _ _).trans (by linarith))]
      rw [show x + (1 - x - 0) = 1 by ring, abs_one]
    · rw [outwardShift, max_eq_right ((min_le_left _ _).trans (by linarith)),
        min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [show x + (0 - (1 + x)) = -1 by ring, abs_neg, abs_one]

/-- The points of the plane whose first coordinate has absolute value at least `1`. -/
def closedBandFst : Set (ℝ × ℝ) := {p | 1 ≤ |p.1|}

/-- The points of the plane whose second coordinate has absolute value at least `1`. -/
def closedBandSnd : Set (ℝ × ℝ) := {p | 1 ≤ |p.2|}

/-- The first coordinate has no zero on the first subset. -/
theorem fst_ne_zero_of_mem_closedBandFst : ∀ p ∈ closedBandFst, p.1 ≠ 0 := fun p hp h => by
  have h1 : 1 ≤ |p.1| := hp
  rw [h, abs_zero] at h1
  linarith

/-- The second coordinate has no zero on the second subset. -/
theorem snd_ne_zero_of_mem_closedBandSnd : ∀ p ∈ closedBandSnd, p.2 ≠ 0 := fun p hp h => by
  have h1 : 1 ≤ |p.2| := hp
  rw [h, abs_zero] at h1
  linarith

/-- The displacement, in both coordinates, for the time `t`. -/
def outwardMap (t : unitInterval) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t * outwardShift p.1, p.2 + t * outwardShift p.2)

theorem outwardMap_mem_fst {p : ℝ × ℝ} (hp : p ∈ closedBandFst) (t : unitInterval) :
    outwardMap t p ∈ closedBandFst := by
  change 1 ≤ |p.1 + t * outwardShift p.1|
  rw [outwardShift_eq_zero hp, mul_zero, add_zero]
  exact hp

theorem outwardMap_mem_snd {p : ℝ × ℝ} (hp : p ∈ closedBandSnd) (t : unitInterval) :
    outwardMap t p ∈ closedBandSnd := by
  change 1 ≤ |p.2 + t * outwardShift p.2|
  rw [outwardShift_eq_zero hp, mul_zero, add_zero]
  exact hp

/-- The closed subsets `{|x| ≥ 1}` and `{|y| ≥ 1}` of the plane form an excisive couple. -/
theorem isExcisiveCouple_closedBands : TopCat.IsExcisiveCouple closedBandFst closedBandSnd := by
  have hU : IsOpen {p : ↥(closedBandFst ∪ closedBandSnd) | 1 / 2 < |(p : ℝ × ℝ).1|} :=
    isOpen_lt continuous_const (by fun_prop)
  have hV : IsOpen {p : ↥(closedBandFst ∪ closedBandSnd) | 1 / 2 < |(p : ℝ × ℝ).2|} :=
    isOpen_lt continuous_const (by fun_prop)
  have hSU : (Subtype.val ⁻¹' closedBandFst : Set ↥(closedBandFst ∪ closedBandSnd)) ⊆
      {p | 1 / 2 < |(p : ℝ × ℝ).1|} := fun p (hp : 1 ≤ |(p : ℝ × ℝ).1|) =>
    lt_of_lt_of_le (by norm_num) hp
  have hTV : (Subtype.val ⁻¹' closedBandSnd : Set ↥(closedBandFst ∪ closedBandSnd)) ⊆
      {p | 1 / 2 < |(p : ℝ × ℝ).2|} := fun p (hp : 1 ≤ |(p : ℝ × ℝ).2|) =>
    lt_of_lt_of_le (by norm_num) hp
  refine isExcisiveCouple_of_homotopy
    (⟨fun q => ⟨outwardMap q.1 q.2, q.2.2.elim (fun h => Or.inl (outwardMap_mem_fst h q.1))
      fun h => Or.inr (outwardMap_mem_snd h q.1)⟩, ?_⟩ :
      C(unitInterval × ↥(closedBandFst ∪ closedBandSnd), ↥(closedBandFst ∪ closedBandSnd)))
    (fun x => Subtype.ext ?_) (fun x hx t => outwardMap_mem_fst hx t)
    (fun x hx t => outwardMap_mem_snd hx t) ?_ hSU hTV (fun x hx => ?_) (fun x hx => ?_)
  · have h1 := continuous_outwardShift
    refine Continuous.subtype_mk ?_ _
    unfold outwardMap
    fun_prop
  · change ((x : ℝ × ℝ).1 + 0 * _, (x : ℝ × ℝ).2 + 0 * _) = (x : ℝ × ℝ)
    rw [zero_mul, zero_mul, add_zero, add_zero]
  · rw [hU.interior_eq, hV.interior_eq]
    exact Set.eq_univ_of_forall fun x => x.2.elim (fun h => Or.inl (hSU h)) fun h => Or.inr (hTV h)
  · change 1 ≤ |(x : ℝ × ℝ).1 + 1 * outwardShift (x : ℝ × ℝ).1|
    rw [one_mul]
    exact one_le_abs_add_outwardShift hx
  · change 1 ≤ |(x : ℝ × ℝ).2 + 1 * outwardShift (x : ℝ × ℝ).2|
    rw [one_mul]
    exact one_le_abs_add_outwardShift hx

/-- The subset `{|x| ≥ 1}` is not open in its union with `{|y| ≥ 1}`. -/
theorem not_isOpen_preimage_closedBand :
    ¬ IsOpen (Subtype.val ⁻¹' closedBandFst : Set ↥(closedBandFst ∪ closedBandSnd)) := by
  intro h
  let g : ℝ → ↥(closedBandFst ∪ closedBandSnd) := fun s =>
    ⟨(s, 1), Or.inr (by change 1 ≤ |(1 : ℝ)|; rw [abs_one])⟩
  have hg : Continuous g := by fun_prop
  have h1 : IsOpen {s : ℝ | 1 ≤ |s|} := h.preimage hg
  have h2 : IsClosed {s : ℝ | 1 ≤ |s|} := isClosed_le continuous_const continuous_abs
  rcases isClopen_iff.1 ⟨h2, h1⟩ with h3 | h3
  · exact (Set.eq_empty_iff_forall_notMem.1 h3 1) (by simp)
  · have h4 : (0 : ℝ) ∈ {s : ℝ | 1 ≤ |s|} := h3 ▸ Set.mem_univ _
    norm_num at h4

/-- The boundary of the square with vertices `(±1, ±1)` is the sum of a chain in `{|x| ≥ 1}` and a
chain in `{|y| ≥ 1}`. -/
theorem singularChainBoundary_squareChain_closedBands :
    singularChainBoundary (ℝ × ℝ) (1 + 1) (squareChain (ContinuousMap.id (ℝ × ℝ))) ∈
      singularChainsIn (ℝ × ℝ) closedBandFst (1 + 1 - 1) ⊔
        singularChainsIn (ℝ × ℝ) closedBandSnd (1 + 1 - 1) := by
  have h1 : Finsupp.single (SingularSimplex.seg (ContinuousMap.id (ℝ × ℝ)) (1, -1) (1, 1)) (1 : ℤ) ∈
      singularChainsIn (ℝ × ℝ) closedBandFst 1 :=
    single_seg_mem_singularChainsIn _ fun t => by simp [closedBandFst]
  have h2 : Finsupp.single (SingularSimplex.seg (ContinuousMap.id (ℝ × ℝ)) (-1, -1) (-1, 1))
      (1 : ℤ) ∈ singularChainsIn (ℝ × ℝ) closedBandFst 1 :=
    single_seg_mem_singularChainsIn _ fun t => by
      change 1 ≤ |(1 - t) * (-1) + t * (-1)|
      rw [show (1 - t) * (-1) + t * (-1) = -1 by ring, abs_neg, abs_one]
  have h3 : Finsupp.single (SingularSimplex.seg (ContinuousMap.id (ℝ × ℝ)) (-1, -1) (1, -1))
      (1 : ℤ) ∈ singularChainsIn (ℝ × ℝ) closedBandSnd 1 :=
    single_seg_mem_singularChainsIn _ fun t => by
      change 1 ≤ |(1 - t) * (-1) + t * (-1)|
      rw [show (1 - t) * (-1) + t * (-1) = -1 by ring, abs_neg, abs_one]
  have h4 : Finsupp.single (SingularSimplex.seg (ContinuousMap.id (ℝ × ℝ)) (-1, 1) (1, 1)) (1 : ℤ) ∈
      singularChainsIn (ℝ × ℝ) closedBandSnd 1 :=
    single_seg_mem_singularChainsIn _ fun t => by simp [closedBandSnd]
  have h : singularChainBoundary (ℝ × ℝ) (1 + 1) (squareChain (ContinuousMap.id (ℝ × ℝ))) =
      (Finsupp.single (SingularSimplex.seg (ContinuousMap.id (ℝ × ℝ)) (1, -1) (1, 1)) 1 -
          Finsupp.single (SingularSimplex.seg (ContinuousMap.id (ℝ × ℝ)) (-1, -1) (-1, 1)) 1) +
        (Finsupp.single (SingularSimplex.seg (ContinuousMap.id (ℝ × ℝ)) (-1, -1) (1, -1)) 1 -
          Finsupp.single (SingularSimplex.seg (ContinuousMap.id (ℝ × ℝ)) (-1, 1) (1, 1)) 1) := by
    rw [squareChain, map_sub, singularChainBoundary_single_tri, singularChainBoundary_single_tri]
    abel
  rw [h]
  exact Submodule.add_mem_sup (Submodule.sub_mem _ h1 h2) (Submodule.sub_mem _ h3 h4)

end AlgebraicTopology
