/-
A continuous function which is the height in a two-sided collar.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# The height in a two-sided collar

The boundary of a closed set has a two-sided collar.  The height in the collar, cut off at `-1` and
`1`, is a continuous function on the whole space.

## Main result

* `exists_continuous_collarTime`
-/

open Filter Set Topology

/-- **The height in a two-sided collar** `c` of the boundary of `A`. -/
theorem exists_continuous_collarTime {X Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] {c : ℝ × Z → X} {A : Set X} (hA : IsClosed A)
    (hc : InjOn c (Ioo (-2) 2 ×ˢ univ))
    (hcn : ∀ p : ℝ × Z, p.1 ∈ Ioo (-2 : ℝ) 2 → map c (𝓝 p) = 𝓝 (c p))
    (hAc : frontier A ⊆ range fun u => c (0, u))
    (hcA : ∀ p : ℝ × Z, p.1 ∈ Ioo (-2 : ℝ) 2 → (c p ∈ A ↔ p.1 ≤ 0)) :
    ∃ τ : X → ℝ, Continuous τ ∧ (∀ p : ℝ × Z, p.1 ∈ Ioo (-1 : ℝ) 1 → τ (c p) = p.1) ∧
      (∀ x, |τ x| < 1 → ∃ u, x = c (τ x, u)) ∧ ∀ x, τ x ≤ 0 ↔ x ∈ A := by
  classical
  let D : Set (ℝ × Z) := Ioo (-2) 2 ×ˢ univ
  let τ (x : X) : ℝ := if h : x ∈ c '' D then max (-1) (min 1 h.choose.1) else
    if x ∈ A then -1 else 1
  have h1 {p : ℝ × Z} (hp : p.1 ∈ Ioo (-2 : ℝ) 2) : τ (c p) = max (-1) (min 1 p.1) := by
    have h : c p ∈ c '' D := mem_image_of_mem c ⟨hp, trivial⟩
    simp only [τ, dif_pos h, hc h.choose_spec.1 ⟨hp, trivial⟩ h.choose_spec.2]
  have h2 {x : X} (hx : x ∉ c '' D) : τ x = if x ∈ A then -1 else 1 := dif_neg hx
  have hM : IsClosed (c '' (Icc (-1) 1 ×ˢ univ)) := by
    refine ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn fun p hp => ?_).isClosed
    have h3 : ContinuousAt c p := (hcn p ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩).le
    exact h3.continuousWithinAt
  -- the function is constant away from the collar
  have h3 {x : X} (hx : x ∉ c '' (Icc (-1) 1 ×ˢ univ)) : τ x = if x ∈ A then -1 else 1 := by
    by_cases h : x ∈ c '' D
    · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
      have h4 : p.1 ∉ Icc (-1 : ℝ) 1 := fun h => hx (mem_image_of_mem c ⟨h, trivial⟩)
      simp only [h1 hp, hcA p hp]
      split_ifs with h5
      · exact max_eq_left ((min_le_right _ _).trans (not_lt.1 fun h6 => h4 ⟨h6.le, by linarith⟩))
      · rw [min_eq_left (not_lt.1 fun h6 => h4 ⟨by linarith, h6.le⟩)]
        norm_num
    · exact h2 h
  refine ⟨τ, continuous_iff_continuousAt.2 fun x => ?_, fun p hp => ?_, fun x hx => ?_,
    fun x => ?_⟩
  · by_cases h : x ∈ c '' D
    · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
      rw [ContinuousAt, ← hcn p hp, tendsto_map'_iff, h1 hp]
      have h4 : Continuous fun p : ℝ × Z => max (-1) (min 1 p.1) := by fun_prop
      refine (h4.tendsto p).congr' ?_
      filter_upwards [continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hp)] with p hp
      exact (h1 hp).symm
    · have h4 : x ∉ c '' (Icc (-1) 1 ×ˢ univ) := fun h4 => h (image_mono
        (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) subset_rfl) h4)
      have h5 : x ∉ frontier A := fun h5 => by
        obtain ⟨u, rfl⟩ := hAc h5
        exact h (mem_image_of_mem c ⟨⟨by norm_num, by norm_num⟩, trivial⟩)
      have h6 : ∀ᶠ y in 𝓝 x, y ∈ A ↔ x ∈ A := by
        by_cases hx : x ∈ A
        · have h6 : x ∈ interior A := by_contra fun h => h5 ⟨subset_closure hx, h⟩
          filter_upwards [mem_interior_iff_mem_nhds.1 h6] with y hy
          exact iff_of_true hy hx
        · filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy
          exact iff_of_false hy hx
      refine (continuousAt_const (y := τ x)).congr ?_
      filter_upwards [hM.isOpen_compl.mem_nhds h4, h6] with y hy h7
      rw [h3 hy, h3 h4, if_congr h7 rfl rfl]
  · rw [h1 ⟨by linarith [hp.1], by linarith [hp.2]⟩, min_eq_right hp.2.le, max_eq_right hp.1.le]
  · by_cases h : x ∈ c '' D
    · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
      rw [h1 hp] at hx ⊢
      have h4 : p.1 < 1 := not_le.1 fun h4 => by norm_num [min_eq_left h4] at hx
      have h5 : -1 < p.1 := not_le.1 fun h5 => by
        norm_num [max_eq_left ((min_le_right 1 p.1).trans h5)] at hx
      exact ⟨p.2, by rw [min_eq_right h4.le, max_eq_right h5.le]⟩
    · rw [h2 h] at hx
      split_ifs at hx <;> norm_num at hx
  · by_cases h : x ∈ c '' D
    · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
      rw [h1 hp, hcA p hp, max_le_iff, min_le_iff]
      norm_num
    · rw [h2 h]
      split_ifs with h4 <;> simp [h4]
