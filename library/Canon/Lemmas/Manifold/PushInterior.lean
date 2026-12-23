/-
Pushing compact sets off the boundary of a manifold.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Pushing compact sets off the boundary

A compact set in a manifold with boundary or corners is pushed into the interior by a map that
moves only points of a given open set, inside that set.  A push at one boundary point moves the
points of a chart towards an interior point of the convex range of the model; finitely many of
them suffice.

## Main results

* `ModelWithCorners.exists_push_interior`: the push off the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Filter

noncomputable section

namespace ModelWithCorners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]

/-- Near one point of the boundary a compactly supported map pushes into the interior, moving
only points of a given open set, inside that set. -/
theorem exists_push_interior_at {U : Set M} (hU : IsOpen U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ (P : M → M) (V : Set M), IsOpen V ∧ x₀ ∈ V ∧ Continuous P ∧
      (∀ x, P x = x ∨ x ∈ U ∧ P x ∈ U) ∧
      (∀ x, P x = x ∨ J.IsInteriorPoint (P x)) ∧ ∀ x ∈ V, J.IsInteriorPoint (P x) := by
  classical
  set φ := extChartAt J x₀ with hφ
  set y₀ := φ x₀
  have hnear : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝[range J] y₀ := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x₀) (nhdsWithin_le_nhds ?_)
    refine (continuousAt_extChartAt_symm x₀).preimage_mem_nhds (hU.mem_nhds ?_)
    rwa [φ.left_inv (mem_extChartAt_source x₀)]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  obtain ⟨q, hq, hqd⟩ : ∃ q ∈ interior (range J), dist y₀ q < r :=
    Metric.mem_closure_iff.1 (J.range_subset_closure_interior
      (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀))) r hr
  -- the amount of the push and the point pushed to
  set χ : E → ℝ := fun y => max 0 (1 - dist y y₀ / (r / 2))
  have hχc : Continuous χ := by fun_prop
  have hχ0 : ∀ y, 0 ≤ χ y := fun y => le_max_left _ _
  have hχ1 : ∀ y, χ y ≤ 1 := fun y =>
    max_le zero_le_one (sub_le_self 1 (div_nonneg dist_nonneg (by linarith)))
  have hχsupp : ∀ y, y ∉ closedBall y₀ (r / 2) → χ y = 0 := fun y hy => by
    refine max_eq_left (sub_nonpos.2 ?_)
    rw [one_le_div (by linarith)]
    exact (not_le.1 hy).le
  set m : E → E := fun y => (1 - χ y) • y + χ y • q
  have hmc : Continuous m := by fun_prop
  have hm : ∀ y ∈ range J, 0 < χ y →
      m y ∈ interior (range J) ∧ m y ∈ φ.target ∧ φ.symm (m y) ∈ U := fun y hy hpos => by
    have hyb : y ∈ ball y₀ r := by
      by_contra h
      refine hpos.ne' (hχsupp y fun h' => h (mem_ball.2 ?_))
      linarith [mem_closedBall.1 h']
    have h1 : m y ∈ interior (range J) := by
      show (1 - χ y) • y + χ y • q ∈ _
      rw [add_comm]
      exact J.convex_range.combo_interior_self_mem_interior hq hy hpos
        (by linarith [hχ1 y]) (by ring)
    have h2 : m y ∈ ball y₀ r := (convex_ball y₀ r) hyb (mem_ball'.2 hqd)
      (by linarith [hχ1 y]) (hχ0 y) (by ring)
    exact ⟨h1, (hball ⟨h2, interior_subset h1⟩).1, (hball ⟨h2, interior_subset h1⟩).2⟩
  have hmt : ∀ y ∈ φ.target, m y ∈ φ.target := fun y hy => by
    rcases (hχ0 y).eq_or_lt with h | h
    · rwa [show m y = y by simp [m, ← h]]
    · exact (hm y (extChartAt_target_subset_range x₀ hy) h).2.1
  set P : M → M := fun x => if x ∈ φ.source then φ.symm (m (φ x)) else x
  -- where the push does something
  have hmove : ∀ x, P x ≠ x → x ∈ φ.source ∧ 0 < χ (φ x) := fun x hx => by
    by_cases hxs : x ∈ φ.source
    · refine ⟨hxs, (hχ0 _).lt_of_ne fun h => hx ?_⟩
      simp only [P, if_pos hxs, m, ← h, sub_zero, one_smul, zero_smul, add_zero]
      exact φ.left_inv hxs
    · exact absurd (if_neg hxs) hx
  have hint : ∀ x ∈ φ.source, 0 < χ (φ x) → J.IsInteriorPoint (P x) ∧ P x ∈ U :=
    fun x hxs hpos => by
    obtain ⟨h1, h2, h3⟩ := hm _ (extChartAt_target_subset_range x₀ (φ.map_source hxs)) hpos
    simp only [P, if_pos hxs]
    refine ⟨?_, h3⟩
    have hsrc : φ.symm (m (φ x)) ∈ (chartAt H x₀).source := by
      rw [← extChartAt_source (I := J)]
      exact φ.map_target h2
    rw [J.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hsrc]
    show φ (φ.symm (m (φ x))) ∈ interior φ.target
    rw [φ.right_inv h2]
    have hJ : J (J.symm (m (φ x))) = m (φ x) := J.right_inv (interior_subset h1)
    have h4 : J.symm (m (φ x)) ∈ (chartAt H x₀).target := by
      have := h2
      simp only [hφ, extChartAt, OpenPartialHomeomorph.extend_target] at this
      exact this.1
    rw [← hJ]
    exact (chartAt H x₀).mem_interior_extend_target (I := J) h4 (hJ.symm ▸ h1)
  have hU' : ∀ x ∈ φ.source, 0 < χ (φ x) → x ∈ U := fun x hxs hpos => by
    have hb : φ x ∈ ball y₀ r := by
      by_contra h
      refine hpos.ne' (hχsupp _ fun h' => h (mem_ball.2 ?_))
      linarith [mem_closedBall.1 h']
    have := (hball ⟨hb, extChartAt_target_subset_range x₀ (φ.map_source hxs)⟩).2
    rwa [mem_preimage, φ.left_inv hxs] at this
  set C : Set M := φ.symm '' (closedBall y₀ (r / 2) ∩ range J)
  have hCsub : closedBall y₀ (r / 2) ∩ range J ⊆ φ.target := fun y hy =>
    (hball ⟨closedBall_subset_ball (by linarith) hy.1, hy.2⟩).1
  have hC : IsClosed C :=
    (((isCompact_closedBall y₀ (r / 2)).inter_right J.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hCsub)).isClosed
  refine ⟨P, φ.source ∩ φ ⁻¹' ball y₀ (r / 2), isOpen_extChartAt_preimage' (I := J) x₀ isOpen_ball,
    ⟨mem_extChartAt_source x₀, mem_ball_self (by linarith)⟩, ?_, fun x => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ φ.source
    · have ho : IsOpen φ.source := isOpen_extChartAt_source x₀
      have h : ContinuousOn P φ.source :=
        ((continuousOn_extChartAt_symm x₀).comp
          (hmc.comp_continuousOn (continuousOn_extChartAt x₀))
          fun y hy => hmt _ (φ.map_source hy)).congr fun y hy => if_pos hy
      exact h.continuousAt (ho.mem_nhds hx)
    · have hxC : x ∉ C := by
        rintro ⟨y, hy, rfl⟩
        exact hx (φ.map_target (hCsub hy))
      refine continuousAt_id.congr (eventually_of_mem (hC.isOpen_compl.mem_nhds hxC) fun y hy => ?_)
      by_contra h
      obtain ⟨hys, hpos⟩ := hmove y (Ne.symm h)
      refine hy ⟨φ y, ⟨?_, extChartAt_target_subset_range x₀ (φ.map_source hys)⟩, φ.left_inv hys⟩
      by_contra h'
      exact hpos.ne' (hχsupp _ h')
  · by_cases h : P x = x
    · exact .inl h
    · obtain ⟨h1, h2⟩ := hmove x h
      exact .inr ⟨hU' x h1 h2, (hint x h1 h2).2⟩
  · by_cases h : P x = x
    · exact .inl h
    · obtain ⟨h1, h2⟩ := hmove x h
      exact .inr (hint x h1 h2).1
  · refine (hint x hx.1 (lt_max_of_lt_right ?_)).1
    rw [sub_pos, div_lt_one (by linarith)]
    exact mem_ball.1 hx.2

/-- A compact set is pushed off the boundary by a map which moves only points of a given open
set, inside that set, when this contains the boundary points of the compact set. -/
theorem exists_push_interior {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ∩ J.boundary M ⊆ U) :
    ∃ P : M → M, Continuous P ∧ (∀ x, P x = x ∨ x ∈ U ∧ P x ∈ U) ∧
      ∀ x ∈ K, J.IsInteriorPoint (P x) := by
  choose! P V hV hmem hP hPU hPint hPV using fun x (hx : x ∈ U) =>
    exists_push_interior_at (J := J) hU hx
  obtain ⟨s, hs⟩ := (hK.inter_right
      (J.isClosed_boundary (M := M) (n := ∞) (by simp))).elim_finite_subcover
    (fun x : ↥(K ∩ J.boundary M) => V x) (fun x => hV x (hKU x.2))
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hmem x (hKU hx)⟩
  -- compose the pushes one by one
  suffices h : ∀ l : List ↥(K ∩ J.boundary M), ∃ Q : M → M, Continuous Q ∧
      (∀ x, Q x = x ∨ x ∈ U ∧ Q x ∈ U) ∧ (∀ x, Q x = x ∨ J.IsInteriorPoint (Q x)) ∧
      ∀ x, (∃ i ∈ l, x ∈ V i) → J.IsInteriorPoint (Q x) by
    obtain ⟨Q, hQ, hQU, hQint, hQV⟩ := h s.toList
    refine ⟨Q, hQ, hQU, fun x hx => ?_⟩
    rcases J.isInteriorPoint_or_isBoundaryPoint x with hi | hb
    · exact (hQint x).elim (fun h => h.symm ▸ hi) id
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs ⟨hx, hb⟩)
      exact hQV x ⟨i, Finset.mem_toList.2 hi, hxi⟩
  intro l
  induction l with
  | nil => exact ⟨id, continuous_id, fun x => .inl rfl, fun x => .inl rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨Q, hQ, hQU, hQint, hQV⟩ := ih
    have hi : (i : M) ∈ U := hKU i.2
    refine ⟨P i ∘ Q, (hP i hi).comp hQ, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
    · rcases hPU i hi (Q x) with h | ⟨h, h'⟩
      · rcases hQU x with h2 | ⟨h2, h3⟩
        · exact .inl (h.trans h2)
        · exact .inr ⟨h2, by rwa [comp_apply, h]⟩
      · rcases hQU x with h2 | ⟨h2, -⟩
        · exact .inr ⟨h2 ▸ h, h'⟩
        · exact .inr ⟨h2, h'⟩
    · rcases hPint i hi (Q x) with h | h
      · rcases hQint x with h2 | h2
        · exact .inl (h.trans h2)
        · exact .inr (by rwa [comp_apply, h])
      · exact .inr h
    · by_cases hx' : ∃ j ∈ l, x ∈ V j
      · rcases hPint i hi (Q x) with h | h
        · rw [comp_apply, h]
          exact hQV x hx'
        · exact h
      · obtain ⟨j, hj, hxj⟩ := hx
        rcases List.mem_cons.1 hj with rfl | hj
        · rcases hQint x with h2 | h2
          · rw [comp_apply, h2]
            exact hPV j hi x hxj
          · rcases hPint j hi (Q x) with h | h
            · rwa [comp_apply, h]
            · exact h
        · exact absurd ⟨j, hj, hxj⟩ hx'

end ModelWithCorners
