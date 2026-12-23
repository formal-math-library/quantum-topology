/-
A core curve lying on a core curve covers it.
-/
import Canon.Lemmas.Skein.Fibred.Reparam
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Core curves on core curves

A curve of a core system all of whose points lie on a curve of a second core system runs through
the whole of that curve: it factors through it by a change of parameter with nowhere vanishing
derivative, which advances by a non-zero integer over a period.  Hence a core system whose core
points are core points of a second system, and which meets every curve of the second system, has
the same core points.

## Main results

* `Skein.Fibred.IsCoreSystem.range_eq_of_range_subset`: one curve.
* `Skein.Fibred.IsCoreSystem.iUnion_range_eq_of_subset`: the systems.
-/

open Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A curve of a core system all of whose points lie on a curve of a second core system covers
that curve. -/
theorem IsCoreSystem.range_eq_of_range_subset [T2Space M] {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c') {i : Fin n}
    {j : Fin n'} (h : range (c' j) ⊆ range (c i)) : range (c' j) = range (c i) := by
  refine h.antisymm ?_
  obtain ⟨θ, hθc, hθ⟩ := exists_continuous_lift (hc.1 i).continuous (hc.2.1 i)
    (fun s s' hss => (hc.2.2.2.1 i i s s' hss).2) (hc'.1 j).continuous h
  have hθs : ContDiff ℝ ∞ θ := contDiff_of_comp_eq (hc.1 i) (hc.2.2.1 i) (hc'.1 j) hθc hθ
  have hθ' : ∀ s, deriv θ s ≠ 0 := fun s =>
    deriv_ne_zero_of_comp_eq (hc.1 i) hθs hθ (hc'.2.2.1 j s)
  -- over a period the parameter advances by a non-zero integer
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θ 1 = θ 0 + k := by
    refine (hc.2.2.2.1 i i (θ 0) (θ 1) ?_).2
    rw [← hθ, ← hθ]
    have := hc'.2.1 j 0
    rw [zero_add] at this
    exact this.symm
  have hne : θ 0 ≠ θ 1 := by
    intro he
    obtain ⟨x, -, hx⟩ := exists_deriv_eq_zero (zero_lt_one' ℝ) hθc.continuousOn he
    exact hθ' x hx
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, add_zero] at hk
    exact hne hk.symm
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast h1
  have hP : Function.Periodic (c i) 1 := hc.2.1 i
  rintro _ ⟨t, rfl⟩
  -- a translate of `t` by an integer lies between `θ 0` and `θ 1`
  have hab : min (θ 0) (θ 1) + 1 ≤ max (θ 0) (θ 1) := by
    have h1 : max (θ 0) (θ 1) - min (θ 0) (θ 1) = |θ 1 - θ 0| := by
      rw [max_sub_min_eq_abs]
    have h2 : θ 1 - θ 0 = k := by rw [hk]; ring
    rw [h2] at h1
    linarith
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, min (θ 0) (θ 1) ≤ t + m ∧ t + m ≤ max (θ 0) (θ 1) := by
    refine ⟨⌈min (θ 0) (θ 1) - t⌉, ?_, ?_⟩
    · have := Int.le_ceil (min (θ 0) (θ 1) - t)
      linarith
    · have := Int.ceil_lt_add_one (min (θ 0) (θ 1) - t)
      linarith
  obtain ⟨s, -, hs⟩ : ∃ s ∈ uIcc (0 : ℝ) 1, θ s = t + m :=
    intermediate_value_uIcc hθc.continuousOn (mem_uIcc.2 (by
      rcases le_total (θ 0) (θ 1) with h01 | h01
      · rw [min_eq_left h01] at hm1
        rw [max_eq_right h01] at hm2
        exact Or.inl ⟨hm1, hm2⟩
      · rw [min_eq_right h01] at hm1
        rw [max_eq_left h01] at hm2
        exact Or.inr ⟨hm1, hm2⟩))
  refine ⟨s, ?_⟩
  rw [hθ s, hs]
  have := (hP.int_mul m) t
  rw [mul_one] at this
  exact this

/-- A core system whose core points are core points of a second system, and which meets every
curve of the second system, has the same core points. -/
theorem IsCoreSystem.iUnion_range_eq_of_subset [T2Space M] {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (h : (⋃ j, range (c' j)) ⊆ ⋃ i, range (c i))
    (hmeet : ∀ i, ∃ j s, c' j s ∈ range (c i)) :
    (⋃ j, range (c' j)) = ⋃ i, range (c i) := by
  refine h.antisymm (iUnion_subset fun i => ?_)
  obtain ⟨j, s, u, hu⟩ := hmeet i
  obtain ⟨i', hi'⟩ := hc.exists_range_subset hc' h j
  obtain ⟨u', hu'⟩ := hi' (mem_range_self s)
  obtain rfl : i = i' := (hc.2.2.2.1 i i' u u' (hu.trans hu'.symm)).1
  rw [← hc.range_eq_of_range_subset hc' hi']
  exact subset_iUnion (fun j => range (c' j)) j

end Skein.Fibred
