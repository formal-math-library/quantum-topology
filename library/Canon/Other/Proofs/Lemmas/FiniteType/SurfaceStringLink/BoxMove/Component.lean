import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.BarFamily

/-!
# The components of a tangle with its fixed lines

The arcs of a tangle and the fixed lines, each parametrised on the unit interval, are smooth,
regular and disjoint.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

theorem contDiff_component (γ : SlabTangle n h) (k : Fin n ⊕ Fin h) :
    ContDiff ℝ ∞ (γ.component k) := by
  cases k with
  | inl i => exact γ.smooth i
  | inr j =>
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l <;> simp [component] <;> fun_prop

theorem deriv_component_ne_zero (γ : SlabTangle n h) (k : Fin n ⊕ Fin h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : deriv (γ.component k) t ≠ 0 := by
  cases k with
  | inl i => exact γ.deriv_ne_zero i t ht
  | inr j =>
    intro e
    have h2 := ((EuclideanSpace.proj 2 : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_component γ (.inr j)).differentiable (by simp) t).hasDerivAt).deriv
    rw [e] at h2
    simp [component, Function.comp_def] at h2

/-- Different parameters on the arcs and the fixed lines give different points. -/
theorem component_injective (γ : SlabTangle n h) {k l : Fin n ⊕ Fin h} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (e : γ.component k s = γ.component l t) :
    k = l ∧ s = t := by
  rcases k with i | j <;> rcases l with i' | j' <;> simp only [component, Sum.elim_inl,
    Sum.elim_inr] at e
  · exact ⟨congrArg Sum.inl (γ.injective i i' s hs t ht e).1, (γ.injective i i' s hs t ht e).2⟩
  · exact absurd ⟨j', by simp [e]⟩ (γ.avoids i s hs)
  · exact absurd ⟨j, by simp [← e]⟩ (γ.avoids i' t ht)
  · have h0 := congrArg (fun v : V => v 0) e
    have h2 := congrArg (fun v : V => v 2) e
    simp at h0 h2
    exact ⟨congrArg Sum.inr (Fin.ext (by exact_mod_cast h0)), h2⟩

theorem component_two_zero (γ : SlabTangle n h) (k : Fin n ⊕ Fin h) :
    γ.component k 0 2 = 0 ∧ γ.component k 1 2 = 1 := by
  cases k with
  | inl i =>
    obtain ⟨δ, hδ, hv⟩ := γ.vertical
    exact ⟨by simp [component, hv i 0 (.inl hδ)],
      by simp [component, hv i 1 (.inr (by linarith))]⟩
  | inr j => simp [component]

/-- Inside the unit interval a component is inside the slab. -/
theorem component_mem_slab (γ : SlabTangle n h) (k : Fin n ⊕ Fin h) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : γ.component k t 2 ∈ Ioo (0 : ℝ) 1 := by
  cases k with
  | inl i => exact γ.mem_slab i t ht
  | inr j => simpa [component] using ht

/-- The points of a tangle are those of its arcs. -/
theorem mem_image_iff_component (γ : SlabTangle n h) {y : V} :
    y ∈ γ.image ↔ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, γ.component (Sum.inl i) t = y :=
  mem_iUnion

/-- In the slab the fixed lines are their components. -/
theorem mem_fixedLines_iff_component (γ : SlabTangle n h) {y : V} (hy : y 2 ∈ Ioo (0 : ℝ) 1) :
    y ∈ fixedLines n h ↔ ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, γ.component (Sum.inr j) t = y := by
  constructor
  · rintro ⟨j, h0, h1⟩
    refine ⟨j, y 2, Ioo_subset_Icc_self hy, ?_⟩
    ext c
    fin_cases c <;> simp [component, h0, h1]
  · rintro ⟨j, t, -, rfl⟩
    exact ⟨j, by simp [component], by simp [component]⟩

namespace BarFamily

variable {d : MoveData n h N} (F : BarFamily d)

theorem contDiff_component_uncurry (k : Fin n ⊕ Fin h) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (F.tangle q.1).component k q.2 := by
  cases k with
  | inl i => exact F.smooth_tangle i
  | inr j => exact ((F.tangle 0).contDiff_component (.inr j)).comp contDiff_snd

end BarFamily

end Canon.SlabTangle
