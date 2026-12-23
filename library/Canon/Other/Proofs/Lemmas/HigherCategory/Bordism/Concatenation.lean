import Canon.Other.Proofs.HigherCategory.Bordism.Interval
import Mathlib.Data.Fintype.Basic

/-!
# Concatenations of grids along one direction

A grid whose intervals in one direction are the concatenation of two shorter rows sharing one
interval is determined by the two shorter grids, and its box is the union of their boxes, which
overlap exactly in the box of the shared interval.

## Main definitions

* `Canon.Bordism.IsConcatenation`: maps of interval indices exhibiting such a concatenation.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n : ℕ} {k k₀ k₁ k₂ : Fin n → ℕ}

/-- In direction `i` the indices `k` are the concatenation of `k₁` and `k₂` at the shared index,
where `k₀` sits as the last one of `k₁` and the first one of `k₂`; in the other directions the
maps are bijective. -/
structure IsConcatenation (i : Fin n) (g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1))
    (g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1)) (c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1))
    (c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1)) : Prop where
  injective_left : ∀ j, Function.Injective (g₁ j)
  injective_right : ∀ j, Function.Injective (g₂ j)
  surjective_left : ∀ j, j ≠ i → Function.Surjective (g₁ j)
  surjective_right : ∀ j, j ≠ i → Function.Surjective (g₂ j)
  middle_left : ∀ e, c₁ i e = Fin.last (k₁ i)
  middle_right : ∀ e, c₂ i e = 0
  left_zero : g₁ i 0 = 0
  right_last : g₂ i (Fin.last (k₂ i)) = Fin.last (k i)
  cover : ∀ t, t ∈ range (g₁ i) ∨ t ∈ range (g₂ i)
  comm : ∀ j, (g₁ j).comp (c₁ j) = (g₂ j).comp (c₂ j)
  pullback : ∀ j x y, g₁ j x = g₂ j y → ∃ e, c₁ j e = x ∧ c₂ j e = y

namespace IsConcatenation

variable {i : Fin n} {g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)}
  {g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1)} {c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1)}
  {c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1)} (h : IsConcatenation i g₁ g₂ c₁ c₂)

include h

theorem comm_apply (j : Fin n) (e : Fin (k₀ j + 1)) : g₁ j (c₁ j e) = g₂ j (c₂ j e) :=
  DFunLike.congr_fun (h.comm j) e

theorem left_last_eq_right_zero : g₁ i (Fin.last (k₁ i)) = g₂ i 0 := by
  simpa [h.middle_left, h.middle_right] using h.comm_apply i 0

theorem left_map_zero (j : Fin n) : g₁ j 0 = 0 := by
  rcases eq_or_ne j i with rfl | hj
  · exact h.left_zero
  · obtain ⟨x, hx⟩ := h.surjective_left j hj 0
    exact le_antisymm (((g₁ j).monotone (Fin.zero_le x)).trans hx.le) (Fin.zero_le _)

theorem right_map_last (j : Fin n) : g₂ j (Fin.last _) = Fin.last _ := by
  rcases eq_or_ne j i with rfl | hj
  · exact h.right_last
  · obtain ⟨x, hx⟩ := h.surjective_right j hj (Fin.last _)
    exact le_antisymm (Fin.le_last _) (hx.ge.trans ((g₂ j).monotone (Fin.le_last x)))

theorem right_map_zero {j : Fin n} (hj : j ≠ i) : g₂ j 0 = 0 := by
  obtain ⟨x, hx⟩ := h.surjective_right j hj 0
  exact le_antisymm (((g₂ j).monotone (Fin.zero_le x)).trans hx.le) (Fin.zero_le _)

theorem left_map_last {j : Fin n} (hj : j ≠ i) : g₁ j (Fin.last _) = Fin.last _ := by
  obtain ⟨x, hx⟩ := h.surjective_left j hj (Fin.last _)
  exact le_antisymm (Fin.le_last _) (hx.ge.trans ((g₁ j).monotone (Fin.le_last x)))

theorem mem_range (j : Fin n) (t : Fin (k j + 1)) :
    (∃ x, g₁ j x = t) ∨ ∃ y, g₂ j y = t := by
  rcases eq_or_ne j i with rfl | hj
  · exact h.cover t
  · exact Or.inl (h.surjective_left j hj t)

/-- Functions on the two rows agreeing on the shared index extend to the concatenation. -/
theorem exists_extend {α : Type*} {j : Fin n} (F₁ : Fin (k₁ j + 1) → α) (F₂ : Fin (k₂ j + 1) → α)
    (hF : ∀ e, F₁ (c₁ j e) = F₂ (c₂ j e)) :
    ∃ F : Fin (k j + 1) → α, (∀ x, F (g₁ j x) = F₁ x) ∧ ∀ y, F (g₂ j y) = F₂ y := by
  classical
  refine ⟨Function.extend (g₁ j) F₁ (Function.extend (g₂ j) F₂ fun _ ↦ F₁ 0),
    fun x ↦ (h.injective_left j).extend_apply _ _ _, fun y ↦ ?_⟩
  by_cases hy : ∃ x, g₁ j x = g₂ j y
  · obtain ⟨x, hx⟩ := hy
    obtain ⟨e, rfl, rfl⟩ := h.pullback j x y hx
    rw [← hx, (h.injective_left j).extend_apply, hF]
  · rw [Function.extend_apply' _ _ _ hy, (h.injective_right j).extend_apply]

/-- A function on the concatenation is monotone when it is so on both rows. -/
theorem monotone_of_comp {α : Type*} [Preorder α] {j : Fin n} {F : Fin (k j + 1) → α}
    (h₁ : Monotone (F ∘ g₁ j)) (h₂ : Monotone (F ∘ g₂ j)) : Monotone F := by
  have s₁ : StrictMono (g₁ j) := (g₁ j).monotone.strictMono_of_injective (h.injective_left j)
  have s₂ : StrictMono (g₂ j) := (g₂ j).monotone.strictMono_of_injective (h.injective_right j)
  intro t t' htt'
  rcases eq_or_ne j i with rfl | hj
  · have hm := h.left_last_eq_right_zero
    rcases h.mem_range j t with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
      rcases h.mem_range j t' with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · exact h₁ (s₁.le_iff_le.1 htt')
    · refine (h₁ (Fin.le_last x)).trans ?_
      simp only [Function.comp, hm]
      exact h₂ (Fin.zero_le y')
    · have : g₁ j x' = g₂ j y := le_antisymm
        (((g₁ j).monotone (Fin.le_last x')).trans (hm.le.trans ((g₂ j).monotone (Fin.zero_le y))))
        htt'
      rw [this]
    · exact h₂ (s₂.le_iff_le.1 htt')
  · obtain ⟨x, rfl⟩ := h.surjective_left j hj t
    obtain ⟨x', rfl⟩ := h.surjective_left j hj t'
    exact h₁ (s₁.le_iff_le.1 htt')

end IsConcatenation

namespace IntervalGrid

variable {b : SimplexCategory}

@[simp]
theorem reindex_lo_apply (J : IntervalGrid k b.len) (g : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1))
    (j : Fin n) (x : Fin (k₁ j + 1)) (s : TopologicalSimplex b.len) :
    ((J.reindex g (𝟙 b)) j).lo x s = (J j).lo (g j x) s := by
  simp [reindex, IntervalFamily.reindex]

@[simp]
theorem reindex_hi_apply (J : IntervalGrid k b.len) (g : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1))
    (j : Fin n) (x : Fin (k₁ j + 1)) (s : TopologicalSimplex b.len) :
    ((J.reindex g (𝟙 b)) j).hi x s = (J j).hi (g j x) s := by
  simp [reindex, IntervalFamily.reindex]

variable {i : Fin n} {g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)}
  {g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1)} {c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1)}
  {c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1)}

/-- Grids on the two rows with the same shared interval come from a grid on the concatenation. -/
theorem exists_concat (h : IsConcatenation i g₁ g₂ c₁ c₂) (I₁ : IntervalGrid k₁ b.len)
    (I₂ : IntervalGrid k₂ b.len) (hI : I₁.reindex c₁ (𝟙 b) = I₂.reindex c₂ (𝟙 b)) :
    ∃ J : IntervalGrid k b.len, J.reindex g₁ (𝟙 b) = I₁ ∧ J.reindex g₂ (𝟙 b) = I₂ := by
  have hlo : ∀ j e, (I₁ j).lo (c₁ j e) = (I₂ j).lo (c₂ j e) := fun j e ↦ funext fun s ↦ by
    rw [← I₁.reindex_lo_apply c₁, ← I₂.reindex_lo_apply c₂, hI]
  have hhi : ∀ j e, (I₁ j).hi (c₁ j e) = (I₂ j).hi (c₂ j e) := fun j e ↦ funext fun s ↦ by
    rw [← I₁.reindex_hi_apply c₁, ← I₂.reindex_hi_apply c₂, hI]
  choose L hL₁ hL₂ using fun j ↦ h.exists_extend (I₁ j).lo (I₂ j).lo (hlo j)
  choose H hH₁ hH₂ using fun j ↦ h.exists_extend (I₁ j).hi (I₂ j).hi (hhi j)
  refine ⟨fun j ↦
    { lo := L j
      hi := H j
      continuous_lo := fun t ↦ ?_
      continuous_hi := fun t ↦ ?_
      lo_lt_hi := fun t s ↦ ?_
      monotone_lo := fun s ↦ h.monotone_of_comp ?_ ?_
      monotone_hi := fun s ↦ h.monotone_of_comp ?_ ?_ }, ?_, ?_⟩
  · rcases h.mem_range j t with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hL₁ j x ▸ (I₁ j).continuous_lo x
    · exact hL₂ j y ▸ (I₂ j).continuous_lo y
  · rcases h.mem_range j t with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hH₁ j x ▸ (I₁ j).continuous_hi x
    · exact hH₂ j y ▸ (I₂ j).continuous_hi y
  · rcases h.mem_range j t with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hL₁, hH₁]; exact (I₁ j).lo_lt_hi x s
    · rw [hL₂, hH₂]; exact (I₂ j).lo_lt_hi y s
  · intro x x' hx; simp only [Function.comp, hL₁]; exact (I₁ j).monotone_lo s hx
  · intro x x' hx; simp only [Function.comp, hL₂]; exact (I₂ j).monotone_lo s hx
  · intro x x' hx; simp only [Function.comp, hH₁]; exact (I₁ j).monotone_hi s hx
  · intro x x' hx; simp only [Function.comp, hH₂]; exact (I₂ j).monotone_hi s hx
  · funext j; ext x s <;> simp [hL₁, hH₁]
  · funext j; ext x s <;> simp [hL₂, hH₂]

/-- A grid on the concatenation is determined by its two rows. -/
theorem eq_of_reindex_eq (h : IsConcatenation i g₁ g₂ c₁ c₂) {J J' : IntervalGrid k b.len}
    (h₁ : J.reindex g₁ (𝟙 b) = J'.reindex g₁ (𝟙 b))
    (h₂ : J.reindex g₂ (𝟙 b) = J'.reindex g₂ (𝟙 b)) : J = J' := by
  funext j
  ext t s
  · rcases h.mem_range j t with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [← J.reindex_lo_apply g₁, ← J'.reindex_lo_apply g₁, h₁]
    · rw [← J.reindex_lo_apply g₂, ← J'.reindex_lo_apply g₂, h₂]
  · rcases h.mem_range j t with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [← J.reindex_hi_apply g₁, ← J'.reindex_hi_apply g₁, h₁]
    · rw [← J.reindex_hi_apply g₂, ← J'.reindex_hi_apply g₂, h₂]

/-- The box of a concatenation is the union of the boxes of the rows. -/
theorem mem_box_reindex_or (h : IsConcatenation i g₁ g₂ c₁ c₂) (J : IntervalGrid k b.len)
    {q : (Fin n → ℝ) × TopologicalSimplex b.len} (hq : q ∈ J.box) :
    q ∈ (J.reindex g₁ (𝟙 b)).box ∨ q ∈ (J.reindex g₂ (𝟙 b)).box := by
  rcases lt_or_ge (q.1 i) ((J i).hi (g₁ i (Fin.last _)) q.2) with hlt | hge
  · refine Or.inl fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa [h.left_zero] using And.intro (hq j).1 hlt
    · simpa [h.left_map_zero, h.left_map_last hj] using hq j
  · refine Or.inr fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [h.left_last_eq_right_zero] at hge
      simpa [h.right_last] using And.intro ((((J j).lo_lt_hi (g₂ j 0) q.2).trans_le hge)) (hq j).2
    · simpa [h.right_map_last, h.right_map_zero hj] using hq j

/-- The boxes of the rows meet in the box of the shared interval. -/
theorem mem_box_middle (h : IsConcatenation i g₁ g₂ c₁ c₂) (J : IntervalGrid k b.len)
    {q : (Fin n → ℝ) × TopologicalSimplex b.len} (h₁ : q ∈ (J.reindex g₁ (𝟙 b)).box)
    (h₂ : q ∈ (J.reindex g₂ (𝟙 b)).box) :
    q ∈ (J.reindex (fun j ↦ (g₁ j).comp (c₁ j)) (𝟙 b)).box := by
  intro j
  have hq₁ := h₁ j
  have hq₂ := h₂ j
  simp only [reindex_lo_apply, reindex_hi_apply, Set.mem_Ioo] at hq₁ hq₂
  rcases eq_or_ne j i with rfl | hj
  · simpa [h.middle_left, h.left_last_eq_right_zero] using And.intro hq₂.1
      (h.left_last_eq_right_zero ▸ hq₁.2)
  · obtain ⟨y, hy⟩ := h.surjective_right j hj (g₁ j 0)
    obtain ⟨e, he, -⟩ := h.pullback j 0 y hy.symm
    obtain ⟨y', hy'⟩ := h.surjective_right j hj (g₁ j (Fin.last _))
    obtain ⟨e', he', -⟩ := h.pullback j (Fin.last _) y' hy'.symm
    have hz : c₁ j 0 = 0 :=
      le_antisymm (((c₁ j).monotone (Fin.zero_le e)).trans he.le) (Fin.zero_le _)
    have hl : c₁ j (Fin.last _) = Fin.last _ :=
      le_antisymm (Fin.le_last _) (he'.ge.trans ((c₁ j).monotone (Fin.le_last e')))
    simpa [hz, hl] using hq₁

end IntervalGrid

end Canon.Bordism
