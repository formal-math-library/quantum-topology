import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Concatenation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GluingOnCover
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Reindex

/-!
# Gluing families of bordisms along a direction

Two families of bordisms with the same restriction to a shared interval in one direction are the
two restrictions of exactly one family over the concatenated grid, whose parts are the unions of
theirs.

## Main results

* `Canon.Bordism.BordismFamily.existsUnique_concat`: the families over a concatenation are the
  pairs of families agreeing over the shared interval.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n m : ℕ} {k k₀ k₁ k₂ : Fin n → ℕ} {b : SimplexCategory} {i : Fin n}
  {g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)} {g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1)}
  {c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1)} {c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1)}

namespace BordismFamily

/-- Reindexing the intervals alone cuts each part to the new box. -/
theorem mem_reindex_id_part (σ : BordismFamily n m k b.len)
    (g : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)) {β : Fin m} {p : Point n b.len} :
    p ∈ (σ.reindex some g (𝟙 b)).part β ↔
      timeParam p ∈ (σ.intervals.reindex g (𝟙 b)).box ∧ p ∈ σ.part β := by
  rw [σ.mem_reindex_part g (𝟙 b)]
  simp

/-- Over a concatenation each part is the union of its restrictions. -/
theorem part_eq_union (h : IsConcatenation i g₁ g₂ c₁ c₂) (σ : BordismFamily n m k b.len)
    (β : Fin m) :
    σ.part β = (σ.reindex some g₁ (𝟙 b)).part β ∪ (σ.reindex some g₂ (𝟙 b)).part β := by
  ext p
  simp only [mem_union, mem_reindex_id_part]
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.elim And.right And.right⟩
  exact (σ.intervals.mem_box_reindex_or h ((σ.isBordismFamily β).mem_box p hp)).imp
    (fun hq ↦ ⟨hq, hp⟩) fun hq ↦ ⟨hq, hp⟩

/-- A family over a concatenation is determined by its two restrictions. -/
theorem eq_of_reindex_eq (h : IsConcatenation i g₁ g₂ c₁ c₂) {σ σ' : BordismFamily n m k b.len}
    (h₁ : σ.reindex some g₁ (𝟙 b) = σ'.reindex some g₁ (𝟙 b))
    (h₂ : σ.reindex some g₂ (𝟙 b) = σ'.reindex some g₂ (𝟙 b)) : σ = σ' :=
  BordismFamily.ext
    (IntervalGrid.eq_of_reindex_eq h (congrArg intervals h₁) (congrArg intervals h₂))
    (funext fun β ↦ by rw [part_eq_union h, part_eq_union h, h₁, h₂])

/-- Families agreeing over the shared interval agree over the common part of their boxes. -/
theorem mem_part_iff_of_reindex_eq (h : IsConcatenation i g₁ g₂ c₁ c₂) {J : IntervalGrid k b.len}
    {σ₁ : BordismFamily n m k₁ b.len} {σ₂ : BordismFamily n m k₂ b.len}
    (hJ₁ : J.reindex g₁ (𝟙 b) = σ₁.intervals) (hJ₂ : J.reindex g₂ (𝟙 b) = σ₂.intervals)
    (h₀ : σ₁.reindex some c₁ (𝟙 b) = σ₂.reindex some c₂ (𝟙 b)) {β : Fin m} {p : Point n b.len}
    (hp₁ : timeParam p ∈ σ₁.intervals.box) (hp₂ : timeParam p ∈ σ₂.intervals.box) :
    p ∈ σ₁.part β ↔ p ∈ σ₂.part β := by
  have hbox : timeParam p ∈ (σ₁.intervals.reindex c₁ (𝟙 b)).box := by
    rw [← hJ₁, IntervalGrid.reindex_reindex, Category.comp_id]
    exact J.mem_box_middle h (hJ₁.symm ▸ hp₁) (hJ₂.symm ▸ hp₂)
  have hbox₂ : timeParam p ∈ (σ₂.intervals.reindex c₂ (𝟙 b)).box := by
    have e : σ₁.intervals.reindex c₁ (𝟙 b) = σ₂.intervals.reindex c₂ (𝟙 b) :=
      congrArg intervals h₀
    rwa [← e]
  calc p ∈ σ₁.part β ↔ p ∈ (σ₁.reindex some c₁ (𝟙 b)).part β := by
        simp only [mem_reindex_id_part, hbox, true_and]
    _ ↔ p ∈ σ₂.part β := by
        rw [h₀]; simp only [mem_reindex_id_part, hbox₂, true_and]

end BordismFamily

/-- On the box of the first row a concatenated grid lies inside the first row. -/
theorem IsConcatenation.refinesOn_left (h : IsConcatenation i g₁ g₂ c₁ c₂)
    (J : IntervalGrid k b.len) :
    J.RefinesOn (J.reindex g₁ (𝟙 b)) (J.reindex g₁ (𝟙 b)).box where
  mem_box _ _ hq := hq
  mem_interval q _ hq j t ht := by
    rcases h.mem_range j t with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨x, by simpa using ht⟩
    · rcases eq_or_ne j i with rfl | hj
      · refine ⟨Fin.last _, ?_, (hq j).2.le⟩
        simp only [IntervalGrid.reindex_lo_apply, h.left_last_eq_right_zero]
        exact ((J j).monotone_lo _ ((g₂ j).monotone (Fin.zero_le y))).trans ht.1
      · obtain ⟨x, hx⟩ := h.surjective_left j hj (g₂ j y)
        exact ⟨x, by simpa [hx] using ht⟩

/-- On the box of the second row a concatenated grid lies inside the second row. -/
theorem IsConcatenation.refinesOn_right (h : IsConcatenation i g₁ g₂ c₁ c₂)
    (J : IntervalGrid k b.len) :
    J.RefinesOn (J.reindex g₂ (𝟙 b)) (J.reindex g₂ (𝟙 b)).box where
  mem_box _ _ hq := hq
  mem_interval q _ hq j t ht := by
    rcases h.mem_range j t with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rcases eq_or_ne j i with rfl | hj
      · refine ⟨0, (hq j).1.le, ?_⟩
        simp only [IntervalGrid.reindex_hi_apply, ← h.left_last_eq_right_zero]
        exact ht.2.trans ((J j).monotone_hi _ ((g₁ j).monotone (Fin.le_last x)))
      · obtain ⟨y, hy⟩ := h.surjective_right j hj (g₁ j x)
        exact ⟨y, by simpa [hy] using ht⟩
    · exact ⟨y, by simpa using ht⟩

namespace BordismFamily

/-- Families over the two rows of a grid which agree over the common part of their boxes are the
restrictions of a family over the grid. -/
theorem exists_concat (h : IsConcatenation i g₁ g₂ c₁ c₂) {J : IntervalGrid k b.len}
    (σ₁ : BordismFamily n m k₁ b.len) (σ₂ : BordismFamily n m k₂ b.len)
    (hJ₁ : J.reindex g₁ (𝟙 b) = σ₁.intervals) (hJ₂ : J.reindex g₂ (𝟙 b) = σ₂.intervals)
    (hagree : ∀ β p, timeParam p ∈ σ₁.intervals.box → timeParam p ∈ σ₂.intervals.box →
      (p ∈ σ₁.part β ↔ p ∈ σ₂.part β)) :
    ∃ σ : BordismFamily n m k b.len, σ.intervals = J ∧
      σ.reindex some g₁ (𝟙 b) = σ₁ ∧ σ.reindex some g₂ (𝟙 b) = σ₂ := by
  obtain ⟨σ, hσ, h₁, h₂⟩ := exists_of_cover σ₁ σ₂ σ₁.intervals.isOpen_box σ₂.intervals.isOpen_box
    (fun q hq ↦ hJ₁ ▸ hJ₂ ▸ J.mem_box_reindex_or h hq)
    (hJ₁ ▸ h.refinesOn_left J) (hJ₂ ▸ h.refinesOn_right J) fun β p _ ↦ hagree β p
  have hsub : ∀ {k' : Fin n → ℕ} {g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)} {q},
      q ∈ (J.reindex g (𝟙 b)).box → q ∈ J.box := fun {k' g q} hq ↦ by
    simpa using J.mapsTo_box_reindex g (𝟙 b) hq
  refine ⟨σ, hσ, BordismFamily.ext ((congrArg (·.reindex g₁ (𝟙 b)) hσ).trans hJ₁)
      (funext fun β ↦ Set.ext fun p ↦ ?_),
    BordismFamily.ext ((congrArg (·.reindex g₂ (𝟙 b)) hσ).trans hJ₂)
      (funext fun β ↦ Set.ext fun p ↦ ?_)⟩
  · rw [mem_reindex_id_part, hσ, hJ₁]
    exact ⟨fun ⟨hb, hp⟩ ↦ (h₁ β p (hsub (hJ₁.symm ▸ hb)) hb).1 hp, fun hp ↦
      have hb := (σ₁.isBordismFamily β).mem_box p hp
      ⟨hb, (h₁ β p (hsub (hJ₁.symm ▸ hb)) hb).2 hp⟩⟩
  · rw [mem_reindex_id_part, hσ, hJ₂]
    exact ⟨fun ⟨hb, hp⟩ ↦ (h₂ β p (hsub (hJ₂.symm ▸ hb)) hb).1 hp, fun hp ↦
      have hb := (σ₂.isBordismFamily β).mem_box p hp
      ⟨hb, (h₂ β p (hsub (hJ₂.symm ▸ hb)) hb).2 hp⟩⟩

/-- Families with the same restriction to the shared interval are the restrictions of exactly one
family over the concatenation. -/
theorem existsUnique_concat (h : IsConcatenation i g₁ g₂ c₁ c₂)
    (σ₁ : BordismFamily n m k₁ b.len) (σ₂ : BordismFamily n m k₂ b.len)
    (h₀ : σ₁.reindex some c₁ (𝟙 b) = σ₂.reindex some c₂ (𝟙 b)) :
    ∃! σ : BordismFamily n m k b.len,
      σ.reindex some g₁ (𝟙 b) = σ₁ ∧ σ.reindex some g₂ (𝟙 b) = σ₂ := by
  obtain ⟨J, hJ₁, hJ₂⟩ :=
    IntervalGrid.exists_concat h σ₁.intervals σ₂.intervals (congrArg intervals h₀)
  obtain ⟨σ, -, e⟩ := exists_concat h σ₁ σ₂ hJ₁ hJ₂
    fun β p ↦ mem_part_iff_of_reindex_eq h hJ₁ hJ₂ h₀
  exact ⟨σ, e, fun τ hτ ↦ eq_of_reindex_eq h (hτ.1.trans e.1.symm) (hτ.2.trans e.2.symm)⟩

end BordismFamily

end Canon.Bordism
