import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GluingAlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.AgreeAt

/-!
# Gluing families of bordisms with fields along a direction

Families of bordisms with fields over the two rows of a concatenated grid which agree, with
their fields, over the shared interval are the restrictions of exactly one family with a field
over the concatenation.

## Main results

* `Canon.Bordism.StructuredFamily.existsUnique_concat`
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n m : ℕ} {k k₀ k₁ k₂ : Fin n → ℕ} {b : SimplexCategory} {i : Fin n}
  {g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)} {g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1)}
  {c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1)} {c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1)}

theorem BordismFamily.mem_total_reindex_id (σ : BordismFamily n m k b.len)
    (g : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)) {p : Point n b.len} :
    p ∈ (σ.reindex some g (𝟙 b)).total ↔
      timeParam p ∈ (σ.intervals.reindex g (𝟙 b)).box ∧ p ∈ σ.total := by
  simp only [BordismFamily.total, mem_iUnion, BordismFamily.mem_reindex_id_part, exists_and_left]

namespace StructuredFamily

variable {D : FieldType n}

/-- Cutting a family with a field to a row keeps its values. -/
theorem value_reindex_id (x : StructuredFamily (fieldStructure D) m k b)
    (g : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)) {p : Point n b.len}
    (hp : p ∈ (x.reindex some g (𝟙 b)).family.total) (hp' : p ∈ x.family.total) :
    ((x.reindex some g (𝟙 b)).str : TangentField D _).value ⟨p, hp⟩ =
      (x.str : TangentField D x.family.total).value ⟨p, hp'⟩ :=
  congrArg (x.str : TangentField D x.family.total).value
    (Subtype.ext (by simp [IsOpenPullback.toBase]))

/-- Families with fields over the two rows of a grid which agree over the common part of their
boxes are the restrictions of a family with a field over the grid. -/
theorem exists_concat (h : IsConcatenation i g₁ g₂ c₁ c₂) {J : IntervalGrid k b.len}
    (x₁ : StructuredFamily (fieldStructure D) m k₁ b)
    (x₂ : StructuredFamily (fieldStructure D) m k₂ b)
    (hJ₁ : J.reindex g₁ (𝟙 b) = x₁.family.intervals)
    (hJ₂ : J.reindex g₂ (𝟙 b) = x₂.family.intervals)
    (hagree : ∀ β p, timeParam p ∈ x₁.family.intervals.box →
      timeParam p ∈ x₂.family.intervals.box → (p ∈ x₁.family.part β ↔ p ∈ x₂.family.part β))
    (hvec : ∀ p (hp₁ : p ∈ x₁.family.total) (hp₂ : p ∈ x₂.family.total),
      (x₁.str : TangentField D x₁.family.total).value ⟨p, hp₁⟩ =
        (x₂.str : TangentField D x₂.family.total).value ⟨p, hp₂⟩) :
    ∃ x : StructuredFamily (fieldStructure D) m k b, x.family.intervals = J ∧
      x.reindex some g₁ (𝟙 b) = x₁ ∧ x.reindex some g₂ (𝟙 b) = x₂ := by
  obtain ⟨x, hx, h₁, h₂⟩ := exists_of_cover x₁ x₂ x₁.family.intervals.isOpen_box
    x₂.family.intervals.isOpen_box (fun q hq ↦ hJ₁ ▸ hJ₂ ▸ J.mem_box_reindex_or h hq)
    (hJ₁ ▸ h.refinesOn_left J) (hJ₂ ▸ h.refinesOn_right J)
    fun p _ hb₁ hb₂ ↦ ⟨fun β ↦ hagree β p hb₁ hb₂, hvec p⟩
  have hsub : ∀ {k' : Fin n → ℕ} (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)) {p : Point n b.len},
      timeParam p ∈ (J.reindex g (𝟙 b)).box → timeParam p ∈ J.box := fun g p hp ↦ by
    simpa using J.mapsTo_box_reindex g (𝟙 b) hp
  have hat : ∀ {k' : Fin n → ℕ} (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)) {p : Point n b.len},
      timeParam p ∈ (x.reindex some g (𝟙 b)).family.intervals.box →
        (x.reindex some g (𝟙 b)).AgreeAt p x p := fun g p hp ↦ by
    simpa using agreeAt_reindex x g (𝟙 b) hp
  have e₁ : x.family.intervals.reindex g₁ (𝟙 b) = x₁.family.intervals := hx ▸ hJ₁
  have e₂ : x.family.intervals.reindex g₂ (𝟙 b) = x₂.family.intervals := hx ▸ hJ₂
  refine ⟨x, hx, eq_of_agreeAt e₁ fun p hp ↦ ?_, eq_of_agreeAt e₂ fun p hp ↦ ?_⟩
  · exact (hat g₁ hp).trans (h₁ p (hsub g₁ (hx ▸ hp)) (e₁ ▸ hp))
  · exact (hat g₂ hp).trans (h₂ p (hsub g₂ (hx ▸ hp)) (e₂ ▸ hp))

/-- A family with a field over a concatenation is determined by its two restrictions. -/
theorem eq_of_reindex_eq (h : IsConcatenation i g₁ g₂ c₁ c₂)
    {x y : StructuredFamily (fieldStructure D) m k b}
    (h₁ : x.reindex some g₁ (𝟙 b) = y.reindex some g₁ (𝟙 b))
    (h₂ : x.reindex some g₂ (𝟙 b) = y.reindex some g₂ (𝟙 b)) : x = y := by
  have hfam : x.family = y.family :=
    BordismFamily.eq_of_reindex_eq h (congrArg Sigma.fst h₁) (congrArg Sigma.fst h₂)
  refine eq_of_value_eq hfam fun p hp hp' ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  rcases x.family.intervals.mem_box_reindex_or h ((x.family.isBordismFamily β).mem_box p hβ)
    with hb | hb
  · rw [← x.value_reindex_id g₁ ((x.family.mem_total_reindex_id g₁).2 ⟨hb, hp⟩) hp,
      ← y.value_reindex_id g₁ ((y.family.mem_total_reindex_id g₁).2 ⟨hfam ▸ hb, hp'⟩) hp']
    exact value_congr h₁ _ _
  · rw [← x.value_reindex_id g₂ ((x.family.mem_total_reindex_id g₂).2 ⟨hb, hp⟩) hp,
      ← y.value_reindex_id g₂ ((y.family.mem_total_reindex_id g₂).2 ⟨hfam ▸ hb, hp'⟩) hp']
    exact value_congr h₂ _ _

/-- Families with fields having the same restriction to the shared interval are the restrictions
of exactly one family with a field over the concatenation. -/
theorem existsUnique_concat (h : IsConcatenation i g₁ g₂ c₁ c₂)
    (x₁ : StructuredFamily (fieldStructure D) m k₁ b)
    (x₂ : StructuredFamily (fieldStructure D) m k₂ b)
    (h₀ : x₁.reindex some c₁ (𝟙 b) = x₂.reindex some c₂ (𝟙 b)) :
    ∃! x : StructuredFamily (fieldStructure D) m k b,
      x.reindex some g₁ (𝟙 b) = x₁ ∧ x.reindex some g₂ (𝟙 b) = x₂ := by
  have h₀' : x₁.family.reindex some c₁ (𝟙 b) = x₂.family.reindex some c₂ (𝟙 b) :=
    congrArg Sigma.fst h₀
  obtain ⟨J, hJ₁, hJ₂⟩ := IntervalGrid.exists_concat h x₁.family.intervals x₂.family.intervals
    (congrArg BordismFamily.intervals h₀')
  obtain ⟨x, -, e⟩ := exists_concat h x₁ x₂ hJ₁ hJ₂
    (fun β p ↦ BordismFamily.mem_part_iff_of_reindex_eq h hJ₁ hJ₂ h₀') fun p hp₁ hp₂ ↦ by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hp₁
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp₂
      have hb₁ := (x₁.family.isBordismFamily β).mem_box p hβ
      have hb₂ := (x₂.family.isBordismFamily γ).mem_box p hγ
      have hm : timeParam p ∈ (x₁.family.intervals.reindex c₁ (𝟙 b)).box := by
        rw [← hJ₁, IntervalGrid.reindex_reindex, Category.comp_id]
        exact J.mem_box_middle h (hJ₁.symm ▸ hb₁) (hJ₂.symm ▸ hb₂)
      have hq₁ : p ∈ (x₁.reindex some c₁ (𝟙 b)).family.total :=
        (x₁.family.mem_total_reindex_id c₁).2 ⟨hm, hp₁⟩
      have hq₂ : p ∈ (x₂.reindex some c₂ (𝟙 b)).family.total := h₀ ▸ hq₁
      rw [← x₁.value_reindex_id c₁ hq₁ hp₁, ← x₂.value_reindex_id c₂ hq₂ hp₂]
      exact value_congr h₀ _ _
  exact ⟨x, e, fun y hy ↦ eq_of_reindex_eq h (hy.1.trans e.1.symm) (hy.2.trans e.2.symm)⟩

end StructuredFamily

end Canon.Bordism
