/-
Labellings of the simple objects by Young diagrams with one label renamed.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedLabels
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Permissible

/-!
# Renaming a label of the one-box rule

The one-box rule sees of the labels only which of them are one box apart. So the label that
completes `orthogonalLabels N M` can be any diagram outside this set that is one box away from
`[M - 1, 1 ^ (N - 2)]` and from no other diagram of the set.

* `StatementNotions.isBoxRuleLabelling_comp`: the labels renamed by a permutation.
* `StatementNotions.exists_isBoxRuleLabelling_insert`: one label replaced by another one with the
  same neighbours.
* `StatementNotions.exists_isBoxRuleLabelling_completedLabels`,
  `StatementNotions.exists_isBoxRuleLabelling_union`: the label that completes
  `orthogonalLabels N M`, replaced by any diagram with the same neighbour.
-/

open CategoryTheory MonoidalCategory Limits TubaWenzl YoungDiagram

namespace StatementNotions

section Labelling

variable {C : Type*} [Category C] [HasZeroMorphisms C] [MonoidalCategory C]
  {S T P : Set YoungDiagram} {X : YoungDiagram → C}

/-- **Renaming labels.** Let `σ` be a permutation of the Young diagrams that takes `T` onto `S`,
fixes the empty diagram and the one-box diagram, and for labels in `T` keeps and reflects being
one box apart. Then a labelling by `S` becomes one by `T` when `μ` names the object of `σ μ`. -/
theorem isBoxRuleLabelling_comp (h : IsBoxRuleLabelling S X) (σ : Equiv.Perm YoungDiagram)
    (hσ : ∀ μ, σ μ ∈ S ↔ μ ∈ T) (h₀ : σ ⊥ = ⊥) (h₁ : σ oneBox = oneBox)
    (hadj : ∀ μ ∈ T, ∀ ν ∈ T, (Adjacent (σ μ) (σ ν) ↔ Adjacent μ ν)) :
    IsBoxRuleLabelling T fun μ => X (σ μ) := by
  obtain ⟨hbot, hbox, ⟨u⟩, hsimple, huniq, hrule⟩ := h
  refine ⟨(hσ _).1 (h₀.symm ▸ hbot), (hσ _).1 (h₁.symm ▸ hbox),
    ⟨u ≪≫ eqToIso (congrArg X h₀.symm)⟩, fun μ hμ => hsimple _ ((hσ μ).2 hμ),
    fun Z hZ => ?_, fun μ hμ => ?_⟩
  · obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, hμu⟩ := huniq Z hZ
    refine ⟨σ.symm μ, ⟨(hσ _).1 (by rwa [σ.apply_symm_apply]),
      ⟨e ≪≫ eqToIso (congrArg X (σ.apply_symm_apply μ).symm)⟩⟩, fun ν ⟨hν, hνe⟩ => ?_⟩
    exact σ.eq_symm_apply.2 (hμu _ ⟨(hσ ν).2 hν, hνe⟩)
  · obtain ⟨hb, ⟨e⟩⟩ := hrule _ ((hσ μ).2 hμ)
    let g : {ν // ν ∈ T ∧ Adjacent μ ν} ≃ {ν // ν ∈ S ∧ Adjacent (σ μ) ν} :=
      σ.subtypeEquiv fun ν => ⟨fun hν => ⟨(hσ ν).2 hν.1, (hadj μ hμ ν hν.1).2 hν.2⟩,
        fun hν => ⟨(hσ ν).1 hν.1, (hadj μ hμ ν ((hσ ν).1 hν.1)).1 hν.2⟩⟩
    have hb' : HasBiproduct fun ν : {ν // ν ∈ T ∧ Adjacent μ ν} => X (σ ν.1) :=
      ⟨⟨⟨(getBiproductData fun ν : {ν // ν ∈ S ∧ Adjacent (σ μ) ν} => X ν.1).bicone.whisker g,
        (Bicone.whiskerIsBilimitIff _ g).symm (getBiproductData _).isBilimit⟩⟩⟩
    exact ⟨hb', ⟨whiskerLeftIso _ (eqToIso (congrArg X h₁)) ≪≫ e ≪≫
      (biproduct.whiskerEquiv g fun ν => Iso.refl (X (σ ν.1))).symm⟩⟩

/-- **Replacing one label.** Let the set `P` contain the empty diagram and the one-box diagram, and
let `κ`, `lam` be diagrams outside `P` that are one box away from the same diagrams of `P`. Then
a labelling by `P` and `κ` becomes one by `P` and `lam`, with the same objects at the diagrams
of `P`. -/
theorem exists_isBoxRuleLabelling_insert {κ lam : YoungDiagram} (h₀ : ⊥ ∈ P) (h₁ : oneBox ∈ P)
    (hκ : κ ∉ P) (hlam : lam ∉ P) (hadj : ∀ μ ∈ P, (Adjacent μ κ ↔ Adjacent μ lam))
    (h : IsBoxRuleLabelling (insert κ P) X) :
    ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (insert lam P) Y ∧ ∀ μ ∈ P, Y μ = X μ := by
  classical
  have hfix : ∀ μ ∈ P, Equiv.swap κ lam μ = μ := fun μ hμ =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hκ (e ▸ hμ)) fun e => hlam (e ▸ hμ)
  have hsymm : ∀ μ ν, (Adjacent μ ν ↔ Adjacent ν μ) := fun μ ν => or_comm
  have hirrefl : ∀ μ, ¬Adjacent μ μ := fun μ h => by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  refine ⟨fun μ => X (Equiv.swap κ lam μ), isBoxRuleLabelling_comp h _ (fun μ => ?_)
    (hfix _ h₀) (hfix _ h₁) ?_, fun μ hμ => congrArg X (hfix μ hμ)⟩
  · constructor
    · rintro (e | hμ)
      · exact Or.inl (by rw [← Equiv.swap_apply_self κ lam μ, e, Equiv.swap_apply_left])
      · exact Or.inr (by rwa [← Equiv.swap_apply_self κ lam μ, hfix _ hμ])
    · rintro (rfl | hμ)
      · exact Or.inl (Equiv.swap_apply_right _ _)
      · exact Or.inr ((hfix μ hμ).symm ▸ hμ)
  · rintro μ (rfl | hμ) ν (rfl | hν)
    · simp only [hirrefl]
    · rw [Equiv.swap_apply_right, hfix ν hν, hsymm, hadj ν hν, hsymm]
    · rw [Equiv.swap_apply_right, hfix μ hμ, hadj μ hμ]
    · rw [hfix μ hμ, hfix ν hν]

end Labelling

variable {N M : ℕ}

/-- Being one box apart in terms of the covering relation of Young's lattice. -/
theorem adjacent_iff_covBy {μ ν : YoungDiagram} : Adjacent μ ν ↔ μ ⋖ ν ∨ ν ⋖ μ :=
  (or_congr covBy_iff covBy_iff).symm

/-- Among the diagrams of `orthogonalLabels N M` the missing label `[M - 1, 2, 1 ^ (N - 3)]` is one
box away from `[M - 1, 1 ^ (N - 2)]` alone, given here by the lengths of its first two rows and its
first column. -/
theorem adjacent_extraLabel_iff_lengths (hN : 3 ≤ N) (hM : 3 ≤ M) {μ : YoungDiagram}
    (hμ : μ ∈ orthogonalLabels N M) : Adjacent μ (extraLabel N M) ↔
      μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 1 ∧ μ.colLen 0 = N - 1 := by
  have h : Adjacent μ (extraLabel N M) ↔ μ = hookShape (M - 2) (N - 2) := by
    rw [← adjacent_extraLabel_iff hN hM]
    exact ⟨fun h => ⟨orthogonalLabels_subset_completedLabels N M hμ, h.symm⟩, fun h => h.2.symm⟩
  rw [h]
  refine ⟨fun e => ?_, fun ⟨h0, h1, h2⟩ => YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)⟩
  · rw [e, rowLen_zero_hookShape, rowLen_one_hookShape, colLen_zero_hookShape]
    omega
  · rw [mem_cells, mem_cells, mem_hookShape]
    rcases i with _ | i
    · rw [mem_iff_lt_rowLen, h0]
      omega
    rcases j with _ | j
    · rw [mem_iff_lt_colLen, h2]
      omega
    · refine iff_of_false (fun h => ?_) (by omega)
      have := mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.le_add_left 1 i) (Nat.le_add_left 1 j) h)
      omega

/-- With both bounds at least three, `orthogonalLabels N M` contains every diagram with at most
three boxes. -/
theorem mem_orthogonalLabels_of_card_le_three (hN : 3 ≤ N) (hM : 3 ≤ M) {μ : YoungDiagram}
    (hμ : μ.card ≤ 3) : μ ∈ orthogonalLabels N M := by
  have h := colLen_add_colLen_le μ.transpose
  rw [colLen_transpose, colLen_transpose, card_transpose] at h
  exact ⟨((colLen_add_colLen_le μ).trans hμ).trans hN, (h.trans hμ).trans hM⟩

section Completed

variable {C : Type*} [Category C] [HasZeroMorphisms C] [MonoidalCategory C]
  {X : YoungDiagram → C} {κ : YoungDiagram}

/-- **The name of the added label does not matter.** Let `κ` be a diagram outside
`orthogonalLabels N M` that is one box away from `[M - 1, 1 ^ (N - 2)]` and from no other diagram
of this set. A category labelled by this set and `κ` is labelled by `TubaWenzl.completedLabels N M`
too, with the same objects at the diagrams of `orthogonalLabels N M`. -/
theorem exists_isBoxRuleLabelling_completedLabels (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hκ : κ ∉ orthogonalLabels N M)
    (hadj : ∀ μ ∈ orthogonalLabels N M, (μ ⋖ κ ∨ κ ⋖ μ ↔
      μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 1 ∧ μ.colLen 0 = N - 1))
    (h : IsBoxRuleLabelling (orthogonalLabels N M ∪ {κ}) X) :
    ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (completedLabels N M) Y ∧
      ∀ μ ∈ orthogonalLabels N M, Y μ = X μ := by
  rw [Set.union_singleton] at h
  rw [completedLabels_eq_insert hN hM]
  exact exists_isBoxRuleLabelling_insert (mem_orthogonalLabels_of_card_le_three hN hM (by decide))
    (mem_orthogonalLabels_of_card_le_three hN hM (by decide)) hκ (extraLabel_notMem hN)
    (fun μ hμ => adjacent_iff_covBy.trans <| (hadj μ hμ).trans
      (adjacent_extraLabel_iff_lengths hN hM hμ).symm) h

/-- The converse of `exists_isBoxRuleLabelling_completedLabels`: a category labelled by
`TubaWenzl.completedLabels N M` is labelled by `orthogonalLabels N M` and `κ` too. -/
theorem exists_isBoxRuleLabelling_union (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hκ : κ ∉ orthogonalLabels N M)
    (hadj : ∀ μ ∈ orthogonalLabels N M, (μ ⋖ κ ∨ κ ⋖ μ ↔
      μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 1 ∧ μ.colLen 0 = N - 1))
    (h : IsBoxRuleLabelling (completedLabels N M) X) :
    ∃ Y : YoungDiagram → C, IsBoxRuleLabelling (orthogonalLabels N M ∪ {κ}) Y ∧
      ∀ μ ∈ orthogonalLabels N M, Y μ = X μ := by
  rw [completedLabels_eq_insert hN hM] at h
  rw [Set.union_singleton]
  exact exists_isBoxRuleLabelling_insert (mem_orthogonalLabels_of_card_le_three hN hM (by decide))
    (mem_orthogonalLabels_of_card_le_three hN hM (by decide)) (extraLabel_notMem hN) hκ
    (fun μ hμ => (adjacent_extraLabel_iff_lengths hN hM hμ).trans <|
      (hadj μ hμ).symm.trans adjacent_iff_covBy.symm) h

end Completed

end StatementNotions
