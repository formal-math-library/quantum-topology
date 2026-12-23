/-
Parts of arcs.
-/
import Canon.Lemmas.Jordan.ArcChain

/-!
# Parts of arcs

An arc without its end points, or without one of them, is connected and dense in the arc, and an
inner point cuts the arc into two arcs.
-/

open Set

namespace Jordan

variable {X : Type*} [TopologicalSpace X] {A : Set X} {p q : X}

/-- An arc without its end points is connected, and its closure contains the arc. -/
theorem IsArc.isPreconnected_sdiff_pair (h : IsArc A p q) :
    IsPreconnected (A \ {p, q}) ∧ A ⊆ closure (A \ {p, q}) := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have he : γ '' Icc 0 1 \ {γ 0, γ 1} = γ '' Ioo 0 1 := by
    rw [← image_pair, ← hinj.image_sdiff_subset (pair_subset h0 h1), Icc_sdiff_both]
  rw [he]
  refine ⟨isPreconnected_Ioo.image γ (hγ.mono Ioo_subset_Icc_self), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ((hγ t ht).mono Ioo_subset_Icc_self).mem_closure_image ?_
  rwa [closure_Ioo zero_ne_one]

/-- An arc without its last point is connected. -/
theorem IsArc.isPreconnected_sdiff_singleton (h : IsArc A p q) : IsPreconnected (A \ {q}) :=
  h.isPreconnected_sdiff_pair.1.subset_closure
    (sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_insert_of_mem _ rfl)))
    (sdiff_subset.trans h.isPreconnected_sdiff_pair.2)

/-- An inner point cuts an arc into two arcs that meet in this point only. -/
theorem IsArc.exists_isArc_isArc (h : IsArc A p q) {x : X} (hx : x ∈ A) (hxp : x ≠ p)
    (hxq : x ≠ q) :
    ∃ A₁ A₂, IsArc A₁ p x ∧ IsArc A₂ x q ∧ A₁ ∪ A₂ = A ∧ A₁ ∩ A₂ = {x} := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := hx
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => hxp (by rw [← h])
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => hxq (by rw [h])
  have hs₁ : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have hs₂ : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.1 le_rfl
  refine ⟨γ '' Icc 0 t, γ '' Icc t 1, IsArc.of_Icc ht0 (hγ.mono hs₁) (hinj.mono hs₁),
    IsArc.of_Icc ht1 (hγ.mono hs₂) (hinj.mono hs₂), ?_, ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
  · rw [← hinj.image_inter hs₁ hs₂, Icc_inter_Icc_eq_singleton ht.1 ht.2, image_singleton]

end Jordan
