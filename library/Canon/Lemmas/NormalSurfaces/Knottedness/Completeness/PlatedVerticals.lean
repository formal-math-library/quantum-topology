/-
The verticals of a product part with plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate
import Canon.Lemmas.NormalSurfaces.Knottedness.LeafNodes
import Canon.Lemmas.NormalSurfaces.Knottedness.RestTable
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier

/-!
# The verticals of a product part with plates

A plate that is glued into a product part along horizontals of it, and only into it, continues
the part: its verticals are the lines between its sides.

## Main results

* `PatternedComplex.IsProductSet.exists_next_eq`: the glued edges of a product part that are no
  verticals follow verticals.
* `PatternedComplex.IsProductSet.isProductSet_verticals`: the verticals with plates.
* `PatternedComplex.IsProductSet.eq_empty_of_glue_notMem_kept`: no frontier with plates when all
  regions that lead out of the part lead to plates.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset

variable {C : PatternedComplex} {V : Finset (Fin C.size)}

namespace IsProductSet

variable (h : C.IsProductSet V)
include h

/-- A glued dart of a product part that is no vertical follows one. -/
theorem exists_next_eq {e : Fin C.size} (he : e ∈ C.productDarts V) (hn : e ∉ V)
    (hk : C.kind e = .glued) : ∃ a ∈ V, e = C.next a := by
  rcases mem_productDarts_iff.1 he with hd | hd | hd
  · exact absurd hd hn
  · exfalso
    have hprev : C.next (C.next (C.next (C.rot e))) = C.flip e :=
      C.next.injective ((h.rim _ hd).trans (C.next_flip e).symm)
    have hl := h.kind_end _ (h.next_next_mem _ hd)
    rw [hprev, C.flip_flip, hk] at hl
    cases hl
  · refine ⟨C.flip (C.rot (C.rot e)), h.flip_mem _ hd, ?_⟩
    rw [C.next_flip, C.rot_rot_rot]

open scoped Classical in
/-- **The verticals of a product part with plates**, when a plate with one receiver in the part
has all receivers in it and none of them is a vertical. -/
theorem isProductSet_verticals {D : C.PlateData}
    (hnot : ∀ i e, D.side i = some e → e ∈ C.productDarts V → e ∉ V)
    (hall : ∀ i k e e', D.side i = some e → e ∈ C.productDarts V → D.succ.SameCycle i k →
      D.side k = some e' → e' ∈ C.productDarts V) :
    (C.plated D).IsProductSet
      ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) := by
  set V' := (D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding with hV'
  have hmem : ∀ w, D.dartNumber w ∈ V' ↔ w ∈ D.verticals V (C.productDarts V) := fun w =>
    mem_map' _
  have hold : ∀ d : D.kept, D.dartNumber (.old d) ∈ V' ↔ d.1 ∈ V := fun d => by
    rw [hmem, D.mem_verticals_old]
  have hside : ∀ i j, D.dartNumber (.side (i, j)) ∈ V' ↔ (j = 1 ∨ j = 3) ∧
      ∃ k, D.succ.SameCycle i k ∧ ∃ d, D.side k = some d ∧ d ∈ C.productDarts V := fun i j => by
    rw [hmem]
    simp [PlateData.verticals]
  have hcover : ∀ i f, D.dartNumber (.cover i f) ∉ V' := fun i f => by
    rw [hmem]
    simp [PlateData.verticals]
  have hcorner : ∀ {i : Fin D.sides} {e : Fin C.size}, D.side i = some e →
      e ∈ C.productDarts V → ∀ j : Fin 4, C.next^[j] e ∈ V ↔ j = 1 ∨ j = 3 := by
    intro i e hi he j
    obtain ⟨a, ha, rfl⟩ := h.exists_next_eq he (hnot i e hi he) (D.side_glued i e hi)
    have h1 : C.next (C.next a) ∈ V := h.next_next_mem a ha
    fin_cases j
    · exact iff_of_false (h.next_not_mem a ha) (by decide)
    · exact iff_of_true h1 (.inl rfl)
    · exact iff_of_false (h.next_not_mem _ h1) (by decide)
    · refine iff_of_true ?_ (.inr rfl)
      show C.next (C.next (C.next (C.next a))) ∈ V
      rwa [h.rim a ha]
  constructor
  all_goals
    intro u hu
    obtain ⟨w, rfl⟩ := D.dartNumber.surjective u
    rcases w with d | ⟨i, j⟩ | ⟨i, f⟩
  · rw [hold] at hu
    rw [PlateData.plated_flip_apply]
    exact (hold _).2 (h.flip_mem _ hu)
  · obtain ⟨hj, k, hk, hd⟩ := (hside i j).1 hu
    rw [PlateData.plated_flip_apply]
    rcases hj with rfl | rfl
    · exact (hside _ _).2 ⟨.inr rfl, k, Perm.sameCycle_apply_left.2 hk, hd⟩
    · exact (hside _ _).2 ⟨.inl rfl, k, Perm.sameCycle_symm_apply_left.2 hk, hd⟩
  · exact absurd hu (hcover i f)
  · rw [hold] at hu
    simp only [PlateData.plated_next_apply, PlateData.plateNext, EmbeddingLike.apply_eq_iff_eq,
      PlateData.PlateDart.old.injEq, Subtype.ext_iff]
    exact h.rim _ hu
  · simp only [PlateData.plated_next_apply, PlateData.plateNext, EmbeddingLike.apply_eq_iff_eq,
      PlateData.PlateDart.side.injEq, Prod.mk.injEq, true_and]
    fin_cases j <;> rfl
  · exact absurd hu (hcover i f)
  · rw [hold] at hu
    simp only [PlateData.plated_next_apply, PlateData.plateNext]
    exact (hold _).2 (h.next_next_mem _ hu)
  · obtain ⟨hj, hk⟩ := (hside i j).1 hu
    simp only [PlateData.plated_next_apply, PlateData.plateNext]
    exact (hside _ _).2 ⟨by rcases hj with rfl | rfl <;> decide, hk⟩
  · exact absurd hu (hcover i f)
  · rw [hold] at hu
    intro hne
    simp only [PlateData.plated_next_apply, PlateData.plateNext, EmbeddingLike.apply_eq_iff_eq,
      PlateData.PlateDart.old.injEq, Subtype.ext_iff] at hne
    exact h.next_next_ne _ hu hne
  · intro hne
    simp only [PlateData.plated_next_apply, PlateData.plateNext, EmbeddingLike.apply_eq_iff_eq,
      PlateData.PlateDart.side.injEq, Prod.mk.injEq, true_and] at hne
    revert hne
    fin_cases j <;> decide
  · exact absurd hu (hcover i f)
  · rw [hold] at hu
    rw [PlateData.plated_next_apply]
    exact fun hm => h.next_not_mem _ hu ((hold _).1 hm)
  · obtain ⟨hj, -⟩ := (hside i j).1 hu
    rw [PlateData.plated_next_apply]
    intro hm
    obtain ⟨hj', -⟩ := (hside i _).1 hm
    rcases hj with rfl | rfl <;> simp at hj'
  · exact absurd hu (hcover i f)
  · rw [hold] at hu
    rw [PlateData.plated_next_apply, PlateData.plated_flip_apply, PlateData.plated_kind_apply]
    exact h.kind_end _ hu
  · obtain ⟨hj, -⟩ := (hside i j).1 hu
    rw [PlateData.plated_next_apply, PlateData.plated_flip_apply, PlateData.plated_kind_apply]
    rcases hj with rfl | rfl <;> rfl
  · exact absurd hu (hcover i f)
  · rw [hold] at hu
    intro hg
    by_cases hx : ∃ x, D.IsCorner x d.1
    · obtain ⟨⟨i, j⟩, hx⟩ := hx
      rw [show d = ⟨d.1, hx.mem⟩ from Subtype.ext rfl, PlateData.plated_glue_apply,
        D.plateGlue_corner hx]
        at hg ⊢
      obtain ⟨e, he, hec⟩ := hx
      rw [D.mem_productDarts_side _ i (.inl ⟨j, rfl⟩)] at hg
      obtain ⟨k, hk, e', he', heV'⟩ := hg
      have heV := hall k i e' e he' heV' hk.symm he
      exact (hside i j).2 ⟨(hcorner he heV j).1 (hec ▸ hu), k, hk, e', he', heV'⟩
    · rw [show d = ⟨d.1, d.2⟩ from rfl, PlateData.plated_glue_apply, D.plateGlue_old d.2 hx] at hg ⊢
      rw [D.mem_productDarts_old] at hg
      exact (hold _).2 (h.glue_mem _ hu hg)
  · obtain ⟨hj, k, hk, e', he', heV'⟩ := (hside i j).1 hu
    intro hg
    rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc⟩ | hnone
    · rw [PlateData.plated_glue_apply, D.plateGlue_side hc] at hg ⊢
      obtain ⟨e, he, hec⟩ := hc
      have heV := hall k i e' e he' heV' hk.symm he
      exact (hold _).2 (hec ▸ (hcorner he heV j).2 hj)
    · rw [PlateData.plated_glue_apply, D.plateGlue_side_none hnone]
      exact hu
  · exact absurd hu (hcover i f)

open scoped Classical in
/-- **The product part with plates has no frontier** when each of its kept darts glued out of it is
glued to a dart that is not kept. -/
theorem eq_empty_of_glue_notMem_kept {D : C.PlateData}
    (hall : ∀ i k e e', D.side i = some e → e ∈ C.productDarts V → D.succ.SameCycle i k →
      D.side k = some e' → e' ∈ C.productDarts V)
    (hfront : ∀ d ∈ C.productDarts V, C.glue d ∉ C.productDarts V → C.glue d ∉ D.kept)
    {W : Finset (Fin (C.plated D).size)}
    (hWspec : ∀ d, d ∈ W ↔ (C.plated D).kind d = .glued ∧
      ¬ (d ∈ (C.plated D).productDarts
            ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ↔
          (C.plated D).glue d ∈ (C.plated D).productDarts
            ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding))) :
    W = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun u hu => ((hWspec u).1 hu).2 ?_
  obtain ⟨w, rfl⟩ := D.dartNumber.surjective u
  have hcorner : ∀ {i : Fin D.sides} {j : Fin 4} {c : Fin C.size} (hx : D.IsCorner (i, j) c),
      D.dartNumber (.old ⟨c, hx.mem⟩) ∈ (C.plated D).productDarts
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ↔
        D.dartNumber (.side (i, j)) ∈ (C.plated D).productDarts
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) := by
    intro i j c hx
    rw [D.mem_productDarts_old, D.mem_productDarts_side _ i (.inl ⟨j, rfl⟩)]
    obtain ⟨e, he, rfl⟩ := hx
    have hn : ∀ (n : ℕ), C.next^[n] e ∈ C.productDarts V ↔ e ∈ C.productDarts V := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', h.next_mem_productDarts_iff, ih]
    refine (hn _).trans ⟨fun heV => ⟨i, .refl _ _, e, he, heV⟩, ?_⟩
    rintro ⟨k, hk, e', he', heV⟩
    exact hall k i e' e he' heV hk.symm he
  rcases w with d | ⟨i, j⟩ | ⟨i, f⟩
  · by_cases hx : ∃ x, D.IsCorner x d.1
    · obtain ⟨⟨i, j⟩, hx⟩ := hx
      rw [show d = ⟨d.1, hx.mem⟩ from Subtype.ext rfl, PlateData.plated_glue_apply,
        D.plateGlue_corner hx]
      exact hcorner hx
    · have hg : C.glue d.1 ∈ D.kept :=
        D.glue_mem _ d.2 fun i e j he hc => hx ⟨(i, j), e, he, hc⟩
      rw [PlateData.plated_glue_apply, D.plateGlue_old d.2 hx, D.mem_productDarts_old,
        D.mem_productDarts_old]
      exact ⟨fun hd => by_contra fun hn => hfront _ hd hn hg, fun hd => by_contra fun hn =>
        hfront _ hd (by rwa [C.glue_glue]) (by rw [C.glue_glue]; exact d.2)⟩
  · rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc⟩ | hnone
    · rw [PlateData.plated_glue_apply, D.plateGlue_side hc]
      exact (hcorner hc).symm
    · rw [PlateData.plated_glue_apply, D.plateGlue_side_none hnone]
  · rw [PlateData.plated_glue_apply]
    rfl

end IsProductSet

end NormalSurfaces.Knottedness.PatternedComplex
