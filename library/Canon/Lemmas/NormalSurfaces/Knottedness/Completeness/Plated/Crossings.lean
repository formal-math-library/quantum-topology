/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackFaces

/-!
# The crossings of a glued pattern

A pattern pushed into the parts crosses the marks as often as the pattern of the plated complex: a
marked lake dart of a part is on the rim, over an edge of the plate with that mark, and of such a
path only the end edge with all the points of its edge has points.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.IsLift.crossings_eq`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements.IsLift

open Equiv

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D} {R : S.Refinements}
  {P : (C.plated D).Pattern} {hP g : Place P.count → ℤ} {Q : ∀ k, (S.part k).Pattern}
  {H G : ∀ k, Place (Q k).count → ℤ} {T : C.Pattern} (hT : R.IsLift P hP g Q H G T)
include hT

omit hT in
/-- A path has the end edge that carries the points. -/
theorem exists_segDart {k : Fin S.count} {a : Fin (C.plated D).size} (ha : R.cell k a) :
    ∃ x ∈ R.path k a, IsRefinement.segDart (R.path k) a = some x := by
  have hne := (R.isRefinement k).path_ne_nil a ha
  unfold IsRefinement.segDart
  split
  · exact ⟨_, List.head_mem hne, List.head?_eq_some_head hne⟩
  · exact ⟨_, List.getLast_mem hne, List.getLast?_eq_some_getLast hne⟩

/-- A marked dart of a part with points is the end edge over a marked lake with those points. -/
theorem exists_owner_of_mark {k : Fin S.count} {x : Fin (S.part k).size}
    (hx : (S.part k).IsOffChain (S.out k) x) (hm : C.mark (S.emb k x) = true)
    (hne : T.count (S.emb k x) ≠ 0) :
    ∃ a, R.cell k a ∧ IsRefinement.segDart (R.path k) a = some x ∧ R.below (S.emb k x) = a ∧
      (C.plated D).kind a = .lake ∧ (C.plated D).mark a = true ∧
      P.count a = T.count (S.emb k x) := by
  obtain ⟨a, ha, hxa⟩ := R.isRim_of_mark k x hx hm
  have hmark : (C.plated D).mark a = true := by
    by_cases hq : (S.part k).boundaryMate x ∈ (S.part k).quadDarts (S.out k)
    · obtain ⟨hc, hp⟩ := R.path_exitImage ⟨hx, hq⟩
      have hv : S.IsVisible (S.emb k x) :=
        ⟨by rw [S.kind_emb_of_isOffChain hx]; decide, .inr ⟨k, x, ⟨hx, hq⟩, rfl⟩⟩
      rw [(R.isRefinement k).eq_of_mem_path a _ ha hc x hxa (by simp [hp]), ← S.outside_emb,
        S.mark_outside hv, hm]
    · rw [← R.mark_path k a ha x hxa hx ⟨(S.shape k).kind_mate x hx.1, hq⟩, hm]
  have hcount : T.count (S.emb k x) =
      if IsRefinement.segDart (R.path k) a = some x then P.count a else 0 := by
    rw [hT.glued.count_emb, (hT.pushed k).count_lake x hx.1,
      (R.isRefinement k).refCount_rim ha hxa]
  split_ifs at hcount with hs
  · exact ⟨a, ha, hs, R.below_emb ha hxa, R.kind_owner ha hx hxa, hmark, hcount.symm⟩
  · exact absurd hcount hne

/-- **The glued pattern crosses as often as the pattern of the plated complex.** -/
theorem crossings_eq : T.crossings = P.crossings := by
  classical
  unfold Pattern.crossings
  congr 1
  refine Finset.sum_bij_ne_zero (fun d _ _ => R.below d) ?_ ?_ ?_ ?_
  · intro d hd hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rcases lake_cases S hd.2 with hk | ⟨k, x, hx, rfl⟩
    · rw [R.below_of_mem hk, S.mark_old hk, S.kind_old hk]
      exact hd
    · obtain ⟨a, -, -, e, hkind, hmark, -⟩ := hT.exists_owner_of_mark hx hd.1 hne
      exact e ▸ ⟨hmark, hkind⟩
  · intro d hd hne d' hd' hne' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
    rcases lake_cases S hd.2 with hk | ⟨k, x, hx, rfl⟩ <;>
      rcases lake_cases S hd'.2 with hk' | ⟨k', x', hx', rfl⟩
    · rw [R.below_of_mem hk, R.below_of_mem hk'] at h
      exact S.old_inj hk hk' h
    · obtain ⟨a, ha, -, e, -⟩ := hT.exists_owner_of_mark hx' hd'.1 hne'
      rw [R.below_of_mem hk, e] at h
      exact absurd (h ▸ ha) (R.not_cell_old k' d hk)
    · obtain ⟨a, ha, -, e, -⟩ := hT.exists_owner_of_mark hx hd.1 hne
      rw [R.below_of_mem hk', e] at h
      exact absurd (h ▸ ha) (R.not_cell_old k d' hk')
    · obtain ⟨a, ha, hs, e, -⟩ := hT.exists_owner_of_mark hx hd.1 hne
      obtain ⟨a', ha', hs', e', -⟩ := hT.exists_owner_of_mark hx' hd'.1 hne'
      obtain rfl : a = a' := e.symm.trans (h.trans e')
      obtain rfl := R.eq_of_cell k k' a ha ha'
      rw [Option.some.inj (hs.symm.trans hs')]
  · intro b hb hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    by_cases ho : ∃ d ∈ D.kept, S.old d = b
    · obtain ⟨d, hd, rfl⟩ := ho
      rw [S.mark_old hd, S.kind_old hd] at hb
      rw [hT.glued.count_old d hd] at hne
      exact ⟨d, hb, hne, R.below_of_mem hd⟩
    obtain ⟨k, hc⟩ := R.exists_cell b fun d hd e => ho ⟨d, hd, e⟩
    obtain ⟨x, hxb, hs⟩ := exists_segDart hc
    have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => by
      obtain ⟨hc', hp⟩ := R.path_across k x hq
      have e := (R.isRefinement k).eq_of_mem_path b _ hc hc' x hxb (by simp [hp])
      rw [e, (R.face_quad hq).2.2] at hb
      exact RegionKind.noConfusion hb.2
    have hx : (S.part k).IsOffChain (S.out k) x :=
      ⟨(R.isRefinement k).kind_path b hc x hxb, hq⟩
    have hm : C.mark (S.emb k x) = true := by
      by_cases hq' : (S.part k).boundaryMate x ∈ (S.part k).quadDarts (S.out k)
      · obtain ⟨hc', hp⟩ := R.path_exitImage ⟨hx, hq'⟩
        have e := (R.isRefinement k).eq_of_mem_path b _ hc hc' x hxb (by simp [hp])
        rw [e, (S.exitImage_spec k ⟨hx, hq'⟩).2.1] at hb
        exact Bool.noConfusion hb.1
      · rw [R.mark_path k b hc x hxb hx ⟨(S.shape k).kind_mate x hx.1, hq'⟩, hb.1]
    refine ⟨S.emb k x, ⟨hm, S.kind_emb_of_isOffChain hx⟩, ?_, R.below_emb hc hxb⟩
    rwa [hT.glued.count_emb, (hT.pushed k).count_lake x hx.1,
      (R.isRefinement k).refCount_rim hc hxb, if_pos hs]
  · intro d hd hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rcases lake_cases S hd.2 with hk | ⟨k, x, hx, rfl⟩
    · rw [R.below_of_mem hk, hT.glued.count_old d hk]
    · obtain ⟨a, -, -, e, -, -, hcount⟩ := hT.exists_owner_of_mark hx hd.1 hne
      rw [e, hcount]

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements.IsLift
