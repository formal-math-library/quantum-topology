/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.ClosedNumbers
import Canon.Lemmas.Skein.MullerBasisProof.Class.Closing
import Canon.Lemmas.Skein.MullerBasisProof.UTurn.Closure

/-!
# The points of closing curves on the sides of the fans

Curves which close arcs of a glued space by strands in the fans meet every side of a triangle of a
fan in at most as many points as strands run through it, and the edge of every boundary side in
exactly as many points as arcs end there.

## Main statements

* `Surface.ClosurePattern.IsClosing.ncard_inter_edgeSet_le`: the sides of the fans.
* `Surface.ClosurePattern.IsClosing.ncard_inter_edgeSet_old`: the boundary sides.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {n m N : ℕ}
  {e : Fin m × Bool ≃ P.End} {δ : Fin n → ℝ → IdealRealization side₀}
  {α : Fin m → ℝ → IdealRealization side₀} {γ : Fin N → ℝ → IdealRealization P.side}
  {β : P.StrandArc → ℝ → ModelTriangle.{u}}

omit [Finite F] hs₀ in
/-- At most `earNum y i` ends of strands lie on the side `i` of the triangle `y` of a fan. -/
theorem ncard_strandSide_le (y : P.Ear) (i : Fin 3) :
    {q : Fin (P.num y.1 - (y.2 : ℕ)) × Bool |
      P.strandSide (⟨y, P.strandEquiv y q.1⟩, q.2) = i}.ncard ≤ P.earNum y i := by
  set M := P.num y.1 - (y.2 : ℕ) with hM
  have hv : ∀ k : Fin M, ((P.strandEquiv y k).1 : ℕ) = P.num y.1 - 1 - k := fun k => rfl
  fin_cases i
  · -- the spine
    calc _ ≤ (range fun t : Fin (M - 1) =>
          ((⟨t, by omega⟩, true) : Fin M × Bool)).ncard := by
          refine ncard_le_ncard ?_ (finite_range _)
          rintro ⟨k, b⟩ hq
          cases b <;> simp only [mem_ofPred_eq, strandSide, Bool.false_eq_true, if_true,
            if_false] at hq
          · exact absurd hq (by decide)
          · split_ifs at hq with hlt
            · rw [hv] at hlt
              exact ⟨⟨k, by omega⟩, rfl⟩
            · exact absurd hq (by decide)
      _ ≤ M - 1 := by
          rw [← Nat.card_coe_set_eq]
          exact (Finite.card_range_le _).trans (le_of_eq (Nat.card_fin _))
      _ = P.earNum y 0 := by simp [earNum, hM]
  · -- the final side
    by_cases hlt : (y.2 : ℕ) < P.num y.1
    · calc _ ≤ ({(⟨M - 1, by omega⟩, true)} : Set (Fin M × Bool)).ncard := by
            refine ncard_le_ncard ?_ (finite_singleton _)
            rintro ⟨k, b⟩ hq
            cases b <;> simp only [mem_ofPred_eq, strandSide, Bool.false_eq_true, if_true,
              if_false] at hq
            · exact absurd hq (by decide)
            · split_ifs at hq with h'
              · exact absurd hq (by decide)
              · rw [hv] at h'
                have hk : k = ⟨M - 1, by omega⟩ := Fin.ext (by
                  have := k.2
                  simp only
                  omega)
                simp [hk]
        _ = P.earNum y 1 := by simp [earNum, hlt]
    · have : IsEmpty (Fin M) := ⟨fun k => by have := k.2; omega⟩
      simp [eq_empty_of_isEmpty]
  · -- the base
    calc _ ≤ (range fun k : Fin M => ((k, false) : Fin M × Bool)).ncard := by
          refine ncard_le_ncard ?_ (finite_range _)
          rintro ⟨k, b⟩ hq
          cases b <;> simp only [mem_ofPred_eq, strandSide, Bool.false_eq_true, if_true,
            if_false] at hq
          · exact ⟨k, rfl⟩
          · split_ifs at hq <;> exact absurd hq (by decide)
      _ ≤ M := by
          rw [← Nat.card_coe_set_eq]
          exact (Finite.card_range_le _).trans (le_of_eq (Nat.card_fin _))
      _ = P.earNum y 2 := by simp [earNum, hM]

namespace IsClosing

/-- The closing curves meet a side of a triangle of a fan at ends of the strands which run
through it. -/
theorem inter_edgeSet_subset_image (hC : P.IsClosing e δ α γ β)
    (hsurj : ∀ e, ∃ f k, side₀ f k = e) (y : P.Ear) (i : Fin 3) :
    (⋃ j, range (γ j)) ∩ (P.triangulation hsurj).edgeSet (P.side (Sum.inr y) i) ⊆
      (fun q : Fin (P.num y.1 - (y.2 : ℕ)) × Bool =>
        P.proj (P.earMap y (β ⟨y, P.strandEquiv y q.1⟩ (endParam q.2)))) ''
        {q | P.strandSide (⟨y, P.strandEquiv y q.1⟩, q.2) = i} := by
  rintro z ⟨hzU, hze⟩
  rw [show P.side (Sum.inr y) i = (P.triangulation hsurj).side (Sum.inr y) i from rfl,
    IdealTriangulation.edgeSet_side] at hze
  obtain ⟨X, hX, rfl⟩ := hze
  set p : ModelTriangle.{u} := IdealRealization.mk modelTriangleSide PUnit.unit X with hp
  have hproj : P.proj (P.earMap y p) = (P.triangulation hsurj).faceMap (Sum.inr y) X := rfl
  have hmem : p ∈ ⋃ k, β ⟨y, P.strandEquiv y k⟩ '' Icc 0 1 := by
    rw [← hC.preimage_ear y]
    change P.proj (P.earMap y p) ∈ ⋃ j, range (γ j)
    rw [hproj]
    exact hzU
  obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
  obtain ⟨x, hx, hxp⟩ := hk
  have hpi : p ∈ ModelTriangle.triangulation.{u}.edgeSet i :=
    (IdealTriangulation.faceMap_mem_edgeSet_side_iff ModelTriangle.triangulation.{u} PUnit.unit
      (IdealTriangulation.side_unit_injective _) i X).2 hX
  have hpb : p ∈ (𝓡∂ 2).boundary ModelTriangle.{u} :=
    IdealTriangulation.edgeSet_subset_boundary (T := ModelTriangle.triangulation.{u})
      ⟨(PUnit.unit, i), rfl, fun q hq =>
        Prod.ext (Subsingleton.elim _ _) (IdealTriangulation.side_unit_injective _ hq)⟩ hpi
  obtain ⟨b, rfl⟩ : ∃ b : Bool, endParam b = x := by
    rcases ((hC.isLoopArcSystem_ear y).mem_boundary_iff k x hx).1 (hxp ▸ hpb) with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  refine ⟨(k, b), ?_, by rw [← hproj, ← hxp]⟩
  by_contra hne
  refine IdealTriangulation.connectedComponentIn_boundary_ne ModelTriangle.triangulation.{u}
    PUnit.unit (IdealTriangulation.side_unit_injective _) hne (hC.mem_edgeSet _ _) hpi ?_
  rw [hxp]

/-- **The sides of the fans.**  The closing curves have at most as many points on a side of a
triangle of a fan as strands run through it. -/
theorem ncard_inter_edgeSet_le (hC : P.IsClosing e δ α γ β) (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    (y : P.Ear) (i : Fin 3) :
    ((⋃ j, range (γ j)) ∩ (P.triangulation hsurj).edgeSet (P.side (Sum.inr y) i)).ncard ≤
      P.earNum y i :=
  (ncard_le_ncard (hC.inter_edgeSet_subset_image hsurj y i) ((Set.toFinite _).image _)).trans
    ((ncard_image_le (Set.toFinite _)).trans (ncard_strandSide_le y i))

/-- **The boundary sides.**  The closing curves have on the edge of a boundary side exactly as
many points as arcs end there. -/
theorem ncard_inter_edgeSet_old (hC : P.IsClosing e δ α γ β)
    (hsurj : ∀ e, ∃ f k, side₀ f k = e) (b : BoundarySide side₀) :
    ((⋃ j, range (γ j)) ∩
      (P.triangulation hsurj).edgeSet (Label.old (side₀ b.1.1 b.1.2))).ncard = P.num b := by
  have hside : P.side (Sum.inr ⟨b, 0⟩) 2 = Label.old (side₀ b.1.1 b.1.2) := by
    simp [side_inr, earSide]
  refine le_antisymm ?_ ?_
  · rw [← hside]
    exact (hC.ncard_inter_edgeSet_le hsurj ⟨b, 0⟩ 2).trans_eq (P.earNum_zero_two b)
  · set f : Fin (P.num b) → IdealRealization P.side := fun i =>
      P.incl (α (e.symm ⟨b, i⟩).1 (endParam (e.symm ⟨b, i⟩).2)) with hf
    have hfi : Function.Injective f := fun i i' h => by
      have hI : ∀ c : Bool, endParam c ∈ Icc (0 : ℝ) 1 := fun c => by
        cases c <;> simp [endParam]
      obtain ⟨hk, hb⟩ :=
        hC.isLoopArcSystem.eq_imp _ _ _ (hI _) _ (hI _) (P.incl_injective h)
      have := e.symm.injective (Prod.ext hk (endParam_injective hb))
      exact eq_of_heq (Sigma.mk.inj this).2
    have hfin : ((⋃ j, range (γ j)) ∩
        (P.triangulation hsurj).edgeSet (Label.old (side₀ b.1.1 b.1.2))).Finite := by
      rw [← hside]
      exact Set.Finite.subset ((Set.toFinite _).image _)
        (hC.inter_edgeSet_subset_image hsurj ⟨b, 0⟩ 2)
    calc P.num b = (range f).ncard := by
          rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hfi, Nat.card_fin]
      _ ≤ _ := by
          refine ncard_le_ncard ?_ hfin
          rintro _ ⟨i, rfl⟩
          have hq := hC.mem_sideSet (e.symm ⟨b, i⟩)
          rw [e.apply_symm_apply] at hq
          obtain ⟨X, hX, hXe⟩ := hq
          refine ⟨?_, ?_⟩
          · rw [← mem_preimage (f := P.incl), hC.preimage_incl]
            exact Or.inr (mem_iUnion.2 ⟨_, endParam _, by
              cases (e.symm ⟨b, i⟩).2 <;> simp [endParam], rfl⟩)
          · simp only [hf, ← hXe]
            exact ⟨Sum.inl b.1.1, b.1.2, X, rfl, hX, rfl⟩

end IsClosing

end Surface.ClosurePattern
