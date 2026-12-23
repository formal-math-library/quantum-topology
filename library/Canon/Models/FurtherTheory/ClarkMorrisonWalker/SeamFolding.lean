/-
Surfaces with few seams on each region.
-/
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.GenusTransfer

/-!
# Folding seams

Merging seams as long as two of them have sides of one kind on one region, one comes to a surface
in which at most one fringe points into each region and at most one points out of it.

## Main results

* `FurtherTheory.Fringe.exists_merge`: one merge, with the seams and regions that it joins.
* `FurtherTheory.Fringe.exists_folded`: all of them.
-/

noncomputable section

open scoped Classical

open CategoryTheory Sum Function Relation ClarkMorrisonWalker LocalPicture DisorientedSurface

namespace FurtherTheory.Fringe

open SeamMerge

variable {S T : DisorientedSmoothing} [IsEmpty (EndMark S T)]

/-- A surface in which two seams are merged. -/
theorem exists_merge {Y : DisorientedSurface S T} (hd : ∀ r, Y.dots r = 0) (b : Bool)
    {z : Bool → Y.Seam} (hz : z true ≠ z false)
    (hr : Y.regionOf (inr (inr (z true, b))) = Y.regionOf (inr (inr (z false, b)))) :
    ∃ (M : DisorientedSurface S T) (φ : Y.Seam → M.Seam) (κ : Y.Region → M.Region),
      Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk M) ∧
        (∀ r, M.dots r = 0) ∧ Surjective φ ∧ Surjective κ ∧ φ (z true) = φ (z false) ∧
          ∀ p, M.regionOf (Sum.map id (Sum.map id (Prod.map φ id)) p) = κ (Y.regionOf p) := by
  have hT : IsEmpty T.Mark := ⟨fun m => isEmptyElim (α := EndMark S T) (inr m)⟩
  let _ : Fintype Y.Region := Fintype.ofFinite _
  have h₁ : ((cut Y b z hz hr).comp ((picture b).insertPicture T)).IsHomeomorphic Y :=
    cut_comp_picture Y b z hz hr b (M := Y) id id id id (fun _ => rfl) (fun _ => rfl) (.inl rfl) hr
      (fun _ => .inl rfl) (fun _ => .inl rfl) (fun p => by rcases p with c | c | x <;> rfl)
      (fun q => by rw [sum_ite_id]; exact (add_sub_cancel_right _ _).symm)
      fun q => (sum_ite_id _ _).symm
  have hs := seam_joined Y b z hz hr !b
  have hr' := region_joined Y b z hz hr !b
  refine ⟨(cut Y b z hz hr).comp ((picture !b).insertPicture T), fun w => Quot.mk _ (inl w),
    fun r => Quot.mk _ (inl r), ?_, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · cases b
    exacts [.symm _ _ (Pair.turn.related (.rfl' _) h₁),
      Pair.turn.related h₁ (.rfl' _)]
  · refine (congrArg (fun d => fiberSum d _ r) (funext fun x => ?_)).trans (fiberSum_zero _ r)
    rcases x with x | (x | x)
    exacts [hd x, rfl, rfl]
  · rintro ⟨w | m | s⟩
    exacts [⟨w, rfl⟩, hT.elim m, ⟨_, hs (inl s)⟩]
  · rintro ⟨x | (c | x) | (_ | s)⟩
    · exact ⟨x, rfl⟩
    · exact ⟨_, Quot.sound (.inl ⟨inl c, rfl, rfl⟩)⟩
    · exact hT.elim (inl x.1)
    · exact ⟨_, (hr' (inl true) !b).trans
        (congrArg (fun o => Quot.mk _ (inr (inr o))) (if_pos rfl))⟩
    · exact ⟨_, (hr' (inl s) b).trans (congrArg (fun o => Quot.mk _ (inr (inr o)))
        (if_neg (Bool.not_ne_self b).symm))⟩
  · refine (hs (inl true)).trans (Eq.trans ?_ (hs (inr b)).symm |>.trans ?_)
    · cases b <;> rfl
    · cases b <;> rfl
  · rintro (c | c | w)
    exacts [rfl, (Quot.sound (.inl ⟨inl c, rfl, rfl⟩)).symm, rfl]

/-- **Seams folded**: fringe moves lead to a surface in which no region has two seams whose fringes
point into it, nor two whose fringes point out of it. -/
theorem exists_folded (Y : DisorientedSurface S T) (hd : ∀ r, Y.dots r = 0) :
    ∃ (M : DisorientedSurface S T) (φ : Y.Seam → M.Seam) (κ : Y.Region → M.Region),
      Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk M) ∧
        (∀ r, M.dots r = 0) ∧ Surjective φ ∧ Surjective κ ∧
          (∀ p, M.regionOf (Sum.map id (Sum.map id (Prod.map φ id)) p) = κ (Y.regionOf p)) ∧
            ∀ b, Injective fun w => M.regionOf (inr (inr (w, b))) := by
  induction hn : Nat.card Y.Seam using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
    by_cases h : ∀ b, Injective fun w => Y.regionOf (inr (inr (w, b)))
    · exact ⟨Y, id, id, .refl _, hd, surjective_id, surjective_id,
        fun p => by rcases p with c | c | w <;> rfl, h⟩
    simp only [Injective, not_forall] at h
    obtain ⟨b, w, w', hr, hw⟩ := h
    obtain ⟨M, φ, κ, hM, hd', hφ, hκ, hz, hp⟩ :=
      exists_merge hd b (z := fun s => bif s then w else w') hw hr
    let _ : Fintype Y.Seam := Fintype.ofFinite _
    let _ : Fintype M.Seam := Fintype.ofFinite _
    have hlt : Nat.card M.Seam < n := by
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_surjective_not_injective φ hφ fun h => hw (h hz)
    obtain ⟨N, φ', κ', hN, hd'', hφ', hκ', hp', hi⟩ := ih _ hlt M hd' rfl
    refine ⟨N, φ' ∘ φ, κ' ∘ κ, .trans _ _ _ hM hN, hd'', hφ'.comp hφ, hκ'.comp hκ, fun p => ?_, hi⟩
    rw [comp_apply, ← hp, ← hp']
    rcases p with c | c | w <;> rfl

end FurtherTheory.Fringe
