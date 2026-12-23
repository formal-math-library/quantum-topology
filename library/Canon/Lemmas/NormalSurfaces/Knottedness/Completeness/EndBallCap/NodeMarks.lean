/-
The marks inside the band of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Disc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.PartAgree
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Good

/-!
# The marks inside the band of an end ball

The old lakes of the part of an end ball off the band are a trivial side of the pushed end ball.
Hence their marks make no circle and branch at one vertex at most. Where one comes to the band the
pushed end ball crosses it, seen from both sides, so at most three do.

## Main results

* `IsEndBall.exits_le`, `IsEndColour.no_circle`, `IsEndColour.branch_unique`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop} {h : P.IsEndBall s K b U}
  {N : Finset (Fin (C.cut P).size)}

/-- **At most three marks come to the band.** -/
theorem IsEndBall.exits_le (h : P.IsEndBall s K b U) (hG : C.IsGoodStage)
    (hs : P.IsCoorientation s) :
    Nat.card {d // d ∈ P.innerLakeDarts s b K U N ∧ (C.cut P).mark d = true ∧
      bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) d} ≤ 3 := by
  classical
  have hseam := marksOnSeams_cut hG.marksOnSeams P
  have hcr := h.crossings_pushed_le hG.steady hG.separateCaps hs hG.marksOnSeams
  set T := h.pushed hG.steady hG.separateCaps hs
  let Z := {z : Point T.count // (C.cut P).mark z.1 = true ∧ (C.cut P).kind z.1 = .lake}
  have hsum : (∑ d with (C.cut P).mark d ∧ (C.cut P).kind d = .lake, T.count d) = Nat.card Z := by
    rw [Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin (T.count d))
      (fun d => (C.cut P).mark d = true ∧ (C.cut P).kind d = .lake)), Nat.card_sigma,
      Finset.sum_subtype (F := inferInstance)
        (p := fun d => (C.cut P).mark d = true ∧ (C.cut P).kind d = .lake) _ (by simp)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  let tail : Fin (C.cut P).size → Prop :=
    bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
  let head : Fin (C.cut P).size → Prop :=
    bandEndHead (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
  have hhead : ∀ d, tail d → head ((C.cut P).flip d) := fun d hd => by
    show tail ((C.cut P).flip ((C.cut P).flip d))
    rwa [(C.cut P).flip_flip]
  let E := {d // d ∈ P.innerLakeDarts s b K U N ∧ (C.cut P).mark d = true ∧ tail d}
  let φ : E × Bool → Z := fun z =>
    match z with
    | (z, false) => ⟨(tailPoint (tail := tail) (head := head) z.2.2.2 :
        Point (markCount tail head)), z.2.2.1, (hseam z.1 z.2.2.1).1⟩
    | (z, true) => ⟨(headPoint (tail := tail) (head := head) (hhead _ z.2.2.2) :
        Point (markCount tail head)), by
          refine ((C.cut P).mark_flip _).trans ?_
          exact z.2.2.1, (hseam z.1 z.2.2.1).2⟩
  have hφ : Function.Injective φ := by
    rintro ⟨x, u⟩ ⟨y, v⟩ e
    have e₁ := congrArg Subtype.val e
    cases u <;> cases v
    · exact Prod.ext (Subtype.ext (congrArg Sigma.fst e₁)) rfl
    · exact absurd e₁ (tailPoint_ne_headPoint x.2.2.2 (hhead _ y.2.2.2))
    · exact absurd e₁.symm (tailPoint_ne_headPoint y.2.2.2 (hhead _ x.2.2.2))
    · exact Prod.ext (Subtype.ext ((C.cut P).flip.injective (congrArg Sigma.fst e₁))) rfl
  have hle := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
  rw [crossings, hsum] at hcr
  change Nat.card E ≤ 3
  omega

namespace IsEndColour

variable {hS : C.HasSteadyBridges} {hcap : C.HasSeparateCaps} {hs : P.IsCoorientation s}
  {col : Place (h.pushed hS hcap hs).count → Bool} (hcol : P.IsEndColour h hS hcap hs N col)
include hcol

/-- A marked old lake dart off the band with no point at its tail is a marked tail of the side. -/
theorem isMarkedTail {d : Fin (C.cut P).size} (hd : d ∈ P.innerLakeDarts s b K U N)
    (hm : (C.cut P).mark d = true)
    (ht : ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
      (P.capBand s b K U) d) :
    (h.pushed hS hcap hs).IsMarkedTail col d := by
  classical
  obtain ⟨hN, hold, hband⟩ := Finset.mem_filter.1 hd
  exact ⟨hm, hold.1, (hcol.zero d hN hold).2 ⟨hband, ht⟩⟩

/-- **Away from the band the marks make no circle.** -/
theorem no_circle (hG : C.IsGoodStage) (hN : P.IsEndPart h N) (A : Set (Fin (C.cut P).size))
    (hA : ∀ d ∈ A, d ∈ P.innerLakeDarts s b K U N ∧ (C.cut P).mark d = true ∧
      ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) d ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).boundaryMate d ∈ A)
    (heven : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧
      ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid d e})) : A = ∅ := by
  have hseam := marksOnSeams_cut hG.marksOnSeams P
  refine hcol.isTrivialSide.no_circle A (fun d hd => ?_) fun d hd => ?_
  · obtain ⟨hi, hm, ht, hmate⟩ := hA d hd
    have hne : ∀ x, (C.cut P).kind x = .lake →
        ((C.cut P).unglue h.isUngluable_frontierRegions).kind x ≠ .glued := fun x hx => by
      by_cases hW : x ∈ P.frontierRegions K U
      · rw [kind_unglue_of_mem _ hW]; decide
      · rw [kind_unglue_of_not_mem _ hW, hx]; decide
    rw [boundaryMate_eq_flip (hne _ (hseam d hm).1) (hne _ (hseam d hm).2)] at hmate
    change (C.cut P).flip d ∈ A at hmate
    have hcount : (h.pushed hS hcap hs).count d = 0 := by
      rw [h.count_pushed hS hcap hs]
      exact markCount_eq_zero ht fun e => (hA _ hmate).2.2.1 e
    refine ⟨hcol.isMarkedTail hi hm ht, hcount, _, hmate, (C.cut P).flip_ne d, ?_⟩
    refine Relation.EqvGen.rel _ _ (Or.inl (Place.ext_val rfl ?_))
    simp [reverseGap, hcount]
  · obtain ⟨hi, -, ht, -⟩ := hA d hd
    classical
    obtain ⟨hd', -, hnb⟩ := Finset.mem_filter.1 hi
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right fun _ =>
      (hN.vertexSetoid_iff hS hcap hs hd' hnb ht).symm)]
    exact heven d hd

/-- **Away from the band the marks branch at one vertex at most.** -/
theorem branch_unique (hN : P.IsEndPart h N) (d e : Fin (C.cut P).size)
    (hde : ∀ x ∈ ({d, e} : Finset _), x ∈ P.innerLakeDarts s b K U N ∧ (C.cut P).mark x = true ∧
      ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) x ∧
      3 ≤ Nat.card {y // y ∈ P.innerLakeDarts s b K U N ∧ (C.cut P).mark y = true ∧
        ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid x y}) :
    ((C.cut P).unglue h.isUngluable_frontierRegions).vertexSetoid d e := by
  classical
  have key : ∀ x ∈ ({d, e} : Finset _), (h.pushed hS hcap hs).IsBranch col x := by
    intro x hx
    obtain ⟨hi, hm, ht, h3⟩ := hde x hx
    obtain ⟨hx', -, hnb⟩ := Finset.mem_filter.1 hi
    refine ⟨hcol.isMarkedTail hi hm ht, h3.trans (Nat.card_le_card_of_injective (fun y =>
      ⟨y.1, hcol.isMarkedTail y.2.1 y.2.2.1
          (hN.of_vertexSetoid hS hcap hs hx' hnb ht y.2.2.2).2.2,
        (hN.vertexSetoid_iff hS hcap hs hx' hnb ht).1 y.2.2.2⟩) ?_)⟩
    exact fun a b e => Subtype.ext (congrArg (fun z => z.1) e)
  obtain ⟨hi, -, ht, -⟩ := hde d (Finset.mem_insert_self _ _)
  obtain ⟨hd', -, hnb⟩ := Finset.mem_filter.1 hi
  exact (hN.vertexSetoid_iff hS hcap hs hd' hnb ht).2 (hcol.isTrivialSide.branch_unique d e
    (key d (Finset.mem_insert_self _ _))
    (key e (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

end IsEndColour

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
