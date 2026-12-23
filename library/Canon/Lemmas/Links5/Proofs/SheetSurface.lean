/-
The surface parallel to one side of a cut draws the surface that was cut along.
-/
import Canon.Lemmas.Links5.Proofs.PushoffCurve
import Canon.Lemmas.NormalSurfaces.Knottedness.SheetSide

/-!
# One side of a cut

A complex cut along a two-sided surface has two copies of the surface in its boundary. The surface
parallel to one of them has the points and arcs of the surface itself.

## Main definitions

* `Links5.sheetPoint`: the points of the parallel surface.

## Main results

* `Links5.exists_drawsPattern_of_sheetLakes`: it draws the surface.
-/

open Equiv Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- The points of the surface parallel to one side of the cut. -/
noncomputable def sheetPoint (hs : P.IsCoorientation s) (b : Bool) (p : Point P.count) :
    Point (pushoff (hs.isLakeSheet_sheetLakes (b := b)).pushable).count :=
  if hp : s p = b then headPoint ((isHeadMark_sheetLakes_of_lt p.2.castSucc p.2.2).2 hp)
  else tailPoint ((isTailMark_sheetLakes_succ hs p.2).2 hp)

variable (hs : P.IsCoorientation s) {b : Bool} {p : Point P.count}

/-- The points before the surface. -/
theorem sheetPoint_of_eq (hp : s p = b) : sheetPoint hs b p =
    headPoint ((isHeadMark_sheetLakes_of_lt p.2.castSucc p.2.2).2 hp) := dif_pos hp

/-- The points after the surface. -/
theorem sheetPoint_of_ne (hp : ¬ s p = b) : sheetPoint hs b p =
    tailPoint ((isTailMark_sheetLakes_succ hs p.2).2 hp) := dif_neg hp

/-- The parallel surface has the arcs of the surface. -/
theorem sheetPoint_arc (p : Point P.count) : sheetPoint hs b (P.arc p) =
    (pushoff (hs.isLakeSheet_sheetLakes (b := b)).pushable).arc (sheetPoint hs b p) := by
  suffices key : ∀ p, s p = b → sheetPoint hs b p =
      (pushoff (hs.isLakeSheet_sheetLakes (b := b)).pushable).arc (sheetPoint hs b (P.arc p)) by
    by_cases hp : s p = b
    · rw [key p hp, Pattern.arc_arc]
    · have := key (P.arc p) (by rw [hs.arc]; revert hp; cases s p <;> cases b <;> simp)
      rwa [P.arc_arc] at this
  intro p hp
  have hp' : ¬ s (P.arc p) = b := by rw [hs.arc, hp]; cases b <;> simp
  have hhead := (isHeadMark_sheetLakes_of_lt p.2.castSucc p.2.2).2 hp
  have htail := (isTailMark_sheetLakes_succ hs (P.arc p).2).2 hp'
  rw [sheetPoint_of_eq hs hp, sheetPoint_of_ne hs hp']
  obtain ⟨e, he, hnext, hor⟩ := exists_tailPoint (hs.isLakeSheet_sheetLakes (b := b)).pushable
    (headPoint hhead)
  have hnext' : IsNextOff (P.sheetLakes s b) (cutEquiv P (.seg (P.gapBefore p)))
      (cutEquiv P (.seg (P.arc p).place)) := by
    have h₁ : (C.cut P).next (cutEquiv P (.seg (P.gapBefore p))) = cutEquiv P (.along p) := by
      rw [cut_next, P.cutNext_seg_eq_along rfl rfl]
    refine ⟨1, ?_, htail.2.1, fun i hi => ?_⟩
    · rw [pow_succ, pow_one, Perm.mul_apply, h₁, cut_next]
      rfl
    · obtain rfl : i = 0 := by omega
      rw [pow_one, h₁, cut_flip]
      exact mem_sheetLakes.2 hp
  have hm : (!markSide (headPoint (tail := IsTailMark (P.sheetLakes s b)) hhead)) = true :=
    congrArg _ (markSide_headPoint hhead)
  rw [if_pos hm] at hnext
  obtain rfl := hnext.eq hnext'
  exact hor.resolve_left fun h => tailPoint_ne_headPoint he hhead h.symm

/-- The segments of the points of the parallel surface. -/
theorem fst_sheetPoint (p : Point P.count) : (sheetPoint hs b p).1 =
    cutEquiv P (.seg ⟨p.1, if s p = b then p.2.castSucc else p.2.succ⟩) := by
  by_cases hp : s p = b
  · rw [sheetPoint_of_eq hs hp, if_pos hp]
    rfl
  · rw [sheetPoint_of_ne hs hp, if_neg hp]
    rfl

/-- The parallel surface has the points of the surface. -/
theorem sheetPoint_bijective : Function.Bijective (sheetPoint hs b) := by
  refine ⟨fun p q h => ?_, fun z => ?_⟩
  · have h₁ := congrArg Sigma.fst h
    rw [fst_sheetPoint, fst_sheetPoint] at h₁
    have h₁ := CutDart.seg.inj ((cutEquiv P).injective h₁)
    by_cases hp : s p = b <;> by_cases hq : s q = b
    · rw [if_pos hp, if_pos hq] at h₁
      have e := P.gapBefore_eq_iff.1 (show P.gapBefore p = P.gapBefore q from h₁)
      exact Point.ext_val e.1 e.2
    · rw [sheetPoint_of_eq hs hp, sheetPoint_of_ne hs hq] at h
      exact (tailPoint_ne_headPoint _ _ h.symm).elim
    · rw [sheetPoint_of_ne hs hp, sheetPoint_of_eq hs hq] at h
      exact (tailPoint_ne_headPoint _ _ h).elim
    · rw [if_neg hp, if_neg hq] at h₁
      exact Pattern.place_injective h₁
  · obtain ⟨⟨⟨d, i⟩, a⟩, hx⟩ := (isOnSegments_pushoff_sheetLakes (b := b) hs).segPoint_surjective z
    have hz : z.1 = cutEquiv P (.seg ⟨d, i⟩) := congrArg Sigma.fst hx.symm
    rcases eq_tailPoint_or_headPoint z with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · obtain rfl : e = _ := hz
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun h : i = 0 =>
        not_isTailMark_sheetLakes_zero (b := b) hs d (h ▸ he)
      exact ⟨⟨d, j⟩, sheetPoint_of_ne hs ((isTailMark_sheetLakes_succ hs j).1 he)⟩
    · obtain rfl : e = _ := hz
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h : i = Fin.last _ =>
        not_isHeadMark_sheetLakes_last d (h ▸ he)
      exact ⟨⟨d, j⟩, sheetPoint_of_eq hs ((isHeadMark_sheetLakes_of_lt j.castSucc j.2).1 he)⟩

/-- **The parallel surface draws the surface.** -/
theorem exists_drawsPattern_of_sheetLakes {R : Type*} [TopologicalSpace R]
    {edge : Fin (C.cut P).size → Ico (0 : ℝ) 1 → R} {T : Set R}
    {t : Point (pushoff (hs.isLakeSheet_sheetLakes (b := b)).pushable).count → Ico (0 : ℝ) 1}
    (h : DrawsPattern edge T _ t) : ∃ t', DrawsPattern (oldEdge P edge) T P t' := by
  refine ⟨_, h.of_segments (sheetPoint_bijective hs) (fst_sheetPoint hs) (fun u w h₁ h₂ => ?_)
    (sheetPoint_arc hs)⟩
  have key : ∀ p : Point P.count, (if s p = b then p.2.castSucc else p.2.succ).1 =
      if s p = b then p.2.1 else p.2.1 + 1 := fun p => by split_ifs <;> rfl
  rw [key, key]
  by_cases hu : s u = b
  · rw [if_pos hu]
    split_ifs <;> omega
  by_cases hw : s w = b
  · rw [if_neg hu, if_pos hw]
    refine (Nat.succ_le_of_lt h₂).lt_or_eq.imp_right fun e => ⟨e, ?_⟩
    have h0 : (sheetPoint hs b u).2.1 = 0 := by rw [sheetPoint_of_ne hs hu]; rfl
    have h₃ : (sheetPoint hs b u).1 = (sheetPoint hs b w).1 := by
      rw [fst_sheetPoint, fst_sheetPoint, if_neg hu, if_pos hw]
      exact congrArg (fun x => cutEquiv P (.seg x)) (Place.ext_val h₁ e)
    refine h0.trans_lt (Nat.pos_of_ne_zero fun h0' => h₂.ne ?_)
    exact congrArg (fun p : Point P.count => p.2.1)
      ((sheetPoint_bijective hs).1 (Point.ext_val h₃ (h0.trans h0'.symm)))
  · rw [if_neg hu, if_neg hw]
    omega

end Links5
