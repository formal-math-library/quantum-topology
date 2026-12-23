/-
One half of the compressed sheet of a least surface is light.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CompressedClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SheetHalf
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftCost
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffCost

/-!
# The light half of a compressed sheet

The surface parallel to a side of the cut along a least surface and to two copies of a disc on it,
lifted twice, has the class of the least surface up to sign and a key at most its measure plus
twice the crossings of the disc less eight. Its non-null parts cost at least as much as the least
surface, so the compressed set is not connected, and the other half has key at most twice the
crossings less eight.

## Main definitions

* `PatternedComplex.Pattern.doubleLiftCount`: signed numbers of a surface lifted twice.

## Main results

* `PatternedComplex.Pattern.signedCount_pushoff_compressedRegions`: compressing keeps the signed
  numbers.
* `PatternedComplex.Pattern.IsLeastSurface.cost_le_pushoffKey_add`.
* `PatternedComplex.Pattern.IsLeastSurface.exists_lightHalf`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex}

open Classical in
/-- **Compressing keeps the signed numbers.** -/
theorem signedCount_pushoff_compressedRegions (D : C.Pattern) {S : Finset (Fin C.size)}
    (hS : C.IsPushable S) (d : Fin C.size) :
    ∑ i, (pushoff (isPushable_compressedRegions (D := D) hS)).signedCount markSide
        (cutEquiv D (.seg ⟨d, i⟩)) = (pushoff hS).signedCount markSide d := by
  simp only [pushoff, signedCount_markSide, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => if IsTailMark _ _ then (1 : ℤ) else 0),
    Fin.sum_univ_castSucc (f := fun i => if IsHeadMark _ _ then (1 : ℤ) else 0)]
  simp only [fun i : Fin (D.count d) => isTailMark_seg_of_pos hS i.succ (Nat.succ_pos i.1),
    fun i : Fin (D.count d) => isHeadMark_seg_of_lt (S := S) (D := D) i.castSucc i.2,
    isTailMark_seg_zero hS d, isHeadMark_seg_last d]
  ring

variable {P : C.Pattern}

/-- A lifted surface has no more points than one with no fewer on each segment. -/
theorem count_lift_le {Q R : (C.cut P).Pattern} (hQ : IsOnSegments Q) (hR : IsOnSegments R)
    (hle : ∀ d, Q.count d ≤ R.count d) (d : Fin C.size) :
    (Pattern.lift hQ).count d ≤ (Pattern.lift hR).count d := by
  show ∑ i, Q.count (cutEquiv P (.seg ⟨d, i⟩)) ≤ ∑ i, R.count (cutEquiv P (.seg ⟨d, i⟩))
  exact Finset.sum_le_sum fun i _ => hle _

variable {D : (C.cut P).Pattern}

/-- The signed numbers on the old darts of a surface lifted twice. -/
noncomputable def doubleLiftCount (f : Fin ((C.cut P).cut D).size → ℤ) (d : Fin C.size) : ℤ :=
  ∑ i, ∑ j, f (cutEquiv D (.seg ⟨cutEquiv P (.seg ⟨d, i⟩), j⟩))

/-- Lifting twice adds up the signed numbers. -/
theorem doubleLiftCount_add (f g : Fin ((C.cut P).cut D).size → ℤ) :
    doubleLiftCount (f + g) = doubleLiftCount f + doubleLiftCount g := by
  funext d
  simp only [doubleLiftCount, Pi.add_apply, Finset.sum_add_distrib]

/-- **A lifted part of non-zero class costs no less than a least surface**: its key is at least
the cost less four. -/
theorem IsLeastSurface.cost_le_pushoffKey_add (hG : C.IsGoodStage) (h : P.IsLeastSurface)
    {M : Finset (Fin ((C.cut P).cut D).size)} (hM : ((C.cut P).cut D).IsPushable M)
    (hfree : ∀ d ∈ M, ((C.cut P).cut D).flip d ∈ M →
      ((C.cut P).cut D).flip (((C.cut P).cut D).next d) ∉ M)
    (hjoin : ∀ u v, IsJoined M u v) (h₁ : IsOnSegments (P := D) (pushoff hM))
    (h₂ : IsOnSegments (P := P) (Pattern.lift h₁))
    (hn : ¬ C.IsNull (doubleLiftCount ((pushoff hM).signedCount markSide))) :
    P.cost ≤ pushoffKey hM + 4 := by
  classical
  have hs : (pushoff hM).IsCoorientation markSide := hM.isRunMarking.isCoorientation
  have ht := (hs.lift h₁).lift h₂
  have hn' : ¬ C.IsNull ((Pattern.lift h₂).signedCount (liftSide h₂ (liftSide h₁ markSide))) := by
    refine fun e => hn ?_
    convert e using 1
    funext d
    exact ((signedCount_liftSide h₂ d).trans
      (Finset.sum_congr rfl fun i _ => signedCount_liftSide h₁ _)).symm
  have hle : P.cost ≤ (pushoff hM).cost := by
    rw [← cost_lift h₁, ← cost_lift h₂]
    exact not_lt.1 fun e => h.false_of_rank_lt ht hn' (rank_lt_of_cost_lt e)
  -- a component of non-zero class reaches the lakes
  obtain ⟨k, hk, hconn, hne⟩ := exists_component_not_isNull hn'
  obtain ⟨p, hp⟩ := exists_lake_point_of_not_isNull hG hconn (ht.part hk) hne
  let p' : Point (Pattern.lift h₂).count := oldPoint k p
  have hfix : (Pattern.lift h₂).gluePoint p' = p' :=
    gluePoint_eq_self _ (by rw [show p'.1 = p.1 from rfl, hp]; decide)
  obtain ⟨q, hq⟩ := (liftPoint h₂).surjective p'
  rw [← hq, lift_gluePoint] at hfix
  obtain ⟨r, hr⟩ := (liftPoint h₁).surjective q
  have hfix' := (liftPoint h₂).injective hfix
  rw [← hr, lift_gluePoint] at hfix'
  have hcost := hM.cost_pushoff_add_le hfree hjoin
  have hpos : 0 < Nat.card {c : Quotient (FlagSurface.flagSetoid (pushoff hM).arc
      (pushoff hM).flipPoint (pushoff hM).gluePoint) //
      ∃ p, ⟦p⟧ = c ∧ (pushoff hM).gluePoint p = p} :=
    Nat.card_pos_iff.2
      ⟨⟨⟨⟦r⟧, r, rfl, (liftPoint h₁).injective hfix'⟩⟩, inferInstance⟩
  omega

/-- **The light half of a compressed sheet.** -/
theorem IsLeastSurface.exists_lightHalf (hG : C.IsGoodStage) (h : P.IsLeastSurface)
    {s : Point P.count → Bool} {b : Bool} (hs : P.IsCoorientation s)
    (hn : ¬ C.IsNull (P.signedCount s)) (hD : D.IsDisc) (hcr : D.crossings ≤ 3)
    (hoff : ∀ p, s p ≠ b → D.count (cutEquiv P (.beside p)) = 0)
    (hmeet : ∃ d ∈ P.sheetLakes s b, D.count d ≠ 0) :
    ∃ M, ∃ hM : D.IsSheetHalf (P.sheetLakes s b) M,
      pushoffKey (hM.pushable hs.isLakeSheet_sheetLakes.pushable) ≤ 2 * (D.crossings : ℤ) - 8 ∧
        IsOnSegments (P := P) (hM.halfSurface hs.isLakeSheet_sheetLakes.pushable) := by
  classical
  have hS := (hs.isLakeSheet_sheetLakes (b := b))
  have hL := isPushable_compressedRegions (D := D) hS.pushable
  have hfree := free_compressedRegions (D := D) hS.pushable hS.apart
  -- the compressed surface lifts twice
  have hsegL : ∀ p, (D.compressedSurface hS.pushable).count (cutEquiv P (.along p)) = 0 := by
    intro p
    rw [count_compressedSurface, isOnSegments_pushoff_sheetLakes (b := b) hs p, zero_add, offCount]
    split_ifs with hI
    · rw [← D.count_flip, cut_flip, Nat.mul_eq_zero]
      refine Or.inr (hoff p fun e => hI.2 ?_)
      rw [cut_flip]
      exact mem_sheetLakes.2 e
    · rfl
  -- the signed numbers of the compressed surface
  have hnL : ¬ C.IsNull (doubleLiftCount ((pushoff hL).signedCount markSide)) := by
    have hσ : doubleLiftCount ((pushoff hL).signedCount markSide) =
        fun d => sideSign (!b) * P.signedCount s d := funext fun d =>
      (Finset.sum_congr rfl fun i _ =>
        signedCount_pushoff_compressedRegions D hS.pushable _).trans
        (hs.signedCount_pushoff_sheetLakes d)
    rw [hσ]
    cases b
    · simpa [sideSign] using hn
    · refine fun e => hn ?_
      convert e.neg using 1
      funext d
      simp [sideSign]
  have hkey : pushoffKey hL ≤ P.cost + 2 * D.crossings - 12 := by
    have h₁ := pushoffKey_compressed_le (D := D) hS
    have h₂ := hs.pushoffKey_sheetLakes_le (b := b)
    obtain ⟨p, hp⟩ := exists_lake_point_of_not_isNull hG h.isConnected hs hn
    have h₃ := cost_eq_of_isConnected h.isConnected (p := p) (by rw [hp]; decide)
    rw [hD.2.1] at h₁
    omega
  have hcount : ∀ {M : Finset (Fin ((C.cut P).cut D).size)}
      (hp : ((C.cut P).cut D).IsPushablePart (D.compressedRegions (P.sheetLakes s b)) M)
      (h₁ : IsOnSegments (P := D) (pushoff (hp.pushable hL))), IsOnSegments (Pattern.lift h₁) :=
    fun hp h₁ p => Nat.eq_zero_of_le_zero <| (count_lift_le h₁
      (isOnSegments_compressed hS.pushable)
      (fun d => (Nat.le_add_right _ _).trans_eq (hp.count_pushoff_add hL d).symm) _).trans_eq
      (hsegL p)
  have hseg : ∀ {M : Finset (Fin ((C.cut P).cut D).size)}
      (hp : ((C.cut P).cut D).IsPushablePart (D.compressedRegions (P.sheetLakes s b)) M),
      IsOnSegments (P := D) (pushoff (hp.pushable hL)) := fun hp q =>
    Nat.eq_zero_of_le_zero (((Nat.le_add_right _ _).trans_eq (hp.count_pushoff_add hL _).symm
      ).trans_eq (isOnSegments_compressed hS.pushable q))
  have hcost : ∀ {M : Finset (Fin ((C.cut P).cut D).size)}
      (hp : ((C.cut P).cut D).IsPushablePart (D.compressedRegions (P.sheetLakes s b)) M),
      (∀ u v, IsJoined M u v) →
      ¬ C.IsNull (doubleLiftCount ((pushoff (hp.pushable hL)).signedCount markSide)) →
      P.cost ≤ pushoffKey (hp.pushable hL) + 4 := fun hp hj hne =>
    h.cost_le_pushoffKey_add hG _ (hp.free hfree) hj (hseg hp) (hcount hp (hseg hp)) hne
  -- a connected compressed set is too light
  rcases isJoined_compressed_or_exists_part hS.pushable hS.apart
    (hs.isJoined_sheetLakes h.isConnected) hD.1 hmeet with hj | ⟨M, hp, hMj, hRj, hflip⟩
  · have hp : ((C.cut P).cut D).IsPushablePart (D.compressedRegions (P.sheetLakes s b))
        (D.compressedRegions (P.sheetLakes s b)) :=
      ⟨Finset.Subset.refl _, hL.next_mem, fun _ _ => id, fun d e => (hL.flip_glue_mem d).2 e⟩
    have := hcost hp hj hnL
    omega
  have hadd := hp.pushoffKey_add hL
  have hadd' : doubleLiftCount ((pushoff hL).signedCount markSide) =
      doubleLiftCount ((pushoff (hp.pushable hL)).signedCount markSide) +
        doubleLiftCount ((pushoff ((hp.compl hL).pushable hL)).signedCount markSide) := by
    rw [← doubleLiftCount_add]
    exact congrArg doubleLiftCount (funext (hp.signedCount_pushoff_add hL))
  -- the part beside the one of non-zero class is light
  obtain ⟨N, hN, hNj, hNflip, hle⟩ : ∃ N, ∃ hN : ((C.cut P).cut D).IsPushablePart
      (D.compressedRegions (P.sheetLakes s b)) N, (∀ u v, IsJoined N u v) ∧
      (∀ q, cutEquiv D (.beside (D.flipPoint q)) ∈ N ↔ cutEquiv D (.beside q) ∉ N) ∧
      pushoffKey (hN.pushable hL) ≤ 2 * (D.crossings : ℤ) - 8 := by
    by_cases hnM : C.IsNull (doubleLiftCount ((pushoff (hp.pushable hL)).signedCount markSide))
    · refine ⟨M, hp, hMj, hflip, ?_⟩
      have := hcost (hp.compl hL) hRj fun e => hnL (hadd' ▸ hnM.add e)
      omega
    · refine ⟨_, hp.compl hL, hRj, fun q => ?_, ?_⟩
      · have hmem : ∀ r, cutEquiv D (.beside r) ∈ D.compressedRegions (P.sheetLakes s b) :=
          fun r => mem_compressedRegions.2 trivial
        simp only [Finset.mem_sdiff, hmem, true_and]
        exact not_congr (hflip q)
      · have := hcost hp hMj hnM
        omega
  exact ⟨N, ⟨hN, hNj, hNflip⟩, hle, hcount hN (hseg hN)⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
