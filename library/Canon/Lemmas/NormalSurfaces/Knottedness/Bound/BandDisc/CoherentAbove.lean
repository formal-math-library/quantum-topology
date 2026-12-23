/-
A band disc with coherent frontier in a best surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.CoherentLevels
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.HeightUseful
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.Main

/-!
# Band discs with coherent frontier in best surfaces

Where sheets follow a band disc all along its frontier, the disc less the sheet that follows it
has zero class. So both exchanges there have the class of the surface and, being connected, make
it again. The disc then has a parallel above, or the points outside it all have one of their sign.

## Main results

* `PatternedComplex.Pattern.IsBestSurface.hasParallelAbove_or_of_coherent`: the dichotomy.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- **A band disc with coherent frontier** in a best surface has a parallel above, or every point
outside it has one of its sign. -/
theorem IsBestSurface.hasParallelAbove_or_of_coherent {A I : Point P.count → Prop}
    (hP : P.IsBestSurface s) (hG : C.IsGoodStage) (h : P.IsCutBandDisc s A I)
    (hout : ∀ p, A p → ¬ I p → ∃ q, P.lowerGap s q = P.upperGap s p) :
    (∀ p, A p → P.HasParallelAbove s p) ∨
      ∀ p, ¬ A p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p := by
  classical
  have hs := hP.coorientation
  have hconn := hP.isLeast.isConnected
  have hA := hP.isNormal.isArcSystem
  obtain ⟨up, low, hh⟩ := h.exists_height_of_isUseful hG hs (hP.isLeast.isUseful_cut hG)
  obtain ⟨u, hS, hY⟩ := hh.isFollowingSheet h hs hconn hout
  have hS' := hS.isShiftPair
  have hτ := hS'.symm.isCoorientation_blow hA
  -- both exchanges have the class of the surface
  have hσn : ¬ C.IsNull ((Carrier.blow (hS'.solvesMatching hA)).signedCount
      ((fun x : Σ p : Point P.count, Fin (P.followWeight A u p) => s x.1) ∘
        ((P.selfCarrier hA).copyPoint (P.followWeight A u)).symm)) := fun hn => by
    refine hP.not_isNull ?_
    convert hn.sub hY using 1
    funext d
    rw [Pi.sub_apply, hS'.signedCount_blow hA d, signedCount, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [followWeight_eq]
    ring
  have hτn : ¬ C.IsNull ((Carrier.blow (hS'.symm.solvesMatching hA)).signedCount
      ((fun x : Σ p : Point P.count, Fin (P.followWeight u A p) => !s x.1) ∘
        ((P.selfCarrier hA).copyPoint (P.followWeight u A)).symm)) := fun hn => by
    refine hP.not_isNull ?_
    convert hn.neg.add hY using 1
    funext d
    rw [Pi.add_apply, Pi.neg_apply, hS'.symm.signedCount_blow hA d, signedCount,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [followWeight_eq, sideSign_not]
    ring
  have hblow := hP.blow_eq hG (hS'.solvesMatching hA) (hS'.symm.solvesMatching hA)
    followWeight_add (hS'.isCoorientation_blow hA) hσn
    (fun _ hk => hP.isLeast.linearCost_part_nonneg_of_isConnected hG
      (hS'.isCoorientation_blow hA) hσn (hS.isConnected_blow hA hconn) hk)
    hτ hτn
    fun _ hk => hP.isLeast.linearCost_part_nonneg_of_isConnected hG hτ hτn
      (hS.isConnected_blow_symm hA hconn) hk
  exact (hS.hasParallelAbove_or_isShiftedLayer hP.isNormal hconn hblow).imp_right
    fun hl _ hp => hl.hasParallelAbove hp

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
