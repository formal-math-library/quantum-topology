/-
The band disc lemma at inward frontier gaps.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.HeightUseful
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.InwardLayers
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.InwardNull
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Unshifted
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.Main

/-!
# Band discs with inward frontier in best surfaces

Both exchanges at such a disc are connected and, as the disc and the sheet facing it have zero
class, of the class of the surface.  A connected surface of non-zero class is no disc crossing the
pattern less than four times, so both cost and weigh as the surface, and they are the surface.  So
the disc has a parallel above.

## Main results

* `PatternedComplex.Pattern.IsBestSurface.hasParallelAbove_of_inward`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I : Point P.count → Prop}

/-- **The band disc lemma at inward gaps**: in a best surface a band disc whose frontier gaps are
inward has a parallel above all its curves. -/
theorem IsBestSurface.hasParallelAbove_of_inward (hP : P.IsBestSurface s) (hG : C.IsGoodStage)
    (hd : P.IsCutBandDisc s A I) (hin : ∀ p, A p → ¬ I p → P.IsInwardGap s (P.upperGap s p))
    {p : Point P.count} (hp : A p) : P.HasParallelAbove s p := by
  classical
  have hs := hP.coorientation
  have hN := hP.isNormal
  have hA := hN.isArcSystem
  have hconn := hP.isLeast.isConnected
  obtain ⟨up, low, hu⟩ := hd.exists_height_of_isUseful hG hs (hP.isLeast.isUseful_cut hG)
  obtain ⟨u, h⟩ := hu.isFacingSheet hd hs hconn hin
  have hnull := h.isNull_sheets hP hG (h.isConnected_blow_symm (hA := hA) hconn)
  have hkey : ∀ (μ : Point P.count → ℕ) (he : P.IsExchange s μ (P.foldMate s A I) (some true)),
      (∀ q, |(μ q : ℤ) - 1| = if A q ∨ u q then 1 else 0) →
      ¬ C.IsNull ((Carrier.blow (he.solvesMatching (hA := hA))).signedCount
        (P.exchangeSign s μ (some true) ∘ ((P.selfCarrier hA).copyPoint μ).symm)) := by
    intro μ he habs hn
    refine hP.not_isNull ?_
    have e : P.signedCount s = (Carrier.blow (he.solvesMatching (hA := hA))).signedCount
        (P.exchangeSign s μ (some true) ∘ ((P.selfCarrier hA).copyPoint μ).symm) +
        fun d => ∑ i : Fin (P.count d) with A ⟨d, i⟩ ∨ u ⟨d, i⟩, sideSign (s ⟨d, i⟩) := by
      funext d
      rw [Pi.add_apply, he.signedCount_blow (hA := hA) d, add_assoc,
        left_eq_add, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Option.elim_some, habs]
      split_ifs <;> ring
    rw [e]
    exact hn.add hnull
  have habs : ∀ q, |(P.layerWeight A u q : ℤ) - 1| = (if A q ∨ u q then 1 else 0) ∧
      |((2 - P.layerWeight A u q : ℕ) : ℤ) - 1| = if A q ∨ u q then 1 else 0 := fun q => by
    rcases h.layerWeight_cases q with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]
  have hμ := h.isExchange
  have hnμ := hkey _ hμ fun q => (habs q).1
  have hnν := hkey _ hμ.symm fun q => (habs q).2
  have hsμ := hμ.isCoorientation (hA := hA) hs
  have hsν := hμ.symm.isCoorientation (hA := hA) hs
  refine h.hasParallelAbove_of_blow_eq hN hconn (hP.blow_eq hG (hμ.solvesMatching (hA := hA))
    (hμ.symm.solvesMatching (hA := hA)) (fun q => ?_) hsμ hnμ
    (fun _ hk => hP.isLeast.linearCost_part_nonneg_of_isConnected hG hsμ hnμ
      (h.isConnected_blow hconn) hk)
    hsν hnν fun _ hk => hP.isLeast.linearCost_part_nonneg_of_isConnected hG hsν hnν
      (h.isConnected_blow_symm hconn) hk) hp
  have := hμ.le_two q
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
