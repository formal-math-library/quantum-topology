/-
The pieces through the purge along a leaf list.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Purged
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Receivers

/-!
# The pieces through the purge along a leaf list

In a list of given groups with all leaves of the bundle outside them each leaf has an arc along
every region of its chain.  So when the given groups hold the cells over end lakes and have such
arcs towards receivers outside the bundle, the bound on the pieces passes through the purge.

## Main results

* `Pattern.IsLeafList.hasBoundedPieces_succ`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

variable {C C' : PatternedComplex} {P : C.Pattern}

/-- **The bound on the pieces through the purge along a leaf list.** -/
theorem IsLeafList.hasBoundedPieces_succ
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (hl : IsLeafList hV es rs)
    (hG : C.IsGoodStage) (hP : P.IsNormal) (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120)
    {k b : ℕ} (hb : C.HasBoundedPieces k b) (hμ : C.stagePotential ≤ b)
    (hpurge : (C.cut P).IsPurgedBy (P.bundleVerticals P.parallelGaps) rs C')
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts es)
    (harc : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ∃ q, cutEquiv P (.along q) = o ∨
        cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next o)) :
    C'.HasBoundedPieces (k + 1) b := by
  classical
  have hend' : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs := by
    intro e he hk
    refine hend e he ?_
    simp only [keptDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact fun r hr => hk r (hl.subset hr)
  exact hb.succ_of_isPurgedBy hP hG.spherical hG.capped hG.bridgeless hG.separateCaps hw hμ hpurge
    hend' (hP.receivers_of_isLeafList hG.spherical hG.capped hG.bridgeless hG.steady hl hend' harc)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
