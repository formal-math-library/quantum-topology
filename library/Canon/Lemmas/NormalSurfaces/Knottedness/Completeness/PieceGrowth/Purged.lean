/-
The pieces through a purge of a cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Kept
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.PieceChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.PurgeCells
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Step

/-!
# The pieces through a purge of a cut

When the cells over end lakes are collapsed and every group is collapsed into the product part, or
into cells from the core, or along one region into a cell from a prism that is not small, the bound
on the pieces passes from a stage to the purge of its cut with one more step.

## Main results

* `PatternedComplex.HasBoundedPieces.succ_of_isPurgedBy`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

variable {C C' : PatternedComplex} {P : C.Pattern}

/-- **The bound on the pieces through a purge of a cut.** -/
theorem HasBoundedPieces.succ_of_isPurgedBy {k b : ℕ} (hb : C.HasBoundedPieces k b)
    (hP : P.IsNormal) (hC : C.IsSpherical) (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    (hsep : C.HasSeparateCaps) (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120)
    (hμ : C.stagePotential ≤ b) {rs : List (C.cut P).CapRecord}
    (hpurge : (C.cut P).IsPurgedBy (P.bundleVerticals P.parallelGaps) rs C')
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
    (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out,
        (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
      ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
        (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
        (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
          (r.out.length = 1 ∧
            24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o))))))) :
    C'.HasBoundedPieces (k + 1) b := by
  obtain ⟨ψ, hψ⟩ := hpurge.exists_pieceOrigin
  obtain ⟨-, hrs, -⟩ := hpurge
  obtain ⟨s, hs, hspec, hkept⟩ := Pattern.exists_keptPieces hP hC hrs hend hV hB
  exact hb.succ_of_origins hP hC hV hB hw hμ hrs
    (hP.hasPieceChildren hC hV hB hsep hs (fun e he => (hspec e he).1)
      (fun e he => (hspec e he).2.1) fun e he => (hspec e he).2.2)
    hkept hrecv hψ

end NormalSurfaces.Knottedness.PatternedComplex
