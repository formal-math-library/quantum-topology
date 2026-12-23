/-
A purge that keeps the potential has pieces from pieces only.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Fall
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.MainChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.PlatedChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut

/-!
# The pieces of a purge that keeps the potential

When the potential stays, a kept cell from the core is in the core, and the plates with two glued
regions and the kept children of plated prisms that face the core are plated.  So each piece comes
from a piece.

## Main results

* `PatternedComplex.HasRankedOrigins.exists_piece_origin`.
* `PatternedComplex.HasRankedOrigins.exists_hasMainChildren_of_pieceRanks_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset Pattern StateCircles

open scoped Classical

variable {C C' : PatternedComplex} {P : C.Pattern} {rs : List (C.cut P).CapRecord}
  {φ : Fin C'.size → Fin (C.cut P).size ⊕ (C.cut P).CapRecord}

namespace HasRankedOrigins

variable (h : HasRankedOrigins (P.bundleVerticals P.parallelGaps) rs φ)
  (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out,
      (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
    ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
        (r.out.length = 1 ∧
          24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))))
  (hK : P.KeepsPotential) (hsteady : C.HasSteadyBridges) (hsteady' : C'.HasSteadyBridges)
  (hsep : C.HasSeparateCaps)
  (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
  (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
  (heq : C'.stagePotential = (C.cut P).stagePotential)
include h hrecv hK hsteady hsteady' hsep hrs hend heq

omit hsep in
/-- **Each piece comes from a piece** when the potential stays. -/
theorem exists_piece_origin {e : Fin C'.size} (he : C'.IsRankedPiece e) :
    ∃ d, C.IsRankedPiece d ∧ IsRankedChild φ d e := by
  obtain ⟨hec, hep, x, -, hex, -, hcx, -, -⟩ := id he
  have hw' : ∀ d, (C.cut P).IsCore d → weight (cellDarts d) ≤ 120 := fun d hd => by
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective d
    have hw := hK.small _ (hK.normal.isCore_origin hK.spherical hK.capped hK.bridgeless hd)
    exact (hK.normal.weight_cut_le hK.spherical hK.capped hK.bridgeless hw).trans hw
  rcases hφe : φ e with u | r
  swap
  · exact absurd (h.isPlatedCell_of_plate hK hrs hend hrecv heq hφe he.hasTwoGluedRegions)
      hep
  obtain ⟨w, hw, huw⟩ := h.exists_origin hφe hex
  obtain ⟨hkept, hprod⟩ := h.kept e u hφe
  have hd : ¬ C.IsCore (P.origin ((cutEquiv P).symm u)) := fun hd => hec (by
    have hwc : (C.cut P).IsCore w :=
      (hK.isCore_of_isCore_origin hrs hend hkept hprod hd).congr huw
    obtain ⟨y, hy, hyc, hyk, -⟩ :=
      h.exists_glued_core hw' heq hwc (h.kind x w hw hcx.1)
    exact (h.injective x y w hw hy hcx.1 hyk ▸ hyc).congr (Setoid.symm' _ hex))
  refine ⟨_, ?_, u, hφe, Setoid.refl' _ _⟩
  refine (h.isRankedPiece_or_isPlatedCell hrecv hK.normal hK.spherical hK.capped hK.bridgeless hd
    ⟨u, hφe, Setoid.refl' _ _⟩ he).resolve_right fun hpl => hep ?_
  have hdw := cellSetoid_origin_of_cut huw
  have hg := h.glue_eq_of_isCounted hrecv hw (fun hc => hd (hc.congr (Setoid.symm' _ hdw))) hcx
  obtain ⟨v, rfl⟩ := (cutEquiv P).surjective w
  have hvk : P.cutKind v = .glued := by
    rw [← cut_kind]
    exact h.kind x _ hw hcx.1
  obtain ⟨c, hvc, hcg⟩ := P.origin_cutGlue hvk
  have hkc : C.kind c = .glued :=
    (C.kind_eq_of_sameRegion hvc).trans (Equiv.symm_apply_apply (cutEquiv P) v ▸
      kind_origin_of_glued (h.kind x _ hw hcx.1))
  rw [Equiv.symm_apply_apply] at hdw
  have hgc : C.IsCore (P.origin (P.cutGlue v)) :=
    hcg ▸ hpl.glue_core c (Setoid.trans' _ hdw (cellSetoid_of_sameRegion hvc)) hkc
  rw [cut_glue] at hg
  obtain ⟨hgk, hgp⟩ := h.kept _ _ hg
  have hXc := hK.isCore_of_isCore_origin hrs hend hgk hgp (by rwa [Equiv.symm_apply_apply])
  have hXp := hK.isPlatedCell_child hsteady hpl
    (not_isBesidePrism_of_mem_keptDarts hK.normal hK.spherical hrs hend hkept hprod)
    (w := cutEquiv P v) (by rwa [Equiv.apply_symm_apply, PatternedComplex.mem_cellDarts])
    (h.kind x _ hw hcx.1) (by rwa [cut_glue])
  rw [Equiv.apply_symm_apply] at hXp
  exact h.isPlatedCell_of_inl hw' heq hrs (hsteady.cut P) hsteady' hφe hXp

/-- **Main children when the ranks of the pieces do not fall.** -/
theorem exists_hasMainChildren_of_pieceRanks_le (hle : C.pieceRanks ≤ C'.pieceRanks) :
    ∃ main, P.HasMainChildren (fun d => C.IsCore d ∨ C.IsRankedPiece d) main := by
  obtain ⟨hsum, heq'⟩ := h.sum_pieceRanks_le_and hrecv hK.normal hK.spherical hK.capped
    hK.bridgeless hsep hrs hend
  have hfil : ({e ∈ C'.cellReps C'.IsRankedPiece | ∃ d, C.IsRankedPiece d ∧ IsRankedChild φ d e} :
      Finset _) = C'.cellReps C'.IsRankedPiece :=
    filter_true_of_mem fun e he => h.exists_piece_origin hrecv hK hsteady hsteady' hrs hend heq
      (mem_filter.1 he).2.1
  rw [hfil] at hsum heq'
  exact h.exists_hasMainChildren hrecv hK hsep hrs hend (heq' (le_antisymm hsum hle))

end HasRankedOrigins

/-- **The ranks of the pieces fall** when a purge of a cut along the double of a surface of
non-zero class keeps potential and pairs. -/
theorem HasRankedOrigins.pieceRanks_lt {S : C.Pattern}
    (h : HasRankedOrigins (P.bundleVerticals P.parallelGaps) rs φ) (hd : P.IsDouble S)
    {s : Point S.count → Bool} (hs : S.IsCoorientation s) (hnull : ¬ C.IsNull (S.signedCount s))
    (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out,
        (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
      ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
        (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
        (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
          (r.out.length = 1 ∧
            24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))))
    (hK : P.KeepsPotential) (hsteady : C.HasSteadyBridges) (hsteady' : C'.HasSteadyBridges)
    (hsep : C.HasSeparateCaps)
    (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
    (heq : C'.stagePotential = (C.cut P).stagePotential)
    (hpairs : (C.cut P).bridgePairs = C.bridgePairs) :
    C'.pieceRanks < C.pieceRanks := by
  by_contra hge
  obtain ⟨main, hM⟩ := h.exists_hasMainChildren_of_pieceRanks_le hrecv hK hsteady hsteady' hsep
    hrs hend heq (not_lt.1 hge)
  refine hnull (hd.isNull_of_keepsPotential hK hs hsteady hpairs hM
    (fun d hd => hd.imp_right (·.hasTwoGluedRegions)) fun d => ?_)
  by_cases hA : C.IsCore d ∨ C.IsRankedPiece d
  · exact Or.inl hA
  refine Or.inr (or_iff_not_imp_left.2 fun hp a b ha hb hca hcb => by_contra fun hne => ?_)
  exact hA (Or.inr ⟨fun hc => hA (Or.inl hc), hp, a, b, ha, hb, hca, hcb, hne⟩)

end NormalSurfaces.Knottedness.PatternedComplex
