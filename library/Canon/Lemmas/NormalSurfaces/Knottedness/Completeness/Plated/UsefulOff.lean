/-
Usefulness off a set of kept darts after plating.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.LakeData
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackCount
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Crossings
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Disc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Pushed
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks

/-!
# Usefulness off kept darts comes down to the complex with plates

A disc of the complex with plates lifts to one of the complex with the same crossings and the same
numbers of points on kept darts, and a trivial side of the lift comes down to one of the disc with
the same colours on kept lakes. So if the discs without points on some kept darts have trivial
boundary, those without points on these darts in the complex with plates have it too.

## Main results

* `PatternedComplex.CollapseSetting.exists_lift`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D)
  (hparts : ∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) (hsph : C.IsSpherical)
  (hcap : C.IsVertexCapped) (hs : C.HasSteadyBridges) (hsep : C.HasSeparateCaps)
  (hD : D.IsFitting) {N : Finset (Fin C.size)} (hN : ∀ d ∈ N, d ∈ D.kept)
include hparts hsph hcap hs hsep hD hN

/-- **A disc of the complex with plates lifts**: a disc with at most three crossings and without
points on the darts given comes from one of the complex with the same numbers of points on kept
darts, and each trivial side of this comes down with its colours on kept lakes. -/
theorem exists_lift {P : (C.plated D).Pattern} (hP : P.IsDisc) (h3 : P.crossings ≤ 3)
    (h0 : ∀ d ∈ N.image S.old, P.count d = 0) :
    ∃ L : C.Pattern, L.IsDisc ∧ L.crossings ≤ 3 ∧
      (∀ d ∈ D.kept, L.count d = P.count (S.old d)) ∧ (∀ d ∈ N, L.count d = 0) ∧
      ∀ col, L.IsTrivialSide col → ∃ col', P.IsTrivialSide col' ∧
        ∀ d ∈ D.kept, C.kind d = .lake → col' ⟨S.old d, 0⟩ = col ⟨d, 0⟩ := by
  obtain ⟨R, -⟩ := S.exists_refinements hparts
  obtain ⟨dep, g, Q, H, G, T, hT, hex⟩ :=
    R.exists_isLift hsph hcap (hs.hasOpenSideEdges hcap) P
  obtain ⟨L, hL, hcopy, hcross, hcount⟩ := hT.exists_disc hex hP
  have hkept : ∀ d ∈ D.kept, L.count d = P.count (S.old d) := fun d hd =>
    (hcount d hd).trans (hT.glued.count_old d hd).symm
  refine ⟨L, hL, hcross.trans_le h3, hkept,
    fun d hd => (hkept d (hN d hd)).trans (h0 _ (Finset.mem_image_of_mem _ hd)), fun col hcol => ?_⟩
  obtain ⟨colT, htriv, hcolour⟩ := hcopy.exists_isTrivialSide hsep hcol
  have hreg := hs.hasRegularVertices hcap
  have hregD := (hD.hasSteadyBridges_plated hs).hasRegularVertices (isVertexCapped_plated hcap)
  refine ⟨R.downColour P dep colT,
    ⟨hT.isColouring_downColour hsep htriv.isColouring,
      hT.isDiscSide_downColour hsep htriv.isColouring hreg hregD htriv.isDiscSide,
      fun a b ha hb => hT.branch_unique_downColour hsep htriv.isColouring hreg hregD
        htriv.branch_unique ha hb,
      hT.no_circle_downColour hsep htriv.isColouring hreg hregD htriv.no_circle⟩,
    fun d hd hlake => ?_⟩
  obtain ⟨h₁, h₂⟩ :=
    Refinements.projGap_of_mem (R := R) (hP := dep) (x := (⟨d, 0⟩ : Place T.count))
      hT.glued.count_old hd
  rw [← hcolour d hlake, ← hT.downColour_projGap hsep htriv.isColouring
    (x := (⟨d, 0⟩ : Place T.count)) hlake]
  exact congrArg _ (Place.ext_val h₁.symm h₂.symm)

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
