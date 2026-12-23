/-
A pattern of a complex with plates pushed into the parts under the plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.PartExact
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.PlateCells
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Shape
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate

/-!
# Pushing a pattern into all parts

Every pattern of a complex with plates has a depth and a height of sides, so it is pushed into
every part; the patterns of the parts are exact and make one pattern of the complex.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.exists_isLift`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D} (R : S.Refinements)

/-- **A pattern of the complex with plates is pushed into exact patterns of all parts**, which
make one pattern of the complex. -/
theorem exists_isLift (hsph : C.IsSpherical) (hcap : C.IsVertexCapped)
    (hopen : C.HasOpenSideEdges) (P : (C.plated D).Pattern) :
    ∃ (hP g : Place P.count → ℤ) (Q : ∀ k, (S.part k).Pattern)
      (H G : ∀ k, Place (Q k).count → ℤ) (T : C.Pattern),
      R.IsLift P hP g Q H G T ∧ ∀ k, (Q k).IsExact := by
  obtain ⟨hP, hd⟩ := P.exists_isDepth
  obtain ⟨g, hg, hg0, hgflip, hgarc, -, hlow⟩ :=
    P.exists_circleHeight (PlateData.isSpherical_plated hsph)
  choose Q H G hQ using fun k => (R.isRefinement k).exists_isPushed hd
    (S.isVertexCapped_part hcap k) (S.hasOpenSideEdges_part hopen k) hg hg0 hgflip hgarc
  obtain ⟨T, hT⟩ := R.exists_isGlued hd hQ
  exact ⟨hP, g, Q, H, G, T, ⟨hd, hQ, hT⟩, fun k => (hQ k).isExact (R.isRefinement k) hd hg hgarc
    (fun j x y hx hy => hlow j x y ((R.cellSetoid_iff hx).2 hy))
    (S.isVertexCapped_part hcap k) (S.hasOpenSideEdges_part hopen k)⟩

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements
