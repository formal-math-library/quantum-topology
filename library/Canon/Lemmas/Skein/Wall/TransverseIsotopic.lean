/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.WallPresentation

/-!
# Every stated tangle is isotopic to one transverse to a wall curve

Every isotopy class of stated tangles of an oriented surface is the class of a stated tangle
transverse to a given wall curve (`Skein.KRel.exists_isWallTransverse_class`), and isotopy of
stated tangles of a Hausdorff surface is an equivalence relation
(`Skein.KRel.isotopicB_equivalence`).  So every stated tangle is itself isotopic to one
transverse to the wall curve.

## Main statements

* `Skein.StatedTangle.exists_isotopicB_isWallTransverse`: a stated tangle of an oriented
  Hausdorff surface is isotopic to a stated tangle transverse to a given wall curve.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A transverse representative.**  Every stated tangle of an oriented Hausdorff surface is
isotopic to a stated tangle transverse to a given wall curve. -/
theorem StatedTangle.exists_isotopicB_isWallTransverse [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {c : Set S}
    (hc : IsWallCurve I c) (T : StatedSurfaceTangle I S) :
    ∃ T' : StatedSurfaceTangle I S, T.IsotopicB T' ∧ T'.IsWallTransverse c := by
  obtain ⟨T', hT', hq⟩ := KRel.exists_isWallTransverse_class hE o hc
    (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ)
  exact ⟨T', (KRel.isotopicB_equivalence.eqvGen_iff.1 (Quot.eq.1 hq.symm)), hT'⟩

end Skein
