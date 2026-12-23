/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Realisation
import Canon.Lemmas.Skein.Wall.TransverseRep
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallPosition

/-!
# Transverse representatives of isotopy classes of stated tangles

Every isotopy class of stated tangles of an oriented surface with a wall curve is the class of a
stated tangle transverse to the wall: the germ of a tangle is carried to good position with
respect to the wall by a family of germs of tangles
(`Skein.KRel.IsTangleGerm.exists_isTangleGermFamily_isCoreGood`), and a germ in good position
has a vertical realisation (`Skein.KRel.exists_isVerticalRealisation`), which is transverse to
the wall and lies in the same class.

## Main statements

* `Skein.KRel.exists_isWallTransverse_class`: transverse representatives.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace KRel

/-- **Transverse representatives.**  Every isotopy class of stated tangles of an oriented
surface is the class of a stated tangle transverse to the wall curve `W`. -/
theorem exists_isWallTransverse_class [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    (x : StatedTangle.Class I (I.boundary S) ℤˣ) :
    ∃ T : StatedSurfaceTangle I S, T.IsWallTransverse W ∧
      (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) = x :=
  exists_isWallTransverse_class_of o
    (fun hg => by
      obtain ⟨C, A, hF, hC0, hA0, hgood, -, -⟩ :=
        hg.exists_isTangleGermFamily_isCoreGood o hW.isClosed (fun x hx => by
          obtain ⟨e, ψ, h, hxe, -, -⟩ := exists_isWallChart hE o hW hx Filter.univ_mem
          exact ⟨e, ψ, h, hxe⟩) isClosed_empty (empty_disjoint W)
      exact ⟨C, A, hF, hC0, hA0, hgood⟩)
    (fun hg hgood σ => exists_isVerticalRealisation hE o hW hg hgood σ) x

end KRel

end Skein
