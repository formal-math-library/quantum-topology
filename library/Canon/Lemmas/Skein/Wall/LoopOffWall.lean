/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.LoopOff
import Canon.Lemmas.Skein.Wall.Realisation
import Canon.Lemmas.Skein.Wall.WallPosition

/-!
# A trivial loop is moved off a wall

A stated tangle of a surface and its union with a trivial loop can be moved, by isotopies, to
such a pair whose ball does not meet the wall `c × ℝ` over a wall curve `c` and whose two
members are transverse to `c`.  This is the relation of the trivial loop among the relations of
the stated skein module which are local off a wall.

The statement with its three inputs as hypotheses is
`Skein.StatedTangle.exists_isTrivialLoopUnionOff_of`.  Here the inputs are supplied: isotopy is
an equivalence relation (`Skein.KRel.isotopicB_equivalence`), the cores of a germ are put in good
position with respect to the wall by an ambient family which fixes a given closed set off the
wall (`Skein.KRel.exists_diffeomorph_family_isCoreGood`), and a germ in good position is realised
by a tangle which is vertical at the wall (`Skein.KRel.exists_isVerticalRealisation`).

## Main statement

* `Skein.StatedTangle.exists_isTrivialLoopUnionOff`: a trivial loop union is isotopic to one off
  the wall, with transverse members.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace StatedTangle

open KRel

/-- **A trivial loop is moved off a wall.**  A stated tangle and its union with a trivial loop
are isotopic to such a pair whose ball does not meet `c × ℝ` and whose members are transverse to
`c`. -/
theorem exists_isTrivialLoopUnionOff [T2Space S] [SecondCountableTopology S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {c : Set S}
    (hc : IsWallCurve I c) {T T' : StatedSurfaceTangle I S} (h : IsTrivialLoopUnion o T T') :
    ∃ T₁ T₁' : StatedSurfaceTangle I S, IsTrivialLoopUnionOff o c T₁ T₁' ∧
      T.IsotopicB T₁ ∧ T'.IsotopicB T₁' ∧ T₁.IsWallTransverse c ∧ T₁'.IsWallTransverse c :=
  exists_isTrivialLoopUnionOff_of hE o hc isotopicB_equivalence
    (fun {n m c' a'} hg {Q} hQ hQW => by
      obtain ⟨Ψ, hΨ, h0, hfix, -, hgood, -⟩ := exists_diffeomorph_family_isCoreGood o hc.isClosed
        (fun x hx => by
          obtain ⟨e, ψ, h, hxe, -, -⟩ := exists_isWallChart hE o hc hx Filter.univ_mem
          exact ⟨e, ψ, h, hxe⟩)
        (ι := Unit) (n := fun _ => n) (m := fun _ => m) (c := fun _ => c') (a := fun _ => a')
        (fun _ => hg) hQ hQW (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim)
        (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
      exact ⟨Ψ, hΨ, h0, hfix, hgood ()⟩)
    (fun hg hgood σ => exists_isVerticalRealisation hE o hc hg hgood σ) h

end StatedTangle

end Skein
