/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ArcOff
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.Realisation
import Canon.Lemmas.Skein.Wall.WallPosition

/-!
# Trivial arcs at the boundary, off the wall

`Skein.StatedTangle.exists_isTrivialArcUnionOff`: a stated tangle of a surface and its union with
a trivial arc at the boundary are isotopic to such a pair whose half-ball does not meet the wall
over a wall curve and whose members are transverse to the wall.  This is
`Skein.StatedTangle.exists_isTrivialArcUnionOff_of` with its three hypotheses supplied: isotopy
of stated tangles is an equivalence relation (`Skein.KRel.isotopicB_equivalence`), germs of
tangles are moved into good position relative to a closed set off the wall
(`Skein.KRel.exists_diffeomorph_family_isCoreGood`), and germs in good position have vertical
realisations (`Skein.KRel.exists_isVerticalRealisation`).
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace StatedTangle

open KRel

/-- **Trivial arcs at the boundary, off the wall.**  A stated tangle and its union with a trivial
arc at the boundary are isotopic to such a pair whose half-ball does not meet `c × ℝ` and whose
members are transverse to `c`. -/
theorem exists_isTrivialArcUnionOff [T2Space S] [SecondCountableTopology S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {c : Set S}
    (hc : IsWallCurve I c) (μ ν : ℤˣ) {T T' : StatedSurfaceTangle I S}
    (h : IsTrivialArcUnion o μ ν T T') :
    ∃ T₁ T₁' : StatedSurfaceTangle I S, IsTrivialArcUnionOff o c μ ν T₁ T₁' ∧
      T.IsotopicB T₁ ∧ T'.IsotopicB T₁' ∧ T₁.IsWallTransverse c ∧ T₁'.IsWallTransverse c :=
  exists_isTrivialArcUnionOff_of o hc isotopicB_equivalence
    (fun {n m c₁ a₁} hg _ hQ hQW => by
      obtain ⟨Ψ, hΨ, h0, hfix, -, hgood, -⟩ := exists_diffeomorph_family_isCoreGood o
        hc.isClosed (fun x hx => by
          obtain ⟨e, ψ, h, hxe, -, -⟩ := exists_isWallChart hE o hc hx Filter.univ_mem
          exact ⟨e, ψ, h, hxe⟩)
        (ι := Unit) (n := fun _ => n) (m := fun _ => m) (c := fun _ => c₁) (a := fun _ => a₁)
        (fun _ => hg) hQ hQW (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim)
        (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
      exact ⟨Ψ, hΨ, h0, hfix, hgood ()⟩)
    (fun hg hgood σ => exists_isVerticalRealisation hE o hc hg hgood σ) h

end StatedTangle

end Skein
