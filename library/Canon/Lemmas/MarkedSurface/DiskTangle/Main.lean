/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.CrossedLoop
import Canon.Lemmas.MarkedSurface.DiskTangle.DiskOpen
import Canon.Lemmas.MarkedSurface.DiskTangle.MonogonCrossed
import Canon.Lemmas.MarkedSurface.DiskTangle.PunctureCrossed
import Canon.Lemmas.MarkedSurface.DiskTangle.PunctureStar
import Canon.Lemmas.MarkedSurface.DiskTangle.Union

/-!
# The local relations of a state sum in the presence of other strands

A state sum is invariant under the sweep of an arc of the diagram across a lens
(`MarkedSurface.IsStateSum.sweep`).  This file draws the consequences for the three local
relations of a state sum when the disc of the relation is crossed by the rest of the diagram.

## Main results

* `MarkedSurface.IsStateSum.puncture_of_star`, `MarkedSurface.IsStateSum.puncture_of_crosses`:
  a loop bounding a disc with one marked point, off the loop, is `2`: first when the rest of the
  diagram is, in the disc, a union of radii, then in general.
* `MarkedSurface.IsStateSum.monogon_of_crosses`: a diagram with a loop through a marked point
  that bounds a disc without further marked points is `0`.
* `MarkedSurface.IsStateSum.union_loop`, `MarkedSurface.IsStateSum.union_puncture`,
  `MarkedSurface.IsStateSum.union_monogon`: the three relations for one of two transverse
  diagrams, in the union with the other.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {N : Set S → StateModule M}

/-- **A loop around a marked point, crossed by radii.**  In a disc parametrised by the closed
unit disc, with the marked point `p` at the centre and no other marked point, let `K₀` be the
union of the radii in the directions `dirs`, crossing the boundary circle `C`.  Then the loop
`C` is `2`. -/
theorem IsStateSum.puncture_of_star (hN : IsStateSum M N) (hM : M.Finite) {B C K₀ : Set S}
    {p : S} (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f) (hfB : Set.range f = B)
    (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = C) (hBo : IsOpen (B \ C))
    (hfp : f ⟨0, mem_closedBall_self zero_le_one⟩ = p) (hBM : B ∩ M = {p})
    (dirs : Finset ℂ) (hdirs : ∀ u ∈ dirs, ‖u‖ = 1)
    (hK₀B : f ⁻¹' K₀ = {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ MarkedSurface.star dirs})
    (hK₀ : IsClosed K₀) (hcross : ∀ x ∈ K₀ ∩ C, CrossesAt K₀ C x)
    (hd₀ : IsCurveDiagram M K₀) (hd : IsCurveDiagram M (K₀ ∪ C)) :
    N (K₀ ∪ C) = (2 : ℤ) • N K₀ :=
  hN.puncture_of_star_of_sweep hM (fun _ _ _ _ _ _ h ha hb => hN.sweep hM h ha hb) f hf hfB hfC
    hBo hfp hBM dirs hdirs hK₀B hK₀ hcross hd₀ hd

/-- **A monogon crossed by the rest of the diagram.**  A diagram with a loop `C` through a
marked point `p`, bounding a disc whose only marked point is `p`, is `0`, also when the rest
`K₀` of the diagram crosses the disc transversally to `C`: rays starting at `p` into the disc,
and anything else. -/
theorem IsStateSum.monogon_of_crosses (hN : IsStateSum M N) (hM : M.Finite) {B C K₀ : Set S}
    {p : S} (hB : IsDisk B C) (hBo : IsOpen (B \ C)) (hBM : B ∩ M = {p}) (hp : p ∈ C)
    (hK₀ : IsClosed K₀) (hcross : ∀ x ∈ K₀ ∩ C, x ≠ p → CrossesAt K₀ C x)
    (hd : IsCurveDiagram M (K₀ ∪ C)) :
    N (K₀ ∪ C) = 0 :=
  hN.monogon_of_crosses_of (fun _ _ _ _ _ _ h ha hb => hN.sweep hM h ha hb) hB hBo hBM hp hK₀
    hcross hd

/-- **A loop around a marked point, crossed by the rest of the diagram.**  A loop `C` bounding
a disc whose only marked point `p` is off `C` is `2`, also when the rest `K₀` of the diagram
crosses the disc transversally to `C`: rays ending at `p`, and anything else. -/
theorem IsStateSum.puncture_of_crosses (hN : IsStateSum M N) (hM : M.Finite) {B C K₀ : Set S}
    {p : S} (hB : IsDisk B C) (hBo : IsOpen (B \ C)) (hBM : B ∩ M = {p}) (hp : p ∉ C)
    (hK₀ : IsClosed K₀) (hcross : ∀ x ∈ K₀ ∩ C, CrossesAt K₀ C x)
    (hd₀ : IsCurveDiagram M K₀) (hd : IsCurveDiagram M (K₀ ∪ C)) :
    N (K₀ ∪ C) = (2 : ℤ) • N K₀ :=
  IsStateSum.puncture_of_crosses_of (hN.monogon_of_crosses hM) (hN.puncture_of_star hM) hN hM hB
    hBo hBM hp hK₀ hcross hd₀ hd

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A loop of one of two transverse diagrams.**  If `L` is `L'` with a loop that bounds a
disc without marked points off `L'`, and `K` is transverse to `L`, then
`N (K ∪ L) = -2 N (K ∪ L')`. -/
theorem IsStateSum.union_loop (hSM : IsMarkedSurface I S M) (hN : IsStateSum M N)
    {K L L' : Set S} (hK : IsCurveDiagram M K) (hL' : IsCurveDiagram M L')
    (hKL : Transverse M K L) (hu : IsCurveDiagram M (K ∪ L)) (h : IsLoopRemoval M L L' ∅) :
    N (K ∪ L) = (-2 : ℤ) • N (K ∪ L') :=
  IsStateSum.union_loop_of
    (fun _ _ _ hB hBM hK₀ hcross hd₀ hd =>
      hN.loop_of_crosses hSM.finite hB (hB.isOpen_diff_of_isMarkedSurface hSM) hBM hK₀ hcross
        hd₀ hd)
    hK hL' hKL hu h

/-- **A loop of one of two transverse diagrams around a marked point.**  If `L` is `L'` with a
loop that bounds a disc off `L'` with the single marked point `p`, and `K` is transverse to
`L`, then `N (K ∪ L) = 2 N (K ∪ L')`. -/
theorem IsStateSum.union_puncture (hSM : IsMarkedSurface I S M) (hN : IsStateSum M N)
    {K L L' : Set S} {p : S} (hK : IsCurveDiagram M K) (hL' : IsCurveDiagram M L')
    (hKL : Transverse M K L) (hu : IsCurveDiagram M (K ∪ L)) (h : IsLoopRemoval M L L' {p}) :
    N (K ∪ L) = (2 : ℤ) • N (K ∪ L') :=
  IsStateSum.union_puncture_of
    (fun _ _ _ _ hB hBM hp hK₀ hcross hd₀ hd =>
      hN.puncture_of_crosses hSM.finite hB (hB.isOpen_diff_of_isMarkedSurface hSM) hBM hp hK₀
        hcross hd₀ hd)
    hK hL' hKL hu h

/-- **A monogon of one of two transverse diagrams.**  If `L` has a monogon and `K` is
transverse to `L`, then `N (K ∪ L) = 0`. -/
theorem IsStateSum.union_monogon (hSM : IsMarkedSurface I S M) (hN : IsStateSum M N)
    {K L : Set S} (hK : IsCurveDiagram M K) (hKL : Transverse M K L)
    (hu : IsCurveDiagram M (K ∪ L)) (h : HasMonogon M L) : N (K ∪ L) = 0 :=
  IsStateSum.union_monogon_of
    (fun _ _ _ _ hB hBM hp hK₀ hcross hd =>
      hN.monogon_of_crosses hSM.finite hB (hB.isOpen_diff_of_isMarkedSurface hSM) hBM hp hK₀
        hcross hd)
    hK hKL hu h

end Surface

end MarkedSurface
