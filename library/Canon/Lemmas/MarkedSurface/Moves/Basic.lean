/-
Moves of a curve diagram on a marked surface: the vocabulary.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Canon.Lemmas.Jordan.Arc

/-!
# Crosscut moves and cone moves

An ambient isotopy of a curve diagram without crossings is replaced, step by step, by two kinds of
moves that change the diagram inside one disc of the surface.  This file fixes the vocabulary.

## Main definitions

* `MarkedSurface.IsCrosscutMove M B C L L'`: in the disc `B` with boundary circle `C`, which
  contains no marked point, the crosscut `L ∩ B` is replaced by the crosscut `L' ∩ B`.
* `MarkedSurface.IsConeMove M K L L' m`: in a chart disc at the marked point `m` in which `K` and
  `L` are stars, the rays of `L` are replaced by arcs from `m` to the same end points.
-/

open Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- `L'` comes from `L` by a *crosscut move* in the closed disc `B` with boundary circle `C`:
the disc lies in a planar chart and contains no marked point; `L` is transverse to `C` and meets
it in exactly two points `a`, `b`; `L ∩ B` and `L' ∩ B` are arcs from `a` to `b`; and `L`, `L'`
agree on an open set that contains `C` and the complement of `B`. -/
structure IsCrosscutMove (M B C L L' : Set S) : Prop where
  /-- The disc. -/
  isDisk : IsDisk B C
  /-- The disc lies in a planar chart. -/
  chart : ∃ e : OpenPartialHomeomorph S ℂ, B ⊆ e.source
  /-- The disc contains no marked point. -/
  disjoint : Disjoint B M
  /-- The two sets agree near the boundary circle and outside the disc. -/
  eqOn : ∃ U : Set S, IsOpen U ∧ C ∪ Bᶜ ⊆ U ∧ L ∩ U = L' ∩ U
  /-- Both sets meet the disc in an arc between the same two points of the boundary circle. -/
  arcs : ∃ a b : S, a ≠ b ∧ L ∩ C = {a, b} ∧ Jordan.IsArc (L ∩ B) a b ∧ Jordan.IsArc (L' ∩ B) a b
  /-- The set is transverse to the boundary circle. -/
  transverse : Transverse M L C

/-- `L'` comes from `L` by a *cone move* at the marked point `m` relative to `K`: in a planar or
half-planar chart at `m` whose image contains the closed unit disc and whose domain contains no
other marked point, `K` and `L` are stars with disjoint sets of unit directions; `L'` agrees with
`L` outside a compact subset of the open unit disc of the chart; and in the closed unit disc `L'`
consists of arcs from `m` to the end points of the rays of `L` on the unit circle, one for each
ray, any two of which meet in `m` only. -/
def IsConeMove (M K L L' : Set S) (m : S) : Prop :=
  m ∈ M ∧ ∃ dK dL : Finset ℂ, Disjoint dK dL ∧ (∀ v ∈ dK ∪ dL, ‖v‖ = 1) ∧
    ((∃ e : OpenPartialHomeomorph S ℂ, m ∈ e.source ∧ e m = 0 ∧
        Metric.closedBall 0 1 ⊆ e.target ∧ e.source ∩ M = {m} ∧
        e '' (K ∩ e.source) = star dK ∩ e.target ∧ e '' (L ∩ e.source) = star dL ∩ e.target ∧
        (∃ A : Set ℂ, IsCompact A ∧ A ⊆ Metric.ball 0 1 ∧
          L' \ e.symm '' A = L \ e.symm '' A) ∧
        ∃ arc : ℂ → Set S, (∀ v ∈ dL, Jordan.IsArc (arc v) m (e.symm v)) ∧
          (∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m}) ∧
          L' ∩ e.symm '' Metric.closedBall 0 1 = ⋃ v ∈ dL, arc v) ∨
      (∃ e : OpenPartialHomeomorph S halfPlane, m ∈ e.source ∧ (e m : ℂ) = 0 ∧
        {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} ⊆ e.target ∧ e.source ∩ M = {m} ∧
        (∀ v ∈ dK ∪ dL, 0 < v.im) ∧
        e '' (K ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star dK ∩ e.target ∧
        e '' (L ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star dL ∩ e.target ∧
        (∃ A : Set halfPlane, IsCompact A ∧ A ⊆ {z : halfPlane | ‖(z : ℂ)‖ < 1} ∧
          L' \ e.symm '' A = L \ e.symm '' A) ∧
        ∃ arc : ℂ → Set S,
          (∀ v ∈ dL, ∃ z : halfPlane, (z : ℂ) = v ∧ Jordan.IsArc (arc v) m (e.symm z)) ∧
          (∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m}) ∧
          L' ∩ e.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} = ⋃ v ∈ dL, arc v))

end MarkedSurface
