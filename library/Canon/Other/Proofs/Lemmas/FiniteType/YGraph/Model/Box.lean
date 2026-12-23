import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube

/-!
# Models of a Y-graph among three vertical lines

In the coordinates (point of the plane, time) the box is the product of `(0, 4) × (-1, 1)` with the
unit of time; it holds three vertical lines over the standard positions. In a model a chart of
the handlebody lies in the box off the lines, and a gluing of surgery on its six curves, the
identity off a compact part of the box, makes the lines a track that is deformed to the track of a
word of a conjugate of the Borromean braid or of its inverse.

## Main definitions

* `Canon.YGraphModel.box`, `Canon.YGraphModel.boxPoint`: the box and its coordinates.
* `Canon.YGraphModel.IsBoxModel`: the models.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.YGraphModel

open StrandSystem
open UnknotTube (V)

/-- The box: abscissa in `(0, 4)`, ordinate in `(-1, 1)`, time in `(0, 1)`. -/
def box : Set V :=
  {p | p 0 ∈ Ioo (0 : ℝ) 4 ∧ p 1 ∈ Ioo (-1 : ℝ) 1 ∧ p 2 ∈ Ioo (0 : ℝ) 1}

/-- The point of space of a point of the plane at a time. -/
def boxPoint (v : ℝ × ℝ) (t : ℝ) : V :=
  !₂[v.1, v.2, t]

/-- The chart `e` of the handlebody and the gluing `ψ` of surgery on its six curves make three
vertical lines the track `U`, deformed to the track of the word `J`. -/
structure IsBoxModel (e : V → V) (θ σ : Bool × Fin 3 → Circle × ℂ → V) (ψ : V → V) (K : Set V)
    (U : Track 3) (J : BraidWord 3) : Prop where
  /-- The chart is a Y-graph in space. -/
  isYGraph : IsYGraph (standardOrientation 3) e
  /-- The tubes are standard. -/
  isStandardTubes : IsStandardYGraphTubes θ
  /-- The tubes lie in a compact part of the handlebody. -/
  exists_compact : ∃ C, IsCompact C ∧ C ⊆ yGraphDomain ∧ ∀ c, range (θ c) ⊆ C
  /-- The handlebody lies in the box off the three lines. -/
  mem_box : ∀ p ∈ yGraphDomain, e p ∈ box ∧ ∀ q t, e p ≠ boxPoint (base (n := 3) q) t
  /-- The images of the tubes are Seifert framed in space. -/
  seifertFramed : ∀ c,
    IsSeifertFramedTube (standardOrientation 3) (e '' yGraphComponent c) (e ∘ θ c)
  /-- The gluing of surgery on them. -/
  gluing : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3)
    (fun c => e ∘ θ c) σ ψ
  /-- Its support is compact. -/
  isCompact : IsCompact K
  /-- Its support is inside the box. -/
  subset_box : K ⊆ box
  /-- The tubes are in the support. -/
  range_subset : ∀ c, range (e ∘ θ c) ⊆ K
  /-- Off the support the gluing is the identity. -/
  fix : ∀ p ∉ K, ψ p = p
  /-- The track takes at most one unit of time. -/
  len_le : U.len ≤ 1
  /-- It is pure. -/
  perm_eq : U.perm = 1
  /-- The gluing makes the lines the track, keeping the time parameter. -/
  map_line : ∀ q t, ψ (boxPoint (base q) t) = boxPoint (U.point q t) t
  /-- The track is deformed to that of the word, with fixed ends. -/
  exists_family : ∃ H : ℝ → Fin 3 → ℝ → ℝ × ℝ,
    (∀ q, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 q x.2) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ q t, t ≤ 0 ∨ 1 ≤ t → H u q t = base q) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun q => H u q t) ∧
    (∀ q t, H 0 q t = (BraidWord.track J).point q (t * J.length)) ∧
    ∀ q t, H 1 q t = U.point q t
  /-- The word gives a conjugate of the Borromean braid or of its inverse. -/
  exists_conj : ∃ g : BraidGroup 3,
    BraidGroup.ofWord J = g * BraidGroup.borromeanBraid 3 * g⁻¹ ∨
      BraidGroup.ofWord J = g * (BraidGroup.borromeanBraid 3)⁻¹ * g⁻¹

end Canon.YGraphModel

end
