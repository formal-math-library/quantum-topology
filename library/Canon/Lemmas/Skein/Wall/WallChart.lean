/-
Existence of wall charts at the points of a wall curve, and of fibre charts off the wall.
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.LevelChart
import Canon.Lemmas.Skein.FiniteGeneration.CutSystem

/-!
# Wall charts exist

Let `W` be a wall curve of an oriented surface `S` (`Skein.IsWallCurve`): a closed subset off the
boundary which is, near each of its points, the zero set of a smooth function with nonzero
differential.

* `Skein.KRel.exists_isWallChart`: around every point of `W`, inside any neighbourhood of it,
  there is a wall chart (`Skein.KRel.IsWallChart`): a chart of the surface onto the plane in
  which `W` is the line where the first coordinate vanishes, sending the point to the origin,
  with a fibre chart of the thickened surface over it in which the height is the third
  coordinate.
* `Skein.KRel.exists_isFibreChart_disjoint`: around every interior point off a closed set, inside
  any neighbourhood of it, there is such a fibre chart whose domain does not meet the closed
  set.

* `Skein.IsWallCurve.exists_isWallChart`: every point of a wall curve lies in the domain of a
  wall chart.
* `Skein.IsWallCurve.exists_openPartialHomeomorph`: the chart of the surface alone, without
  orientation: a chart onto the plane in which `W` is the line where the first coordinate
  vanishes.

The charts are those of `Skein.Fibred.exists_isFibreChart_levelSet` and
`Skein.Fibred.exists_isFibreChart_height`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Wall charts.**  Let `W` be a wall curve of the oriented surface `S`.  Around every point
`x` of `W`, and inside any neighbourhood `U` of `x`, there is a wall chart: a chart `e` of `S`
onto the plane, sending `x` to the origin, in which `W` is the line where the first coordinate
vanishes, and a fibre chart `ψ` of the thickened surface over `e` in which the height is the
third coordinate. -/
theorem exists_isWallChart (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    {W : Set S} (hW : IsWallCurve I W) {x : S} (hx : x ∈ W) {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ U := by
  obtain ⟨V, hV, φ, hφ, hWV, hdφ⟩ := hW.2.2 x hx
  have hxV : x ∈ V := mem_of_mem_nhds hV
  have hxi : I.IsInteriorPoint x := by
    rcases I.isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact h
    · exact absurd h (disjoint_left.1 hW.2.1 hx)
  have hφx : φ x = 0 := by
    have h : x ∈ {z ∈ V | φ z = 0} := hWV ▸ ⟨hx, hxV⟩
    exact h.2
  obtain ⟨e, ψ, hψ, hheight, hxe, hex, heVU, hwall⟩ :=
    Fibred.exists_isFibreChart_levelSet hE o hxi (Filter.inter_mem hV hU)
      (hφ.mono inter_subset_left) hφx (hdφ x ⟨hx, hxV⟩)
  refine ⟨e, ψ, ⟨hψ, hheight, fun y hy => ?_⟩, hxe, hex, fun y hy => (heVU hy).2⟩
  rw [← hwall y hy]
  have hyV : y ∈ V := (heVU hy).1
  constructor
  · intro hyW
    have h : y ∈ {z ∈ V | φ z = 0} := hWV ▸ ⟨hyW, hyV⟩
    exact h.2
  · intro h0
    have h : y ∈ W ∩ V := hWV ▸ (⟨hyV, h0⟩ : y ∈ {z ∈ V | φ z = 0})
    exact h.1

/-- **Fibre charts off the wall.**  Let `W` be a closed subset of the oriented surface `S`.
Around every interior point `x` of `S` off `W`, and inside any neighbourhood `U` of `x`, there
is a chart `e` of `S` onto the plane, sending `x` to the origin, whose domain does not meet `W`,
and a fibre chart `ψ` of the thickened surface over `e` in which the height is the third
coordinate. -/
theorem exists_isFibreChart_disjoint (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsClosed W) {x : S}
    (hx : I.IsInteriorPoint x) (hxW : x ∉ W) {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ e ψ, Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ ∧ (∀ q, (ψ q).2 = q 2) ∧
      x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ U ∧ Disjoint e.source W := by
  obtain ⟨e, ψ, hψ, hheight, hxe, hex, heU⟩ :=
    Fibred.exists_isFibreChart_height hE o hx
      (Filter.inter_mem hU (hW.isOpen_compl.mem_nhds hxW))
  exact ⟨e, ψ, hψ, hheight, hxe, hex, fun y hy => (heU hy).1,
    disjoint_left.2 fun y hy => (heU hy).2⟩

/-- Every point of a wall curve lies in the domain of a wall chart. -/
theorem _root_.Skein.IsWallCurve.exists_isWallChart {W : Set S} (hW : IsWallCurve I W)
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) :
    ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source := by
  intro x hx
  obtain ⟨e, ψ, h, hxe, -, -⟩ := KRel.exists_isWallChart hE o hW hx Filter.univ_mem
  exact ⟨e, ψ, h, hxe⟩

/-- **Charts of the surface along a wall curve.**  Around every point `x` of a wall curve `W`,
and inside any neighbourhood `U` of `x`, there is a chart of the surface onto the whole plane,
smooth with smooth inverse, with domain consisting of interior points, which sends `x` to the
origin and in which `W` is the line where the first coordinate vanishes. -/
theorem _root_.Skein.IsWallCurve.exists_openPartialHomeomorph {W : Set S}
    (hW : IsWallCurve I W) (hE : Module.finrank ℝ E = 2) {x : S} (hx : x ∈ W) {U : Set S}
    (hU : U ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source ∧ e x = 0 ∧
      e.source ⊆ U ∧ e.target = univ ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ e.symm ∧
      (∀ y ∈ e.source, I.IsInteriorPoint y) ∧ ∀ y ∈ e.source, (y ∈ W ↔ e y 0 = 0) := by
  obtain ⟨V, hV, φ, hφ, hWV, hdφ⟩ := hW.2.2 x hx
  have hxV : x ∈ V := mem_of_mem_nhds hV
  have hxi : I.IsInteriorPoint x := by
    rcases I.isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact h
    · exact absurd h (disjoint_left.1 hW.2.1 hx)
  have hφx : φ x = 0 := by
    have h : x ∈ {z ∈ V | φ z = 0} := hWV ▸ ⟨hx, hxV⟩
    exact h.2
  obtain ⟨e, hxe, hex, heVU, het, hes, hesymm, heint, hwall⟩ :=
    Manifold.exists_openPartialHomeomorph_levelSet hE hxi (Filter.inter_mem hV hU)
      (hφ.mono inter_subset_left) hφx (hdφ x ⟨hx, hxV⟩)
  refine ⟨e, hxe, hex, fun y hy => (heVU hy).2, het, hes, hesymm, heint, fun y hy => ?_⟩
  rw [← hwall y hy]
  have hyV : y ∈ V := (heVU hy).1
  constructor
  · intro hyW
    have h : y ∈ {z ∈ V | φ z = 0} := hWV ▸ ⟨hyW, hyV⟩
    exact h.2
  · intro h0
    have h : y ∈ W ∩ V := hWV ▸ (⟨hyV, h0⟩ : y ∈ {z ∈ V | φ z = 0})
    exact h.1

end Skein.KRel
