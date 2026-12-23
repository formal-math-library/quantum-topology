/-
The topology of the collapse of a surface cut along a circle, followed by the pinch.
-/
import Canon.Lemmas.DecompositionSpace.Quotient
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Data
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocalAtTarget

/-!
# The collapse followed by the pinch

The collapse of a surface onto the surface cut along a circle, followed by the pinch of the two
centres, is a closed map onto a Hausdorff space whose fibres are connected: the circle and the
points off it.  So it is a homeomorphism off the circle, and it matches the connected components.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.t2Space_pinch`: pinched compact Hausdorff spaces are
  Hausdorff.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.preimage_connectedComponent_pinch`: the
  components correspond.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.isHomeomorph_restrictPreimage_pinch`: off
  the double point the map is a homeomorphism.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (Pinch pinchMap pinchMap_eq_iff pinchMap_left_eq_right)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- A compact Hausdorff space with two points identified is Hausdorff. -/
theorem t2Space_pinch {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] (p q : X) :
    T2Space (Pinch p q) := by
  refine DecompositionSpace.t2Space_quotient ?_
  rw [show {z : X × X | BordismB.pinchSetoid p q z.1 z.2} = diagonal X ∪ {(p, q), (q, p)} from
    Set.ext fun z => by
      change (z.1 = z.2 ∨ z.1 = p ∧ z.2 = q ∨ z.1 = q ∧ z.2 = p) ↔ _
      simp only [mem_union, mem_diagonal_iff, mem_insert_iff, mem_singleton_iff, Prod.ext_iff]]
  exact isClosed_diagonal.union (Set.toFinite _).isClosed

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P]
  [IsManifold (𝓡 2) ∞ P]
  {o : Orientation (𝓡 2) P} {φ : EuclideanSpace ℝ (Fin 2) → P} {A : Type}
  [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] {oA : Orientation (𝓡 2) A} {i : Bool → EuclideanSpace ℝ (Fin 2) → A}
  {R ε : ℝ} {c : P → A}

/-- The circle is the fibre of the double point. -/
theorem IsCutAlong.pinchMap_collapse_eq_iff (hc : IsCutAlong o φ oA i R ε c) (y : P) :
    pinchMap (i true 0) (i false 0) (c y) = pinchMap (i true 0) (i false 0) (i true 0) ↔
      y ∈ φ '' sphere 0 1 := by
  refine ⟨fun h => by_contra fun hy => hc.bijOn_collapse.mapsTo hy ?_,
    fun hy => by rw [hc.collapse_circle y hy]⟩
  rcases (pinchMap_eq_iff _ _ _ _).1 h with h' | ⟨h', -⟩ | ⟨h', -⟩ <;> simp [h']

/-- Off the circle different points stay different. -/
theorem IsCutAlong.eq_of_pinchMap_collapse_eq (hc : IsCutAlong o φ oA i R ε c) {y z : P}
    (hy : y ∉ φ '' sphere 0 1)
    (h : pinchMap (i true 0) (i false 0) (c z) = pinchMap (i true 0) (i false 0) (c y)) :
    z = y := by
  have hy' := hc.bijOn_collapse.mapsTo hy
  have hz : z ∉ φ '' sphere 0 1 := fun hz =>
    hy ((hc.pinchMap_collapse_eq_iff y).1 (h.symm.trans ((hc.pinchMap_collapse_eq_iff z).2 hz)))
  rcases (pinchMap_eq_iff _ _ _ _).1 h with h' | ⟨-, h'⟩ | ⟨-, h'⟩
  · exact hc.bijOn_collapse.injOn hz hy h'
  · exact (hy' (Or.inr h')).elim
  · exact (hy' (Or.inl h')).elim

/-- The collapse followed by the pinch is onto. -/
theorem IsCutAlong.surjective_pinch (hc : IsCutAlong o φ oA i R ε c) :
    Surjective fun y => pinchMap (i true 0) (i false 0) (c y) := by
  intro z
  obtain ⟨x, rfl⟩ : ∃ x, pinchMap (i true 0) (i false 0) x = z := Quotient.exists_rep z
  by_cases hx : x ∈ ({i true 0, i false 0} : Set A)
  · refine ⟨φ (BordismB.MarkedSurface.polar 1 0), ?_⟩
    refine ((hc.pinchMap_collapse_eq_iff _).2
      ⟨_, mem_sphere_zero_iff_norm.2 (norm_polar zero_le_one 0), rfl⟩).trans ?_
    rcases hx with rfl | hx
    · rfl
    · rw [mem_singleton_iff.1 hx]
      exact pinchMap_left_eq_right _ _
  · obtain ⟨y, -, rfl⟩ := hc.bijOn_collapse.surjOn hx
    exact ⟨y, rfl⟩

/-- Every fibre is connected: it is the circle or a point. -/
theorem IsCutAlong.isConnected_fibre_pinch (hc : IsCutAlong o φ oA i R ε c)
    (hφ : ContinuousOn φ (sphere 0 1)) (z : Pinch (i true 0) (i false 0)) :
    IsConnected ((fun y => pinchMap (i true 0) (i false 0) (c y)) ⁻¹' {z}) := by
  obtain ⟨y, rfl⟩ := hc.surjective_pinch z
  by_cases hy : y ∈ φ '' sphere 0 1
  · convert (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one).image φ hφ using 1
    ext z
    rw [mem_preimage, mem_singleton_iff]
    show pinchMap (i true 0) (i false 0) (c z) = pinchMap (i true 0) (i false 0) (c y) ↔ _
    rw [(hc.pinchMap_collapse_eq_iff y).2 hy, hc.pinchMap_collapse_eq_iff]
  · convert isConnected_singleton (x := y) using 1
    ext z
    exact ⟨fun h => hc.eq_of_pinchMap_collapse_eq hy h, by rintro rfl; rfl⟩

variable [T2Space A] [CompactSpace A] [CompactSpace P]

/-- **The connected components correspond.** -/
theorem IsCutAlong.preimage_connectedComponent_pinch (hc : IsCutAlong o φ oA i R ε c)
    (hφ : ContinuousOn φ (sphere 0 1))
    (hk : Continuous fun y => pinchMap (i true 0) (i false 0) (c y)) (y : P) :
    (fun y => pinchMap (i true 0) (i false 0) (c y)) ⁻¹'
        connectedComponent (pinchMap (i true 0) (i false 0) (c y)) = connectedComponent y :=
  have := t2Space_pinch (i true 0) (i false 0)
  (hk.isClosedMap.isQuotientMap hk hc.surjective_pinch).isCoinducing.preimage_connectedComponent
    (hc.isConnected_fibre_pinch hφ) y

/-- **Off the double point the map is a homeomorphism.** -/
theorem IsCutAlong.isHomeomorph_restrictPreimage_pinch (hc : IsCutAlong o φ oA i R ε c)
    (hk : Continuous fun y => pinchMap (i true 0) (i false 0) (c y)) :
    IsHomeomorph (({pinchMap (i true 0) (i false 0) (i true 0)} : Set _)ᶜ.restrictPreimage
      fun y => pinchMap (i true 0) (i false 0) (c y)) := by
  have := t2Space_pinch (i true 0) (i false 0)
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨hk.restrictPreimage, IsClosedMap.restrictPreimage hk.isClosedMap _, fun y z h => ?_,
      fun z => ?_⟩
  · refine Subtype.ext (hc.eq_of_pinchMap_collapse_eq (fun hz => z.2 ?_) (congrArg Subtype.val h))
    exact (hc.pinchMap_collapse_eq_iff z).2 hz
  · obtain ⟨y, hy⟩ := hc.surjective_pinch z
    exact ⟨⟨y, fun h => z.2 (hy ▸ h)⟩, Subtype.ext hy⟩

end FarTopology.ConformalBlocks.CurveGlueing

end
