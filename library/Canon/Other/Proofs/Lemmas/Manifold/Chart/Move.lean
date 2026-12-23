import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Moves of a manifold read in one chart

A bijection of part of the target of a chart that is the identity outside a compact part of the
target gives a map of the manifold that is the identity outside the chart. Over an open set that
the chart shows as that part it is a diffeomorphism, and it preserves orientations when that part
is connected and not all of it is moved.

## Main definitions

* `Canon.chartMove`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {W V : Type*}

open scoped Classical in
/-- The map that is `g` in the chart `β` and the identity outside the chart. -/
def chartMove (β : PartialEquiv W V) (g : V → V) : W → W :=
  β.source.piecewise (fun w => β.symm (g (β w))) id

lemma chartMove_of_mem {β : PartialEquiv W V} {g : V → V} {w : W} (hw : w ∈ β.source) :
    chartMove β g w = β.symm (g (β w)) := by
  classical exact piecewise_eq_of_mem _ _ _ hw

lemma chartMove_of_notMem {β : PartialEquiv W V} {g : V → V} {w : W} (hw : w ∉ β.source) :
    chartMove β g w = w := by
  classical exact piecewise_eq_of_notMem _ _ _ hw

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]

variable (J) in
/-- The data of a move in the chart `β`: inverse smooth maps `g` and `g'` of the part `S` of the
target that shows the open set `O`, both the identity outside the compact set `C`. -/
structure IsChartMove (β : PartialEquiv W V) (O : Set W) (S : Set V) (g g' : V → V) (C : Set V) :
    Prop where
  isOpen_source : IsOpen β.source
  smooth : ContMDiffOn J 𝓘(ℝ, V) ∞ β β.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, V) J ∞ β.symm β.target
  isOpen : IsOpen O
  subset_target : S ⊆ β.target
  mem_iff : ∀ w ∈ β.source, w ∈ O ↔ β w ∈ S
  smoothOn : ContDiffOn ℝ ∞ g S
  smoothOn_inv : ContDiffOn ℝ ∞ g' S
  mapsTo : MapsTo g S S
  mapsTo_inv : MapsTo g' S S
  left_inv : ∀ z ∈ S, g' (g z) = z
  right_inv : ∀ z ∈ S, g (g' z) = z
  isCompact : IsCompact C
  compact_subset : C ⊆ β.target
  eq_self : ∀ z ∈ S, z ∉ C → g z = z

namespace IsChartMove

variable {β : PartialEquiv W V} {O : Set W} {S : Set V} {g g' : V → V} {C : Set V}
  (h : IsChartMove J β O S g g' C)
include h

theorem symm : IsChartMove J β O S g' g C where
  __ := h
  smoothOn := h.smoothOn_inv
  smoothOn_inv := h.smoothOn
  mapsTo := h.mapsTo_inv
  mapsTo_inv := h.mapsTo
  left_inv := h.right_inv
  right_inv := h.left_inv
  eq_self z hz hzC := by
    have := h.left_inv z hz
    rwa [h.eq_self z hz hzC] at this

lemma mapsTo_move : MapsTo (chartMove β g) O O := fun w hw => by
  by_cases hs : w ∈ β.source
  · rw [chartMove_of_mem hs]
    have hS := h.mapsTo ((h.mem_iff w hs).1 hw)
    refine (h.mem_iff _ (β.map_target (h.subset_target hS))).2 ?_
    rwa [β.right_inv (h.subset_target hS)]
  · rwa [chartMove_of_notMem hs]

lemma left_inv_move {w : W} (hw : w ∈ O) : chartMove β g' (chartMove β g w) = w := by
  by_cases hs : w ∈ β.source
  · have hS := (h.mem_iff w hs).1 hw
    have hT := h.subset_target (h.mapsTo hS)
    rw [chartMove_of_mem hs, chartMove_of_mem (β.map_target hT), β.right_inv hT,
      h.left_inv _ hS, β.left_inv hs]
  · rw [chartMove_of_notMem hs, chartMove_of_notMem hs]

/-- Away from the compact set the move rests. -/
lemma move_eq_self {w : W} (hw : w ∈ O) (hC : w ∉ β.symm '' C) : chartMove β g w = w := by
  by_cases hs : w ∈ β.source
  · rw [chartMove_of_mem hs, h.eq_self _ ((h.mem_iff w hs).1 hw)
      (fun hc => hC ⟨β w, hc, β.left_inv hs⟩), β.left_inv hs]
  · exact chartMove_of_notMem hs

variable [T2Space W]

lemma isClosed_image : IsClosed (β.symm '' C) :=
  (h.isCompact.image_of_continuousOn (h.smooth_symm.continuousOn.mono h.compact_subset)).isClosed

/-- Away from the compact set the move is the identity as a germ. -/
lemma move_eventuallyEq {w : W} (hw : w ∈ O) (hC : w ∉ β.symm '' C) :
    chartMove β g =ᶠ[𝓝 w] id := by
  filter_upwards [h.isOpen.mem_nhds hw, h.isClosed_image.isOpen_compl.mem_nhds hC] with u hu hu'
    using h.move_eq_self hu hu'

/-- The move is smooth on the open set. -/
theorem contMDiffOn_move : ContMDiffOn J J ∞ (chartMove β g) O := fun w hw => by
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hs : w ∈ β.source
  · have hon : ContMDiffOn J J ∞ (β.symm ∘ g ∘ β) (β.source ∩ O) :=
      (h.smooth_symm.mono h.subset_target).comp
        (h.smoothOn.contMDiffOn.comp (h.smooth.mono inter_subset_left)
          fun u hu => (h.mem_iff u hu.1).1 hu.2)
        fun u hu => h.mapsTo ((h.mem_iff u hu.1).1 hu.2)
    refine (hon.contMDiffAt ((h.isOpen_source.inter h.isOpen).mem_nhds ⟨hs, hw⟩)
      ).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen_source.mem_nhds hs] with u hu using chartMove_of_mem hu
  · refine contMDiffAt_id.congr_of_eventuallyEq (h.move_eventuallyEq hw ?_)
    rintro ⟨z, hz, rfl⟩
    exact hs (β.map_target (h.compact_subset hz))

variable [FiniteDimensional ℝ E] [IsManifold J ∞ W] {o : ManifoldOrientation J W}

/-- The move preserves orientations. -/
theorem preservesOrientationAt_move (hS : IsPreconnected S) (hne : ∃ z ∈ S, z ∉ C) {w : W}
    (hw : w ∈ O) : PreservesOrientationAt o o (chartMove β g) w := by
  have : IsManifold J 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hrest : ∀ {u}, u ∈ O → u ∉ β.symm '' C →
      PreservesOrientationAt o o (chartMove β g) u := fun hu hC =>
    (preservesOrientationAt_id _).congr (h.move_eventuallyEq hu hC)
  by_cases hs : w ∈ β.source
  swap
  · refine hrest hw ?_
    rintro ⟨z, hz, rfl⟩
    exact hs (β.map_target (h.compact_subset hz))
  obtain ⟨z, hzS, hzC⟩ := hne
  have hsub : ∀ u ∈ β.symm '' S, u ∈ O := by
    rintro _ ⟨a, ha, rfl⟩
    exact (h.mem_iff _ (β.map_target (h.subset_target ha))).2
      (by rwa [β.right_inv (h.subset_target ha)])
  have hd : ∀ u ∈ O, MDifferentiableAt J J (chartMove β g) u := fun u hu =>
    (h.contMDiffOn_move.contMDiffAt (h.isOpen.mem_nhds hu)).mdifferentiableAt (by simp)
  refine PreservesOrientationAt.of_isPreconnected
    (hS.image _ (h.smooth_symm.continuousOn.mono h.subset_target))
    (fun u hu => (h.contMDiffOn_move.contMDiffAt (h.isOpen.mem_nhds (hsub u hu))).of_le (by simp))
    (fun u hu => ?_) (mem_image_of_mem _ hzS) (hrest (hsub _ (mem_image_of_mem _ hzS)) ?_)
    ⟨β w, (h.mem_iff w hs).1 hw, β.left_inv hs⟩
  · have hu' := hsub u hu
    have he : chartMove β g' ∘ chartMove β g =ᶠ[𝓝 u] id :=
      eventually_of_mem (h.isOpen.mem_nhds hu') fun v hv => h.left_inv_move hv
    have hc : (mfderiv J J (chartMove β g') (chartMove β g u)).comp
        (mfderiv J J (chartMove β g) u) = ContinuousLinearMap.id ℝ E :=
      (mfderiv_comp u ((h.symm.contMDiffOn_move.contMDiffAt
        (h.isOpen.mem_nhds (h.mapsTo_move hu'))).mdifferentiableAt (by simp)) (hd u hu')).symm.trans
        (he.mfderiv_eq.trans mfderiv_id)
    have hinj : Injective (differential J J (chartMove β g) u) := fun a b hab =>
      (DFunLike.congr_fun hc a).symm.trans
        ((congrArg (mfderiv J J (chartMove β g') (chartMove β g u)) hab).trans
          (DFunLike.congr_fun hc b))
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (differential J J (chartMove β g) u).toLinearMap)).1 hinj⟩
  · rintro ⟨a, ha, e⟩
    refine hzC ?_
    rwa [← β.right_inv (h.subset_target hzS), ← e, β.right_inv (h.compact_subset ha)]

end IsChartMove

end Canon

end
