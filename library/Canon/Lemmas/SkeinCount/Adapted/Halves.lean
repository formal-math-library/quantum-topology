/-
The two halves of the chain of a brane in adapted coordinates.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.SkeinCount.Adapted.Chain
import Canon.Lemmas.SkeinCount.BraneFamily

/-!
# The halves of the chain in adapted coordinates

Adapted coordinates carry the four-chain of a brane to the union of the half-spaces
`{y₁ = y₂ = 0, y₃ ≥ 0}` and `{y₁ = y₂ = 0, y₃ ≤ 0}`, and the oriented Lagrangian, whose double it
bounds, to `ℝ³`.

## Main result

* `SkeinsOnBranes.BraneFamily.isAdaptedChart_iff_exists_halves`
-/

open Set Module Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ}

/-- The points of the chain over a chart near which the height times `e` is not negative. -/
def BraneFamily.chainHalf (B : BraneFamily σ IM M) (s : ℝ) (U : Set X) (Φ : X → Fin 3 → ℂ)
    (e : ℝ) : Set B.Chain :=
  {w | B.chainMap s w ∈ U ∧ ∀ᶠ w' in 𝓝 w, 0 ≤ e * (Φ (B.chainMap s w') 2).im}

namespace BraneFamily.IsPointChart

variable (h : B.IsPointChart s U Φ)
include h

/-- The points of the chain with a height are dense. -/
theorem exists_height_ne_zero {w : B.Chain} (hw : B.chainMap s w ∈ U) {N : Set B.Chain}
    (hN : N ∈ 𝓝 w) : ∃ w' ∈ N, B.chainMap s w' ∈ U ∧ (Φ (B.chainMap s w') 2).im ≠ 0 := by
  have hP : IsOpen (B.chainMap s ⁻¹' U) := h.1.preimage (B.contMDiff_chainMap_time s).continuous
  obtain ⟨w₁, hw₁, hi⟩ := mem_closure_iff_nhds.1 ((𝓡∂ 4).dense_interior w) _
    (interior_mem_nhds.2 (inter_mem hN (hP.mem_nhds hw)))
  have hw₁U : B.chainMap s w₁ ∈ U := (interior_subset hw₁).2
  have hfr : ∃ᶠ v : Fin 4 → ℝ in 𝓝 ((chainCoord ∘ Φ ∘ B.chainMap s) w₁), v 0 ≠ 0 :=
    mem_closure_iff_frequently.1 (((dense_compl_singleton (0 : ℝ)).preimage
      (isOpenMap_eval (0 : Fin 4))) _)
  rw [← map_nhds_eq_of_surjective_mfderiv ((h.contMDiffAt_chainCoord hw₁U).of_le (by simp))
    (h.bijective_mfderiv_chainCoord hw₁U).2 hi, frequently_map] at hfr
  obtain ⟨w', hw', hN'⟩ := (hfr.and_eventually (mem_interior_iff_mem_nhds.1 hw₁)).exists
  exact ⟨w', hN'.1, hN'.2, hw'⟩

/-- The interior points of the chain over the chart have a height. -/
theorem height_ne_zero_of_isInteriorPoint {w : B.Chain} (hw : B.chainMap s w ∈ U)
    (hi : (𝓡∂ 4).IsInteriorPoint w) : (Φ (B.chainMap s w) 2).im ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ : B.chainMap s w ∈ range (B.map s) := by
    by_contra hL
    exact h.height_ne_zero hw hL h0
  set w₁ := B.boundaryParam (Sum.inl m)
  have he : B.chainMap s w₁ = B.chainMap s w := (B.chainMap_boundaryParam s _).trans hm
  have hb : (𝓡∂ 4).IsBoundaryPoint w₁ := B.isBoundary.2.2.1.le (mem_range_self _)
  have hne : w ≠ w₁ := by
    rintro h1
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint w).1 hi (h1 ▸ hb)
  obtain ⟨N₀, N₁, hN₀, hN₁, hw₀, hw₁, hd⟩ := t2_separation hne
  have hP : IsOpen (B.chainMap s ⁻¹' U) := h.1.preimage (B.contMDiff_chainMap_time s).continuous
  have hG : (chainCoord ∘ Φ ∘ B.chainMap s) w₁ = (chainCoord ∘ Φ ∘ B.chainMap s) w :=
    congrArg (fun x => chainCoord (Φ x)) he
  have himg : (chainCoord ∘ Φ ∘ B.chainMap s) '' (N₀ ∩ B.chainMap s ⁻¹' U) ∈
      𝓝 ((chainCoord ∘ Φ ∘ B.chainMap s) w₁) := by
    rw [hG, ← map_nhds_eq_of_surjective_mfderiv ((h.contMDiffAt_chainCoord hw).of_le (by simp))
      (h.bijective_mfderiv_chainCoord hw).2 hi]
    exact image_mem_map ((hN₀.inter hP).mem_nhds ⟨hw₀, hw⟩)
  have hw₁U : B.chainMap s w₁ ∈ U := he ▸ hw
  obtain ⟨w', ⟨hw'N, w'', ⟨hw''N, hw''U⟩, hw''⟩, hw'U, hh⟩ := h.exists_height_ne_zero hw₁U
    (inter_mem (hN₁.mem_nhds hw₁) ((h.contMDiffAt_chainCoord hw₁U).continuousAt himg))
  obtain ⟨h1, h2, -⟩ := h.2.2.2.2.2.2.1 w' hw'U
  obtain ⟨h3, h4, -⟩ := h.2.2.2.2.2.2.1 w'' hw''U
  have hx : B.chainMap s w'' = B.chainMap s w' := h.2.1.injOn hw''U hw'U (by
    rw [← chainSection_chainCoord h3 h4, ← chainSection_chainCoord h1 h2]
    exact congrArg chainSection hw'')
  obtain ⟨_, -, hu⟩ := h.existsUnique_chainMap hw'U h1 h2 hh
  exact hd.le_bot ⟨hw''N, (hu w'' hx).trans (hu w' rfl).symm ▸ hw'N⟩

/-- A point of the chain over the Lagrangian is one of its two copies. -/
theorem eq_boundaryParam {w : B.Chain} {m : M} (hm : B.map s m ∈ U)
    (hw : B.chainMap s w = B.map s m) :
    w = B.boundaryParam (Sum.inl m) ∨ w = B.boundaryParam (Sum.inr m) := by
  have hb : ¬(𝓡∂ 4).IsInteriorPoint w := fun hi =>
    h.height_ne_zero_of_isInteriorPoint (hw ▸ hm) hi
      ((h.2.2.2.2.1 _ (hw ▸ hm)).1 ⟨m, hw.symm⟩ 2)
  obtain ⟨mm, rfl⟩ : w ∈ range B.boundaryParam :=
    B.isBoundary.2.2.1.ge (((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint w).resolve_left hb)
  have he : Sum.elim id id mm = m :=
    B.injective_map s ((B.chainMap_boundaryParam s mm).symm.trans hw)
  subst he
  rcases mm with m | m
  exacts [Or.inl rfl, Or.inr rfl]

/-- The chain stays on one side of the Lagrangian near each of its points. -/
theorem mem_chainHalf_or {w : B.Chain} (hw : B.chainMap s w ∈ U) :
    w ∈ B.chainHalf s U Φ 1 ∨ w ∈ B.chainHalf s U Φ (-1) := by
  have hP : IsOpen (B.chainMap s ⁻¹' U) := h.1.preimage (B.contMDiff_chainMap_time s).continuous
  obtain ⟨O, hO, hwO, hOU, hc⟩ :=
    HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 4) w (hP.mem_nhds hw)
  have hcont : ContinuousOn (fun w' => (Φ (B.chainMap s w') 2).im) (O ∩ (𝓡∂ 4).interior B.Chain) :=
    fun w' hw' => ((continuous_apply (0 : Fin 4)).continuousAt.comp
      (h.contMDiffAt_chainCoord (hOU hw'.1)).continuousAt).continuousWithinAt
  have hb : ∀ w' ∈ O, ¬(𝓡∂ 4).IsInteriorPoint w' → (Φ (B.chainMap s w') 2).im = 0 :=
    fun w' hw' hi => by_contra fun h0 => hi (h.chainMap_mem_interior (hOU hw') h0)
  by_cases hpos : ∀ w' ∈ O, 0 ≤ (Φ (B.chainMap s w') 2).im
  · exact Or.inl ⟨hw, mem_of_superset (hO.mem_nhds hwO) fun w' hw' => by simpa using hpos w' hw'⟩
  · refine Or.inr ⟨hw, mem_of_superset (hO.mem_nhds hwO) fun w' hw' => ?_⟩
    push Not at hpos
    obtain ⟨w₀, hw₀, hneg⟩ := hpos
    by_contra hlt
    have hlt' : 0 < (Φ (B.chainMap s w') 2).im := by
      have : ¬0 ≤ -1 * (Φ (B.chainMap s w') 2).im := hlt
      linarith
    have hi₀ : (𝓡∂ 4).IsInteriorPoint w₀ := by_contra fun hi => hneg.ne (hb w₀ hw₀ hi)
    have hi : (𝓡∂ 4).IsInteriorPoint w' := by_contra fun hi => hlt'.ne' (hb w' hw' hi)
    obtain ⟨z, hz, hz0⟩ := hc.intermediate_value ⟨hw₀, hi₀⟩ ⟨hw', hi⟩ hcont ⟨hneg.le, hlt'.le⟩
    exact h.height_ne_zero_of_isInteriorPoint (hOU hz.1) hz.2 hz0

/-- The halves have no common points. -/
theorem disjoint_chainHalf {e : ℝ} (he : e ≠ 0) :
    Disjoint (B.chainHalf s U Φ e) (B.chainHalf s U Φ (-e)) := by
  refine Set.disjoint_left.2 fun w hw hw' => ?_
  obtain ⟨w', hw'N, -, hne⟩ := h.exists_height_ne_zero hw.1 (inter_mem hw.2 hw'.2)
  have h1 : 0 ≤ e * (Φ (B.chainMap s w') 2).im := hw'N.1
  have h2 : 0 ≤ -e * (Φ (B.chainMap s w') 2).im := hw'N.2
  exact mul_ne_zero he hne (by linarith)

/-- The halves are open. -/
theorem isOpen_chainHalf (e : ℝ) : IsOpen (B.chainHalf s U Φ e) :=
  (h.1.preimage (B.contMDiff_chainMap_time s).continuous).inter isOpen_setOfPred_eventually_nhds

/-- Each half of the chain reaches all points of its side of the Lagrangian. -/
theorem surjOn_chainHalf {e : ℝ} (he : e = 1 ∨ e = -1) :
    SurjOn (Φ ∘ B.chainMap s) (B.chainHalf s U Φ e)
      {z | (z 0).im = 0 ∧ (z 1).im = 0 ∧ 0 ≤ e * (z 2).im} := by
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  -- the points off the Lagrangian
  have hoff : ∀ x ∈ U, (Φ x 0).im = 0 → (Φ x 1).im = 0 → 0 < e * (Φ x 2).im →
      x ∈ B.chainMap s '' B.chainHalf s U Φ e := fun x hx h0 h1 h2 => by
    obtain ⟨w, rfl, -⟩ := h.existsUnique_chainMap hx h0 h1 fun h3 => by simp [h3] at h2
    refine ⟨w, ⟨hx, ?_⟩, rfl⟩
    have hc : ContinuousAt (fun w' => e * (Φ (B.chainMap s w') 2).im) w :=
      continuousAt_const.mul ((continuous_apply (0 : Fin 4)).continuousAt.comp
        (h.contMDiffAt_chainCoord hx).continuousAt)
    exact (hc.eventually_const_lt h2).mono fun _ h3 => h3.le
  rintro z ⟨h0, h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := h.2.1.surjOn (mem_univ z)
  obtain h2 | h2 := h2.lt_or_eq
  · obtain ⟨w, hw, rfl⟩ := hoff x hx h0 h1 h2
    exact ⟨w, hw, rfl⟩
  -- the points of the Lagrangian are limits of points off it
  have hcl : x ∈ closure (B.chainMap s '' B.chainHalf s U Φ e) := by
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    have himg : Φ '' (N ∩ U) ∈ 𝓝 (Φ x) := by
      rw [← map_nhds_eq_of_surjective_mfderiv ((h.contMDiffAt hx).of_le (by simp))
        (h.bijective_mfderiv hx).2 BoundarylessManifold.isInteriorPoint]
      exact image_mem_map (inter_mem hN (h.1.mem_nhds hx))
    have ht : Tendsto (fun t : ℝ => Φ x + Pi.single 2 (e * t * Complex.I)) (𝓝[>] 0) (𝓝 (Φ x)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hc : Continuous fun t : ℝ => Φ x + Pi.single 2 (e * t * Complex.I) :=
        continuous_const.add ((continuous_single 2).comp (by fun_prop))
      simpa using hc.tendsto 0
    obtain ⟨t, ⟨x', ⟨hx'N, hx'U⟩, hx'⟩, ht0⟩ :=
      ((ht.eventually himg).and self_mem_nhdsWithin).exists
    have hpos : 0 < e * (Φ x' 2).im := by
      have h3 : (Φ x' 2).im = (Φ x 2).im + e * t := by simp [hx']
      rw [h3, mul_add, ← h2, zero_add, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 he0) ht0
    exact ⟨x', hx'N, hoff x' hx'U (by simp [hx', h0]) (by simp [hx', h1]) hpos⟩
  obtain ⟨w, hw, rfl⟩ :=
    (isProperMap_slice B.isProperMap_chainMap s).isClosedMap.closure_image_subset _ hcl
  refine ⟨w, ?_, rfl⟩
  have hw' : w ∈ B.chainHalf s U Φ e ∨ w ∈ B.chainHalf s U Φ (-e) := by
    rcases he with rfl | rfl
    · exact h.mem_chainHalf_or hx
    · rw [neg_neg]
      exact (h.mem_chainHalf_or hx).symm
  refine hw'.resolve_right fun h3 => ?_
  obtain ⟨w', h4, h5⟩ := mem_closure_iff.1 hw _ (h.isOpen_chainHalf (-e)) h3
  exact (h.disjoint_chainHalf he0).le_bot ⟨h5, h4⟩

/-- **In adapted coordinates each half of the chain is a half-space.** -/
theorem bijOn_chainHalf {e : ℝ} (he : e = 1 ∨ e = -1) :
    BijOn (Φ ∘ B.chainMap s) (B.chainHalf s U Φ e)
      {z | (z 0).im = 0 ∧ (z 1).im = 0 ∧ 0 ≤ e * (z 2).im} := by
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  refine ⟨fun w hw => ⟨(h.2.2.2.2.2.2.1 w hw.1).1, (h.2.2.2.2.2.2.1 w hw.1).2.1, hw.2.self_of_nhds⟩,
    fun w₁ hw₁ w₂ hw₂ heq => ?_, h.surjOn_chainHalf he⟩
  have hx : B.chainMap s w₁ = B.chainMap s w₂ := h.2.1.injOn hw₁.1 hw₂.1 heq
  obtain ⟨h0, h1, -⟩ := h.2.2.2.2.2.2.1 w₁ hw₁.1
  by_cases h2 : (Φ (B.chainMap s w₁) 2).im = 0
  · obtain ⟨m, hm⟩ : B.chainMap s w₁ ∈ range (B.map s) := by
      by_contra hL
      exact h.height_ne_zero hw₁.1 hL h2
    have hmU : B.map s m ∈ U := hm.symm ▸ hw₁.1
    -- the other half has a point here too
    obtain ⟨w₃, hw₃, hx₃⟩ := h.surjOn_chainHalf (e := -e) (by
      rcases he with rfl | rfl
      exacts [Or.inr rfl, Or.inl (neg_neg 1)]) (show Φ (B.chainMap s w₁) ∈ _ from
        ⟨h0, h1, by rw [h2, mul_zero]⟩)
    have h13 : w₁ ≠ w₃ := by
      rintro rfl
      exact (h.disjoint_chainHalf he0).le_bot ⟨hw₁, hw₃⟩
    have h23 : w₂ ≠ w₃ := by
      rintro rfl
      exact (h.disjoint_chainHalf he0).le_bot ⟨hw₂, hw₃⟩
    have hx₃' : B.chainMap s w₃ = B.chainMap s w₁ := h.2.1.injOn hw₃.1 hw₁.1 hx₃
    have c1 := h.eq_boundaryParam hmU hm.symm
    have c2 := h.eq_boundaryParam hmU (hx.symm.trans hm.symm)
    have c3 := h.eq_boundaryParam hmU (hx₃'.trans hm.symm)
    grind
  · obtain ⟨_, -, hu⟩ := h.existsUnique_chainMap hw₁.1 h0 h1 h2
    exact (hu w₁ rfl).trans (hu w₂ hx.symm).symm

end BraneFamily.IsPointChart

/-- **Adapted coordinates are an identification with the model of the source.**  They are oriented
coordinates of an open set with values in `ℂ³` which carry the oriented Lagrangian to `ℝ³`, the
vector field to multiples of `∂/∂x₃` and the four-chain, taken once, to the union of the half-spaces
`{y₁ = y₂ = 0, y₃ ≥ 0}` and `{y₁ = y₂ = 0, y₃ ≤ 0}`.  As the boundary of the chain is the double of
the Lagrangian, both half-spaces induce the orientation of `ℝ³`. -/
theorem BraneFamily.isAdaptedChart_iff_exists_halves :
    B.IsAdaptedChart s U Φ ↔
      IsOpen U ∧ BijOn Φ U univ ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ U ∧
      (∀ x ∈ U, B.ambientOrientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℂ) complexFrame.orientation) Φ x) ∧
      (∀ x ∈ U, x ∈ range (B.map s) ↔ ∀ i, (Φ x i).im = 0) ∧
      (∀ m, B.map s m ∈ U → B.orientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation)
        (fun m' i => (Φ (B.map s m') i).re) m) ∧
      (∀ m, B.map s m ∈ U → ∃ r : ℝ, r ≠ 0 ∧
        (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Φ (B.map s m')) m
          (B.vectorField s m)) = Pi.single 2 (r : ℂ)) ∧
      (∀ w, B.chainMap s w ∈ U → B.chainWeight w = 1 ∧
        Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w)) ∧
      ∃ W W' : Set B.Chain, IsOpen W ∧ IsOpen W' ∧ Disjoint W W' ∧
        W ∪ W' = B.chainMap s ⁻¹' U ∧
        BijOn (Φ ∘ B.chainMap s) W {z | (z 0).im = 0 ∧ (z 1).im = 0 ∧ 0 ≤ (z 2).im} ∧
        BijOn (Φ ∘ B.chainMap s) W' {z | (z 0).im = 0 ∧ (z 1).im = 0 ∧ (z 2).im ≤ 0} := by
  constructor
  · intro h
    have hp := h.isPointChart
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun m => h.preservesAt_map, h.2.2.2.2.2.1,
      fun w hw => (h.2.2.2.2.2.2.1 w hw).2.2, B.chainHalf s U Φ 1, B.chainHalf s U Φ (-1),
      hp.isOpen_chainHalf 1, hp.isOpen_chainHalf (-1), hp.disjoint_chainHalf one_ne_zero,
      Subset.antisymm (union_subset (fun _ hw => hw.1) fun _ hw => hw.1)
        fun _ hw => hp.mem_chainHalf_or hw, ?_, ?_⟩
    · simpa using hp.bijOn_chainHalf (Or.inl rfl)
    · simpa using hp.bijOn_chainHalf (Or.inr rfl)
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, W, W', -, -, -, hU, hW, hW'⟩
  have hWU : W ⊆ B.chainMap s ⁻¹' U := hU ▸ subset_union_left
  have hWU' : W' ⊆ B.chainMap s ⁻¹' U := hU ▸ subset_union_right
  refine IsPointChart.isAdaptedChart ⟨h1, h2, h3, h4, h5, h7, fun w hw => ?_,
    fun x hx hxL h0 h1 => ?_⟩ h6
  · obtain hw' | hw' : w ∈ W ∪ W' := hU ▸ hw
    · exact ⟨(hW.mapsTo hw').1, (hW.mapsTo hw').2.1, h8 w hw⟩
    · exact ⟨(hW'.mapsTo hw').1, (hW'.mapsTo hw').2.1, h8 w hw⟩
  · have h2x : (Φ x 2).im ≠ 0 := fun h2 => hxL ((h5 x hx).2 fun k => by fin_cases k <;> assumption)
    obtain h2x | h2x := h2x.lt_or_gt
    · obtain ⟨w, hw, hwx⟩ := hW'.surjOn ⟨h0, h1, h2x.le⟩
      refine ⟨w, h2.injOn (hWU' hw) hx hwx, fun w' hw' => ?_⟩
      obtain h9 | h9 : w' ∈ W ∪ W' := hU ▸ (show B.chainMap s w' ∈ U from hw' ▸ hx)
      · exact absurd (hW.mapsTo h9).2.2 (by simpa [hw'] using h2x)
      · exact hW'.injOn h9 hw ((congrArg Φ hw').trans hwx.symm)
    · obtain ⟨w, hw, hwx⟩ := hW.surjOn ⟨h0, h1, h2x.le⟩
      refine ⟨w, h2.injOn (hWU hw) hx hwx, fun w' hw' => ?_⟩
      obtain h9 | h9 : w' ∈ W ∪ W' := hU ▸ (show B.chainMap s w' ∈ U from hw' ▸ hx)
      · exact hW.injOn h9 hw ((congrArg Φ hw').trans hwx.symm)
      · exact absurd (hW'.mapsTo h9).2.2 (by simpa [hw'] using h2x)

end SkeinsOnBranes
