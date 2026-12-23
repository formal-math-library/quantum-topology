/-
Balls, tubes and discs for the comparison of two generators.
-/
import Canon.Lemmas.Sutured.CountedSpinc.FlowCoordinates
import Canon.Lemmas.Sutured.CountedSpinc.GeneratorField
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique
import Mathlib.Topology.UrysohnsLemma

/-!
# Balls, tubes and discs

The saddles have small disjoint balls in given neighbourhoods, and in the flow coordinates the
points near a crossing stay, for a given time, in any ball about its trajectory and end in given
neighbourhoods of its saddles.

## Main results

* `Sutured.CountedSpinc.exists_isSaddleBalls`, `Sutured.CountedSpinc.exists_isDisc`,
  `Sutured.CountedSpinc.exists_isOpen_tube`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Topology Metric

noncomputable section

namespace Sutured.CountedSpinc

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- In an open set about a point of a surface there is a disc. -/
theorem exists_isDisc {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {z : S}
    {U : Set S} (hU : IsOpen U) (hz : z ∈ U) (hsub : U ⊆ (chartAt ℂ z).source) :
    ∃ b, IsDisc z U b := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨L, hL, hzL, hLU⟩ := exists_compact_between isCompact_singleton hU (singleton_subset_iff.2 hz)
  obtain ⟨L₀, hL₀, hzL₀, hL₀L⟩ := exists_compact_between isCompact_singleton isOpen_interior hzL
  obtain ⟨f, hf1, hf0, -, -⟩ := exists_continuous_one_zero_of_isCompact hL₀
    (isOpen_interior (s := L)).isClosed_compl (disjoint_compl_right_iff_subset.2 hL₀L)
  have hsupp : support f ⊆ L := fun w hw => interior_subset <| by_contra fun h => hw (hf0 h)
  have hts : tsupport f ⊆ L := closure_minimal hsupp hL.isClosed
  exact ⟨f, hU, hz, hsub, f.continuous, by
    filter_upwards [mem_interior_iff_mem_nhds.1 (singleton_subset_iff.1 hzL₀)] with w hw
    exact hf1 hw, hts.trans hLU, hL.of_isClosed_subset (isClosed_tsupport f) hts⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {Θ : ℝ → M → M}
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {s : ℝ}

/-- The saddles are distinct. -/
theorem IsDiagramFlow.injective_saddle (h : IsDiagramFlow D v Θ s) : Injective (saddle D) := by
  rintro (i | i) (j | j) e
  · have h1 := (h.mem_lower_iff i _).1 (mem_range_self (1 : Circle))
    rw [show D.lowerZero i = D.lowerZero j from e] at h1
    exact congrArg Sum.inl (by_contra fun hij => disjoint_left.1 (D.lower_pairwise_disjoint hij)
      (mem_range_self (1 : Circle)) ((h.mem_lower_iff j _).2 h1))
  · have h1 := (D.isGradientLike.2.2.2.2.1 i).2
    have h2 := (D.isGradientLike.2.2.2.2.2.1 j).2
    rw [show D.lowerZero i = D.upperZero j from e] at h1
    linarith
  · have h1 := (D.isGradientLike.2.2.2.2.1 j).2
    have h2 := (D.isGradientLike.2.2.2.2.2.1 i).2
    rw [show D.upperZero i = D.lowerZero j from e] at h2
    linarith
  · have h1 := (h.mem_upper_iff i _).1 (mem_range_self (1 : Circle))
    rw [show D.upperZero i = D.upperZero j from e] at h1
    exact congrArg Sum.inr (by_contra fun hij => disjoint_left.1 (D.upper_pairwise_disjoint hij)
      (mem_range_self (1 : Circle)) ((h.mem_upper_iff j _).2 h1))

/-- In given neighbourhoods of the saddles there are disjoint balls about them. -/
theorem exists_isSaddleBalls (h : IsDiagramFlow D v Θ s) {N : Fin D.size ⊕ Fin D.size → Set M}
    (hN : ∀ i, N i ∈ 𝓝 (saddle D i)) :
    ∃ Φ r, IsSaddleBalls D Φ r ∧ ∀ i, saddleBall D Φ r i ⊆ N i := by
  classical
  obtain ⟨V, hV, hVd⟩ := (finite_range (saddle D)).t2_separation
  have key : ∀ i, ∃ (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞) (r : ℝ),
      saddle D i ∈ Φ.source ∧ 0 < r ∧ closedBall (Φ (saddle D i)) r ⊆ Φ.target ∧
      Φ.symm '' closedBall (Φ (saddle D i)) r ⊆ N i ∩ V (saddle D i) := fun i => by
    obtain ⟨k, hk⟩ : ∃ k, HasStandardZero D.field (saddle D i) k := by
      rcases i with k | j
      exacts [⟨_, (D.isGradientLike.2.2.2.2.1 k).1⟩, ⟨_, (D.isGradientLike.2.2.2.2.2.1 j).1⟩]
    obtain ⟨Φ, hΦ⟩ := hk.exists_flat
    have hsrc : saddle D i ∈ Φ.source := hΦ.mem_source
    have hnhds : Φ.target ∩ Φ.symm ⁻¹' (N i ∩ V (saddle D i)) ∈ 𝓝 (Φ (saddle D i)) := by
      refine inter_mem (Φ.open_target.mem_nhds (Φ.map_source' hsrc)) ?_
      refine (Φ.symm.toOpenPartialHomeomorph.continuousAt (Φ.map_source' hsrc)).preimage_mem_nhds ?_
      rw [show Φ.symm.toOpenPartialHomeomorph (Φ (saddle D i)) = saddle D i from Φ.left_inv' hsrc]
      exact inter_mem (hN i) ((hV _).2.mem_nhds (hV _).1)
    obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
    exact ⟨Φ, r, hsrc, hr, hrs.trans inter_subset_left,
      image_subset_iff.2 (hrs.trans inter_subset_right)⟩
  choose Φ r hsrc hr hsub hin using key
  refine ⟨Φ, r, ⟨hr, hsrc, hsub, fun i j hij => ?_⟩, fun i => (hin i).trans inter_subset_left⟩
  exact (hVd (mem_range_self i) (mem_range_self j) (h.injective_saddle.ne hij)).mono
    ((hin i).trans inter_subset_right) ((hin j).trans inter_subset_right)

/-- The trajectory through a crossing has both of its saddles in its closure. -/
theorem IsDiagramFlow.saddle_mem_closure (h : IsDiagramFlow D v Θ s) {p : D.Surface}
    {i j : Fin D.size} (hi : p ∈ range (D.lower i)) (hj : p ∈ range (D.upper j)) :
    saddle D (Sum.inl i) ∈ closure (range fun t => flowMap D Θ (t, p)) ∧
      saddle D (Sum.inr j) ∈ closure (range fun t => flowMap D Θ (t, p)) :=
  ⟨mem_closure_of_tendsto ((h.mem_lower_iff i p).1 hi)
      (Eventually.of_forall fun t => mem_range_self t),
    mem_closure_of_tendsto ((h.mem_upper_iff j p).1 hj)
      (Eventually.of_forall fun t => mem_range_self (-t))⟩

/-- The points near a crossing stay in the coordinates and in a ball about the trajectory for a
given time, and are early and late in given sets about the saddles. -/
theorem exists_isOpen_tube (h : IsDiagramFlow D v Θ s) {p : D.Surface} {i j : Fin D.size}
    (hi : p ∈ range (D.lower i)) (hj : p ∈ range (D.upper j)) {B : Set M}
    (hB : closure (range fun t => flowMap D Θ (t, p)) ⊆ interior B) {N N' : Set M} (hN : IsOpen N)
    (hN' : IsOpen N') {T : ℝ}
    (hl : ∀ t ∈ Icc (-T - 2) (-T), flowMap D Θ (t, p) ∈ N)
    (hu : ∀ t ∈ Icc T (T + 2), flowMap D Θ (t, p) ∈ N') :
    ∃ V : Set D.Surface, IsOpen V ∧ p ∈ V ∧
      (∀ t ∈ Icc (-T - 2) (T + 2), ∀ w ∈ V,
        |D.height (flowMap D Θ (t, w))| < s ∧ flowMap D Θ (t, w) ∈ B) ∧
      (∀ t ∈ Icc (-T - 2) (-T), ∀ w ∈ V, flowMap D Θ (t, w) ∈ N) ∧
      ∀ t ∈ Icc T (T + 2), ∀ w ∈ V, flowMap D Θ (t, w) ∈ N' := by
  have hc : Continuous (flowMap D Θ) := h.continuous_flowMap
  have hO : IsOpen ({q : M | |D.height q| < s} ∩ interior B) :=
    ((D.isGradientLike.2.1.continuous).abs.isOpen_preimage _ isOpen_Iio).inter isOpen_interior
  obtain ⟨V₁, h1, h1p, h1s⟩ := exists_isOpen_flowMap_subset D hc (isCompact_Icc (a := -T - 2)
    (b := T + 2)) isCompact_singleton hO fun t _ w hw => by
      obtain rfl : w = p := hw
      refine ⟨?_, hB (subset_closure (mem_range_self t))⟩
      rcases le_total t 0 with ht | ht
      exacts [h.abs_height_lower_lt i hi ht, h.abs_height_upper_lt j hj ht]
  obtain ⟨V₂, h2, h2p, h2s⟩ := exists_isOpen_flowMap_subset D hc (isCompact_Icc (a := -T - 2)
    (b := -T)) isCompact_singleton hN fun t ht w hw => by
      obtain rfl : w = p := hw
      exact hl t ht
  obtain ⟨V₃, h3, h3p, h3s⟩ := exists_isOpen_flowMap_subset D hc (isCompact_Icc (a := T)
    (b := T + 2)) isCompact_singleton hN' fun t ht w hw => by
      obtain rfl : w = p := hw
      exact hu t ht
  exact ⟨V₁ ∩ V₂ ∩ V₃, (h1.inter h2).inter h3, ⟨⟨h1p rfl, h2p rfl⟩, h3p rfl⟩,
    fun t ht w hw => ⟨(h1s t ht w hw.1.1).1, interior_subset (h1s t ht w hw.1.1).2⟩,
    fun t ht w hw => h2s t ht w hw.1.2, fun t ht w hw => h3s t ht w hw.2⟩

end Sutured.CountedSpinc
