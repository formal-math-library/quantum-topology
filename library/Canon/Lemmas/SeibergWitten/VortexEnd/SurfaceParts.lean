/-
The parts of a set where nothing moves, near a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The parts of a still set

A set where a field does not move is covered by its core and by neighbourhoods of the lines of
zeros. If the set belongs to a surface, the unit field is near the direction of the line in these
neighbourhoods.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_partition`: cut-off functions for these parts.
-/

open Manifold MonopoleFloer SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} [Fintype J] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **The parts of a still set**: the core, neighbourhoods of the lines of zeros where the unit
field is near their direction, and the rest. -/
theorem StillSet.HasSurface.exists_partition (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) :
    ∃ (M : ℝ) (D : J → Set (ℝ × ℂ)) (η : Option (Option J) → Y → ℝ) (η' : J → Y → ℝ),
      (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (η i)) ∧ (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (η' j)) ∧
      (∀ y, ∑ i, η i y ^ 2 = 1) ∧ Disjoint (tsupport (η none)) N.carrier ∧
      tsupport (η (some none)) ⊆ interior N.core ∧ ∀ j, IsOpen (D j) ∧ D j ⊆ (N.chart j).region ∧
        (∀ t, ∀ p ∈ D j, ‖v t ((N.chart j).toFun p) - (N.chart j).line‖ ≤ M * ‖p.2‖) ∧
        (∀ y, |η' j y| ≤ 1) ∧ (∀ᶠ y in 𝓝ˢ (tsupport (η (some (some j)))), η' j y = 1) ∧
        tsupport (η' j) ⊆ (N.chart j).toFun '' D j := by
  obtain ⟨M, hM⟩ := h.exists_norm_sub_line_le
  let D (j : J) : Set (ℝ × ℂ) := (N.chart j).region ∩ {p | ∀ᶠ q in 𝓝 p, ∀ t,
    ‖v t ((N.chart j).toFun q) - (N.chart j).line‖ ≤ M * ‖q.2‖}
  have hD (j : J) : IsOpen (D j) := (N.chart j).isOpen_region.inter isOpen_setOfPred_eventually_nhds
  have hDf (j : J) : IsOpen ((N.chart j).toFun '' D j) :=
    (N.chart j).isFlatLine.isFlatRegion.isOpen_image he (hD j)
      (inter_subset_left.trans (subset_closure.trans (N.chart j).closure_subset))
  let U (i : Option (Option J)) : Set Y := i.elim N.carrierᶜ fun i =>
    i.elim (interior N.core) fun j => (N.chart j).toFun '' D j
  have hU : ∀ i, IsOpen (U i)
    | none => N.isClosed_carrier.isOpen_compl
    | some none => isOpen_interior
    | some (some j) => hDf j
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ U hU
    fun y _ => by
      by_cases hy : y ∈ N.carrier
      · by_cases hy' : y ∈ interior N.core
        · exact mem_iUnion.2 ⟨some none, hy'⟩
        · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 ((N.carrier_subset hy).resolve_left hy')
          exact mem_iUnion.2 ⟨some (some j), p, ⟨hp, hM j p (subset_closure hp) hy'⟩, rfl⟩
      · exact mem_iUnion.2 ⟨none, hy⟩
  have h0 (y : Y) : 0 < ∑ i, f i y ^ 2 := by
    refine (Finset.sum_nonneg fun i _ => sq_nonneg (f i y)).lt_of_ne' fun h => ?_
    have h1 (i : Option (Option J)) : f i y = 0 := pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (f j y)).1 h i (Finset.mem_univ i))
    have h2 := f.sum_eq_one (mem_univ y)
    simp [h1] at h2
  have hs (i : Option (Option J)) : tsupport (fun y => f i y / √(∑ i, f i y ^ 2)) ⊆ U i := by
    refine Subset.trans (b := tsupport (f i)) (closure_mono fun y hy h => hy ?_) (hf i)
    simp only [h, zero_div]
  have hη (i : Option (Option J)) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => f i y / √(∑ i, f i y ^ 2) :=
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ∑ i, f i y ^ 2 :=
      contMDiff_finsetSum fun i _ => (f i).contMDiff.pow 2
    (f i).contMDiff.div₀ (fun y => (Real.contDiffAt_sqrt (h0 y).ne').contMDiffAt.comp y (h1 y))
      fun y => (Real.sqrt_pos.2 (h0 y)).ne'
  choose η' h1 h2 h3 using fun j => exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    (hDf j).isClosed_compl (isClosed_tsupport _)
      (disjoint_compl_left_iff_subset.2 (hs (some (some j))))
  refine ⟨M, D, fun i y => f i y / √(∑ i, f i y ^ 2), fun j => η' j, hη,
    fun j => (η' j).contMDiff, fun y => ?_, disjoint_left.2 (hs none), hs (some none),
    fun j => ⟨hD j, inter_subset_left, fun t p hp => hp.2.self_of_nhds t,
      fun y => abs_le.2 ⟨by linarith [(h3 j y).1], (h3 j y).2⟩, h2 j, fun y hy => ?_⟩⟩
  · simp only [div_pow, Real.sq_sqrt (h0 y).le, ← Finset.sum_div, div_self (h0 y).ne']
  · by_contra h4
    exact (notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 (h1 j) y h4)) hy

end SeibergWitten.VortexEnd
