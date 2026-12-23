/-
Fields whose zeros cancel in pairs inside flat charts.
-/
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique

/-!
# Clearing pairs of zeros

A continuous field with the boundary condition whose zeros lie in pairs of opposite sign in
disjoint balls of flat charts agrees off the open balls with a compatible field.

## Main result

* `Sutured.CountedSpinc.exists_isBoundaryCompatible_eqOn`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Manifold

noncomputable section

namespace Sutured.CountedSpinc

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {ι : Type*} [Finite ι]

/-- A field whose zeros cancel in pairs in disjoint flat balls agrees off the open balls with a
compatible field. -/
theorem exists_isBoundaryCompatible_eqOn (hγ : γ.tori = ∅)
    {g : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hg : Continuous fun q => (⟨q, g q⟩ : TangentBundle (𝓡∂ 3) M))
    (hgb : ∀ q, γ.IsBoundaryVector q (g q))
    {Φ : ι → PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞} {m n : ι → E3} (hn : ∀ i, n i ≠ 0)
    (ht : ∀ i, closedBall (m i) (3 * ‖n i‖) ⊆ (Φ i).target)
    (hd : Pairwise fun i j => Disjoint ((Φ i).symm '' closedBall (m i) (3 * ‖n i‖))
      ((Φ j).symm '' closedBall (m j) (3 * ‖n j‖)))
    (hout : ∀ q, g q = 0 → ∃ i, q = (Φ i).symm (m i + n i) ∨ q = (Φ i).symm (m i - n i))
    (h1 : ∀ i, g ((Φ i).symm (m i + n i)) = 0) (h2 : ∀ i, g ((Φ i).symm (m i - n i)) = 0)
    {G₁ G₂ : ι → E3 →L[ℝ] E3} (hG₁ : ∀ i, HasFDerivAt (flatRead (Φ i) g) (G₁ i) (m i + n i))
    (hG₂ : ∀ i, HasFDerivAt (flatRead (Φ i) g) (G₂ i) (m i - n i))
    (hdet : ∀ i, (G₁ i).det * (G₂ i).det < 0) :
    ∃ u : ∀ q : M, TangentSpace (𝓡∂ 3) q, γ.IsBoundaryCompatible u ∧
      ∀ q ∉ ⋃ i, (Φ i).symm '' ball (m i) (3 * ‖n i‖), u q = g q := by
  classical
  have hmem : ∀ i, m i + n i ∈ closedBall (m i) (3 * ‖n i‖) ∧
      m i - n i ∈ closedBall (m i) (3 * ‖n i‖) := fun i => by
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_sub_cancel_left, norm_neg]
    constructor <;> linarith [norm_nonneg (n i)]
  have hread : ∀ i z, z ∈ closedBall (m i) (3 * ‖n i‖) → g ((Φ i).symm z) = 0 →
      flatRead (Φ i) g z = 0 := fun i z hz h0 => by
    have hs : (Φ i).symm z ∈ (Φ i).source := (Φ i).map_target' (ht i hz)
    rw [← show Φ i ((Φ i).symm z) = z from (Φ i).right_inv' (ht i hz), flatRead_apply _ hs, h0]
    exact map_zero _
  set C : ι → Set M := fun i => (Φ i).symm '' closedBall (m i) (3 * ‖n i‖) with hC
  have hsrc : ∀ i, ∀ q ∈ C i, q ∈ (Φ i).source ∧ Φ i q ∈ closedBall (m i) (3 * ‖n i‖) := by
    rintro i _ ⟨z, hz, rfl⟩
    exact ⟨(Φ i).map_target' (ht i hz),
      by rwa [show Φ i ((Φ i).symm z) = z from (Φ i).right_inv' (ht i hz)]⟩
  choose h hhc hh0 hhs using fun i => TwoZeros.exists_extension_ne_zero (hn i)
    ((continuousOn_flatRead subset_rfl hg.continuousOn).mono
      fun z hz => ⟨ht i hz, (Φ i).map_target' (ht i hz)⟩)
    (fun y hy hy0 => by
      have hq0 : g ((Φ i).symm y) = 0 := by
        by_contra hne
        exact flatRead_ne_zero (ht i hy) hne hy0
      obtain ⟨j, hj⟩ := hout _ hq0
      obtain rfl : j = i := by
        by_contra hji
        refine disjoint_left.1 (hd hji) ?_ ⟨y, hy, rfl⟩
        rcases hj with hj | hj <;> rw [hj]
        exacts [⟨_, (hmem j).1, rfl⟩, ⟨_, (hmem j).2, rfl⟩]
      refine hj.imp (fun e => ?_) fun e => ?_ <;>
        rw [← show Φ j ((Φ j).symm y) = y from (Φ j).right_inv' (ht j hy), e]
      exacts [(Φ j).right_inv' (ht j (hmem j).1), (Φ j).right_inv' (ht j (hmem j).2)])
    (hread i _ (hmem i).1 (h1 i)) (hread i _ (hmem i).2 (h2 i)) (hG₁ i) (hG₂ i) (hdet i)
  let u : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q =>
    if hq : ∃ i, q ∈ C i then flatLift (Φ hq.choose) q (h hq.choose (Φ hq.choose q)) else g q
  have huC : ∀ i, ∀ q ∈ C i, u q = flatLift (Φ i) q (h i (Φ i q)) := fun i q hq => by
    have hex : ∃ j, q ∈ C j := ⟨i, hq⟩
    simp only [u, dif_pos hex]
    rw [not_ne_iff.1 fun hne => disjoint_left.1 (hd hne) hex.choose_spec hq]
  have hout' : ∀ q, q ∉ ⋃ i, (Φ i).symm '' ball (m i) (3 * ‖n i‖) → u q = g q := fun q hq => by
    by_cases hex : ∃ i, q ∈ C i
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hs, hb⟩ := hsrc i q hi
      have hsph : Φ i q ∈ sphere (m i) (3 * ‖n i‖) := le_antisymm hb (not_lt.1 fun hlt =>
        hq (mem_iUnion.2 ⟨i, _, hlt, (Φ i).left_inv' hs⟩))
      rw [huC i q hi, hhs i hsph]
      exact flatLift_flatRead g hs
    · simp only [u, dif_neg hex]
  have hcl : ∀ i, IsClosed (C i) := fun i => ((isCompact_closedBall _ _).image_of_continuousOn
    ((Φ i).symm.toOpenPartialHomeomorph.continuousOn.mono (ht i))).isClosed
  have hopen : ∀ i, IsOpen ((Φ i).symm '' ball (m i) (3 * ‖n i‖)) := fun i =>
    (Φ i).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (ht i))
  refine ⟨u, ⟨?_, fun q => ?_, fun q => ?_, hγ⟩, hout'⟩
  · have hcov : (⋃ i, (Φ i).symm '' ball (m i) (3 * ‖n i‖))ᶜ ∪ (⋃ i, C i) = univ :=
      eq_univ_of_forall fun q => (em (q ∈ ⋃ i, (Φ i).symm '' ball (m i) (3 * ‖n i‖))).symm.imp id
        fun h => iUnion_mono (fun i => image_mono ball_subset_closedBall) h
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed (hg.continuousOn.congr fun q hq =>
      congrArg (Bundle.TotalSpace.mk q) (hout' q hq))
      ((locallyFinite_of_finite C).continuousOn_iUnion hcl fun i => ?_)
      (isOpen_iUnion hopen).isClosed_compl (isClosed_iUnion_of_finite hcl)
    exact (continuousOn_flatLift continuousOn_id (fun q hq => (hsrc i q hq).1)
      ((hhc i).comp ((Φ i).contMDiffOn.continuousOn.mono fun q hq => (hsrc i q hq).1)
        fun q hq => (hsrc i q hq).2)).congr fun q hq =>
      congrArg (Bundle.TotalSpace.mk q) (huC i q hq)
  · by_cases hex : ∃ i, q ∈ C i
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hs, hb⟩ := hsrc i q hi
      rw [huC i q hi]
      exact flatLift_ne_zero hs (hh0 i _ hb)
    · simp only [u, dif_neg hex]
      intro e
      obtain ⟨i, hi | hi⟩ := hout q e
      exacts [hex ⟨i, _, (hmem i).1, hi.symm⟩, hex ⟨i, _, (hmem i).2, hi.symm⟩]
  · by_cases hex : ∃ i, q ∈ C i
    · obtain ⟨i, hi⟩ := hex
      rw [huC i q hi]
      exact SuturedManifold.isBoundaryVector_of_isInteriorPoint
        (isInteriorPoint_of_mem_flat_source (hsrc i q hi).1) _
    · simp only [u, dif_neg hex]
      exact hgb q

end Sutured.CountedSpinc
