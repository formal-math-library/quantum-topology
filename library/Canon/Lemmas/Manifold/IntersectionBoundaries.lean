/-
Intersection numbers of two manifolds with boundary.
-/
import Canon.Lemmas.Manifold.IntersectionInterior

/-!
# Intersections of two manifolds with boundary

A compact manifold with boundary that moves keeps its intersection number with a proper map of a
manifold with boundary, as long as the boundary of neither of them meets the other.

## Main results

* `Manifold.finsum_intersectionSign_smul_eq_of_boundaries`: the homotopy invariance.
-/

open Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m n : ℕ} [NeZero m] [NeZero n]
  {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace m) A] [IsManifold (𝓡∂ m) ∞ A]
  [T2Space A] [CompactSpace A]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  [T2Space S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  {H : ℝ × A → N} {g : S → N} {G : Type*} [AddCommGroup G] {κ : S → G}

/-- **Homotopy invariance for manifolds with boundary**: the number of points of a compact manifold
on a proper map, counted with signs and locally constant weights, does not change by a homotopy
during which neither boundary meets the other manifold. -/
theorem finsum_intersectionSign_smul_eq_of_boundaries (oA : Orientation (𝓡∂ m) A)
    (oS : Orientation (𝓡∂ n) S) (oN : Orientation IN N) (hdim : m + n = finrank ℝ EN)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ m)) IN ∞ H) (hg : ContMDiff (𝓡∂ n) IN ∞ g)
    (hgp : IsProperMap g) (hκ : IsLocallyConstant κ)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ (𝓡∂ m).boundary A, ∀ b, H (t, a) ≠ g b)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, ∀ b ∈ (𝓡∂ n).boundary S, H (t, a) ≠ g b)
    (h₀ : Transverse (𝓡∂ m) (𝓡∂ n) IN (fun a => H (0, a)) g)
    (h₁ : Transverse (𝓡∂ m) (𝓡∂ n) IN (fun a => H (1, a)) g) :
    ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (0, a)) g p.1 p.2 • κ p.2 =
      ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (1, a)) g p.1 p.2 • κ p.2 := by
  let U : TopologicalSpace.Opens A := ⟨(𝓡∂ m).interior A, (𝓡∂ m).isOpen_interior one_ne_zero⟩
  have : BoundarylessManifold (𝓡∂ m) U := boundarylessManifold_of_subset_interior m U subset_rfl
  let j := partInclusion m U
  have hj := contMDiff_partInclusion m U
  have hje : Topology.IsEmbedding j := isEmbedding_partInclusion m U
  have hjr : range j = (𝓡∂ m).interior A := range_partInclusion m U
  let oA' := oA.comap j (hj.of_le (by simp)) (bijective_mfderiv_partInclusion m U)
  have hHt (t : ℝ) : ContMDiff (𝓡∂ m) IN ∞ fun a => H (t, a) :=
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hki : Injective (Prod.map j (id : S → S)) := hje.injective.prodMap injective_id
  have hkr {p : A × S} (hp : p.1 ∈ (𝓡∂ m).interior A) : p ∈ range (Prod.map j (id : S → S)) := by
    rw [range_prodMap, hjr]
    exact ⟨hp, p.2, rfl⟩
  have hai {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : A × S} (hp : H (t, p.1) = g p.2) :
      p.1 ∈ (𝓡∂ m).interior A :=
    ((𝓡∂ m).isInteriorPoint_or_isBoundaryPoint p.1).resolve_right fun h => ha t ht _ h _ hp
  have key (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (t, a)) g p.1 p.2 • κ p.2 =
        ∑ᶠ p : OverEuclidean m U × S,
          intersectionSign oA' oS oN (fun a => H (t, j a)) g p.1 p.2 • κ p.2 := by
    let f (p : A × S) : G := intersectionSign oA oS oN (fun a => H (t, a)) g p.1 p.2 • κ p.2
    have hf (p : A × S) (hp : f p ≠ 0) : H (t, p.1) = g p.2 :=
      (intersectionSign_ne_zero_iff.1 fun h0 =>
        hp ((congrArg (· • κ p.2) h0).trans (zero_smul ℤ _))).1
    calc ∑ᶠ p, f p = ∑ᶠ p ∈ range (Prod.map j id), f p := by
          rw [← finsum_mem_univ]
          exact finsum_mem_inter_support_eq f _ _ ((univ_inter _).trans
            (inter_eq_right.2 fun p hp => hkr (hai ht (hf p hp))).symm)
      _ = ∑ᶠ p, f (Prod.map j id p) := finsum_mem_range hki
      _ = _ := finsum_congr fun p => congrArg (· • κ p.2)
        (DiscEmbedding.intersectionSign_comp (τ := id) oN
          (Orientation.preserves_comap oA j _ _ p.1) (oS.preservesAt_id p.2)
          (hj.mdifferentiableAt (by simp)) mdifferentiableAt_id
          ((hHt t).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))).symm
  have htr (t : ℝ) (h : Transverse (𝓡∂ m) (𝓡∂ n) IN (fun a => H (t, a)) g) :
      Transverse (𝓡 m) (𝓡∂ n) IN (fun a => H (t, j a)) g :=
    h.comp_comp (χ := id) (hj.mdifferentiable (by simp)) mdifferentiable_id
      ((hHt t).mdifferentiable (by simp)) (hg.mdifferentiable (by simp))
      (fun a => (bijective_mfderiv_partInclusion m U a).2)
      fun b => by rw [mfderiv_id]; exact surjective_id
  rw [key 0 (left_mem_Icc.2 zero_le_one), key 1 (right_mem_Icc.2 zero_le_one)]
  refine finsum_intersectionSign_smul_eq_of_isCompact (H := fun q => H (q.1, j q.2))
    (K := Prod.map j id ⁻¹' {p | ∃ t ∈ Icc (0 : ℝ) 1, H (t, p.1) = g p.2}) oA' oS oN
    (by rw [finrank_euclideanSpace_fin, hdim])
    (hH.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))) hg hκ
    (((hje.prodMap Topology.IsEmbedding.id).isInducing.isCompact_preimage_iff
      (by rintro p ⟨t, ht, h⟩; exact hkr (hai ht h))).2
      (isCompact_setOf_homotopy_eq hH.continuous hgp))
    (fun p ⟨t, ht, h⟩ => ?_) (fun t ht a b h => ⟨t, ht, h⟩) (htr 0 h₀) (htr 1 h₁)
  exact ((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint p.2).resolve_right fun hb' =>
    hb t ht _ _ hb' h

end Manifold
