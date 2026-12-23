/-
Invariance of weighted intersection numbers when both maps move.
-/
import Canon.Lemmas.Manifold.IntersectionInterior
import Canon.Lemmas.Walker.Exchange.TwoFamilies

/-!
# Weighted intersection numbers in homotopies of both maps

The number of common points of two maps, counted with signs and locally constant weights, does not
change when both maps move, as long as the common points stay in a compact set over the interior.

## Main results

* `Manifold.finsum_smul_eq_of_fibre_sums`: weighted sums with the same sums over the fibres of the
  weight.
* `Manifold.finsum_intersectionSign_smul_eq_of_homotopies`: the invariance.
-/

open Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Two weighted sums are equal if the coefficients have the same sum over the points of each
weight. -/
theorem finsum_smul_eq_of_fibre_sums {X G : Type*} [AddCommGroup G] {s t : X → ℤ} {w : X → G}
    (hs : (support s).Finite) (ht : (support t).Finite)
    (h : ∀ v, ∑ᶠ x ∈ w ⁻¹' {v}, s x = ∑ᶠ x ∈ w ⁻¹' {v}, t x) :
    ∑ᶠ x, s x • w x = ∑ᶠ x, t x • w x := by
  classical
  let F := (hs.union ht).toFinset
  have key (r : X → ℤ) (hr : support r ⊆ F) :
      ∑ᶠ x, r x • w x = ∑ v ∈ F.image w, (∑ᶠ x ∈ w ⁻¹' {v}, r x) • v := by
    rw [finsum_eq_sum_of_support_subset (s := F) _ fun x hx => hr fun h0 => hx (by
        simp only [h0, zero_smul]), ← Finset.sum_fiberwise_of_maps_to (g := w) (t := F.image w)
      fun x hx => Finset.mem_image_of_mem w hx]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [finsum_mem_eq_sum_of_subset (s := w ⁻¹' {v}) (t := {x ∈ F | w x = v}) _
      (fun x hx => Finset.mem_filter.2 ⟨hr hx.2, hx.1⟩) fun x hx => (Finset.mem_filter.1 hx).2,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [key s fun x hx => (hs.union ht).mem_toFinset.2 (Or.inl hx),
    key t fun x hx => (hs.union ht).mem_toFinset.2 (Or.inr hx)]
  exact Finset.sum_congr rfl fun v _ => by rw [h]

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A] [T2Space A]
  {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  [IsManifold (𝓡∂ n) ∞ S] [T2Space S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  {F : ℝ × A → N} {G : ℝ × S → N} {K : Set (A × S)}

/-- **Homotopy invariance for two maps with weights**: if the common points of two moving maps lie
in one compact set over the interior, then their number, counted with signs and locally constant
weights, does not change. -/
theorem finsum_intersectionSign_smul_eq_of_homotopies {M : Type*} [AddCommGroup M] {κ : S → M}
    (oA : Orientation IA A) (oS : Orientation (𝓡∂ n) S) (oN : Orientation IN N)
    (hdim : finrank ℝ EA + n = finrank ℝ EN)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ F) (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) IN ∞ G)
    (hκ : IsLocallyConstant κ) (hK : IsCompact K) (hKi : ∀ p ∈ K, p.2 ∈ (𝓡∂ n).interior S)
    (hFG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, F (t, a) = G (t, b) → (a, b) ∈ K)
    (h₀ : Transverse IA (𝓡∂ n) IN (fun a => F (0, a)) fun b => G (0, b))
    (h₁ : Transverse IA (𝓡∂ n) IN (fun a => F (1, a)) fun b => G (1, b)) :
    ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => F (0, a)) (fun b => G (0, b)) p.1 p.2 •
        κ p.2 =
      ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => F (1, a)) (fun b => G (1, b)) p.1 p.2 •
        κ p.2 := by
  have hFt (t : ℝ) : ContMDiff IA IN ∞ fun a => F (t, a) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hGt (t : ℝ) : ContMDiff (𝓡∂ n) IN ∞ fun b => G (t, b) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hfin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (h : Transverse IA (𝓡∂ n) IN (fun a => F (t, a)) fun b => G (t, b)) :
      (support fun p : A × S =>
        intersectionSign oA oS oN (fun a => F (t, a)) (fun b => G (t, b)) p.1 p.2).Finite :=
    (h.finite_inter_of_subset_interior hdim (hFt t) (hGt t) hK hKi).subset fun p hp => by
      have he := (intersectionSign_ne_zero_iff.1 hp).1
      exact ⟨hFG t ht _ _ he, he⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine finsum_smul_eq_of_fibre_sums (w := fun p : A × S => κ p.2) (hfin 0 h0 h₀) (hfin 1 h1 h₁)
    fun v => ?_
  let U : TopologicalSpace.Opens S := ⟨(𝓡∂ n).interior S ∩ κ ⁻¹' {v},
    ((𝓡∂ n).isOpen_interior one_ne_zero).inter (hκ {v})⟩
  have : BoundarylessManifold (𝓡∂ n) U :=
    boundarylessManifold_of_subset_interior n U inter_subset_left
  let j := partInclusion n U
  have hj := contMDiff_partInclusion n U
  have hjr : range j = U := range_partInclusion n U
  have hje : Topology.IsEmbedding j := isEmbedding_partInclusion n U
  have key (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∑ᶠ p ∈ (fun p : A × S => κ p.2) ⁻¹' {v},
          intersectionSign oA oS oN (fun a => F (t, a)) (fun b => G (t, b)) p.1 p.2 =
        intersectionNumber oA
          (oS.comap j (hj.of_le (by simp)) (bijective_mfderiv_partInclusion n U))
          oN (fun a => F (t, a)) fun b => G (t, j b) := by
    refine (finsum_mem_inter_support_eq' _ _ (range (Prod.map id j)) fun p hp => ?_).trans
      ((finsum_mem_range (injective_id.prodMap hje.injective)).trans (finsum_congr fun p =>
        (DiscEmbedding.intersectionSign_comp (σ := id) oN (oA.preservesAt_id p.1)
          (Orientation.preserves_comap oS j _ _ p.2) mdifferentiableAt_id
          (hj.mdifferentiableAt (by simp)) ((hFt t).mdifferentiableAt (by simp))
          ((hGt t).mdifferentiableAt (by simp))).symm))
    rw [range_prodMap, hjr]
    have he := (intersectionSign_ne_zero_iff.1 hp).1
    exact ⟨fun h => ⟨⟨p.1, rfl⟩, hKi p (hFG t ht _ _ he), h⟩, fun h => h.2.2⟩
  rw [key 0 h0, key 1 h1]
  have htr (t : ℝ) (h : Transverse IA (𝓡∂ n) IN (fun a => F (t, a)) fun b => G (t, b)) :
      Transverse IA (𝓡 n) IN (fun a => F (t, a)) fun b => G (t, j b) :=
    h.comp_partInclusion (U := U) (hFt t) (hGt t)
  refine ComparisonTheorems.Walker.intersectionNumber_eq_of_homotopies
    (K := Prod.map id j ⁻¹' (K ∩ {p | κ p.2 = v}))
    (by rw [finrank_euclideanSpace_fin, hdim]) hF
    (hG.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd)))
    (((Topology.IsEmbedding.id.prodMap hje).isInducing.isCompact_preimage_iff ?_).2
      (hK.inter_right ((hκ.isClosed_fiber v).preimage continuous_snd)))
    (fun t ht a b h => ⟨hFG t ht a (j b) h, (hjr.le (mem_range_self b)).2⟩) (htr 0 h₀) (htr 1 h₁)
  rw [range_prodMap, hjr]
  exact fun p hp => ⟨⟨p.1, rfl⟩, hKi p hp.1, hp.2⟩

end Manifold
