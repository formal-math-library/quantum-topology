/-
Intersection numbers with the interior of a manifold with boundary.
-/
import Canon.Lemmas.DiscEmbedding.Dual.SignChart
import Canon.Lemmas.Manifold.TubeIntersection.Count
import Canon.Lemmas.Published5.Coincidence.Isotopy
import Canon.Lemmas.Skein.ChebyshevFrobenius.InteriorGenerators
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.Pullback

/-!
# Intersections with the interior of a manifold with boundary

A compact manifold that moves without meeting the boundary of a proper map `g` keeps its
intersection number with `g`, and the number of its points on `g` with locally constant weights.

## Main results

* `Manifold.Transverse.finite_inter_of_subset_interior`: there are finitely many such points.
* `Manifold.finsum_intersectionSign_smul_eq_of_isCompact`: the homotopy invariance, if the common
  points form a compact set.
* `Manifold.finsum_intersectionSign_smul_eq_of_homotopy`: the homotopy invariance, if the moving
  manifold is compact.
-/

open Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Comp

variable {EA HA A EA' HA' A' EB HB B EB' HB' B' EN HN N : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA] [TopologicalSpace A]
  [ChartedSpace HA A] {IA : ModelWithCorners ℝ EA HA}
  [NormedAddCommGroup EA'] [NormedSpace ℝ EA'] [TopologicalSpace HA'] [TopologicalSpace A']
  [ChartedSpace HA' A'] {IA' : ModelWithCorners ℝ EA' HA'}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB] [TopologicalSpace B]
  [ChartedSpace HB B] {IB : ModelWithCorners ℝ EB HB}
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB'] [TopologicalSpace B']
  [ChartedSpace HB' B'] {IB' : ModelWithCorners ℝ EB' HB'}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN] [TopologicalSpace N]
  [ChartedSpace HN N] {IN : ModelWithCorners ℝ EN HN}
  {ψ : A' → A} {χ : B' → B} {f : A → N} {g : B → N}

/-- Maps with surjective differentials keep transversality. -/
theorem Transverse.comp_comp (h : Transverse IA IB IN f g) (hψ : MDifferentiable IA' IA ψ)
    (hχ : MDifferentiable IB' IB χ) (hf : MDifferentiable IA IN f) (hg : MDifferentiable IB IN g)
    (pA : ∀ a, Surjective (mfderiv IA' IA ψ a)) (pB : ∀ b, Surjective (mfderiv IB' IB χ b)) :
    Transverse IA' IB' IN (f ∘ ψ) (g ∘ χ) := fun a b he y => by
  obtain ⟨⟨v, w⟩, hvw⟩ := h (ψ a) (χ b) he y
  obtain ⟨v', rfl⟩ := pA a v
  obtain ⟨w', rfl⟩ := pB b w
  refine ⟨(v', w'), Eq.trans ?_ hvw⟩
  change (show EN from mfderiv IA' IN (f ∘ ψ) a v') + (show EN from mfderiv IB' IN (g ∘ χ) b w') = _
  rw [mfderiv_comp a (hf _) (hψ a), mfderiv_comp b (hg _) (hχ b)]
  rfl

end Comp

section Part

variable (n : ℕ) [NeZero n] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]

/-- An open set without boundary points, charted over Euclidean space, with its inclusion. -/
def partInclusion (U : TopologicalSpace.Opens S) [BoundarylessManifold (𝓡∂ n) U] :
    OverEuclidean n U → S :=
  Subtype.val ∘ (OverEuclidean.diffeomorph n U ∞).symm

variable (U : TopologicalSpace.Opens S) [BoundarylessManifold (𝓡∂ n) U]

theorem contMDiff_partInclusion : ContMDiff (𝓡 n) (𝓡∂ n) ∞ (partInclusion n U) :=
  contMDiff_subtype_val.comp (OverEuclidean.diffeomorph n U ∞).symm.contMDiff

theorem bijective_mfderiv_partInclusion (x : OverEuclidean n U) :
    Bijective (mfderiv (𝓡 n) (𝓡∂ n) (partInclusion n U) x) := by
  let Φ := OverEuclidean.diffeomorph n U ∞
  have h := mfderiv_comp x ((contMDiff_subtype_val (I := 𝓡∂ n) (n := ∞)).mdifferentiableAt
    (by simp) (x := Φ.symm x)) (Φ.symm.contMDiff.mdifferentiableAt (by simp) (x := x))
  rw [show partInclusion n U = Subtype.val ∘ Φ.symm from rfl, h, mfderiv_opens_subtype_val]
  exact ((Φ.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective

theorem range_partInclusion : range (partInclusion n U) = U :=
  ((range_comp_subset_range _ _).antisymm (by simp)).trans Subtype.range_val

theorem isEmbedding_partInclusion : Topology.IsEmbedding (partInclusion n U) :=
  Topology.IsEmbedding.subtypeVal.comp
    (OverEuclidean.diffeomorph n U ∞).symm.toHomeomorph.isEmbedding

omit [IsManifold (𝓡∂ n) ∞ S] [BoundarylessManifold (𝓡∂ n) U] in
/-- An open set of interior points has no boundary. -/
theorem boundarylessManifold_of_subset_interior (hU : (U : Set S) ⊆ (𝓡∂ n).interior S) :
    BoundarylessManifold (𝓡∂ n) U :=
  ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hU x.2)⟩

end Part

/-- The common points of the maps of a homotopy of a compact space and of a proper map form a
compact set. -/
theorem isCompact_setOf_homotopy_eq {A S N : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace S] [TopologicalSpace N] [T2Space N] {H : ℝ × A → N} (hH : Continuous H)
    {g : S → N} (hg : IsProperMap g) :
    IsCompact {p : A × S | ∃ t ∈ Icc (0 : ℝ) 1, H (t, p.1) = g p.2} := by
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hQ : IsCompact {q : ℝ × A × S | q.1 ∈ Icc 0 1 ∧ H (q.1, q.2.1) = g q.2.2} := by
    refine (hI.prod (isCompact_univ.prod (hg.isCompact_preimage
      ((hI.prod isCompact_univ).image hH)))).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter (isClosed_eq (hH.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
        (hg.continuous.comp (continuous_snd.comp continuous_snd)))) ?_
    rintro ⟨t, a, b⟩ ⟨ht, h⟩
    exact ⟨ht, trivial, (t, a), ⟨ht, trivial⟩, h⟩
  convert hQ.image continuous_snd
  ext p
  exact ⟨fun ⟨t, ht, h⟩ => ⟨(t, p), ⟨ht, h⟩, rfl⟩, fun ⟨q, ⟨ht, h⟩, hq⟩ => hq ▸ ⟨q.1, ht, h⟩⟩

section Pieces

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A] [T2Space A]
  {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  [IsManifold (𝓡∂ n) ∞ S] [T2Space S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  {f : A → N} {H : ℝ × A → N} {g : S → N} {U : TopologicalSpace.Opens S} {K : Set (A × S)}

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N]
  [IA.Boundaryless] [T2Space A] [T2Space S] [T2Space N] [IN.Boundaryless] in
/-- Transversality to an open part. -/
theorem Transverse.comp_partInclusion [BoundarylessManifold (𝓡∂ n) U]
    (h : Transverse IA (𝓡∂ n) IN f g) (hf : ContMDiff IA IN ∞ f) (hg : ContMDiff (𝓡∂ n) IN ∞ g) :
    Transverse IA (𝓡 n) IN f (g ∘ partInclusion n U) :=
  h.comp_comp (ψ := id) mdifferentiable_id ((contMDiff_partInclusion n U).mdifferentiable (by simp))
    (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))
    (fun a => by rw [mfderiv_id]; exact surjective_id)
    fun b => (bijective_mfderiv_partInclusion n U b).2

omit [IsManifold IA ∞ A] [IsManifold IN ∞ N] [T2Space S] [IN.Boundaryless] [T2Space A] in
/-- Transverse maps of complementary dimensions meet in finitely many pairs of a compact set of
interior points. -/
theorem Transverse.finite_inter_of_subset_interior (h : Transverse IA (𝓡∂ n) IN f g)
    (hdim : finrank ℝ EA + n = finrank ℝ EN) (hf : ContMDiff IA IN ∞ f)
    (hg : ContMDiff (𝓡∂ n) IN ∞ g) (hK : IsCompact K)
    (hKi : ∀ p ∈ K, p.2 ∈ (𝓡∂ n).interior S) : (K ∩ {p | f p.1 = g p.2}).Finite := by
  let U : TopologicalSpace.Opens S := ⟨(𝓡∂ n).interior S, (𝓡∂ n).isOpen_interior one_ne_zero⟩
  have : BoundarylessManifold (𝓡∂ n) U := boundarylessManifold_of_subset_interior n U subset_rfl
  let j := partInclusion n U
  have hjr : range j = (𝓡∂ n).interior S := range_partInclusion n U
  have hKr : K ⊆ range (Prod.map (id : A → A) j) := fun p hp => by
    rw [range_prodMap, hjr]
    exact ⟨⟨p.1, rfl⟩, hKi p hp⟩
  refine (((h.comp_partInclusion (U := U) hf hg).finite_inter_of_isCompact (hf.of_le (by simp))
    ((hg.comp (contMDiff_partInclusion n U)).of_le (by simp))
    (by rw [finrank_euclideanSpace_fin, hdim])
    (((Topology.IsEmbedding.id.prodMap
      (isEmbedding_partInclusion n U)).isInducing.isCompact_preimage_iff hKr).2 hK)).image
        (Prod.map id j)).subset fun p hp => ?_
  obtain ⟨q, rfl⟩ := hKr hp.1
  exact ⟨q, hp, rfl⟩

/-- **Homotopy invariance on a part of the interior**: if all pairs of a homotopy with the points of
the open set `U` of a manifold with boundary lie in one compact set over `U`, then the two ends have
the same intersection number with `U`. -/
theorem finsum_mem_intersectionSign_eq_of_homotopy (oA : Orientation IA A)
    (oS : Orientation (𝓡∂ n) S) (oN : Orientation IN N)
    (hdim : finrank ℝ EA + n = finrank ℝ EN)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H) (hg : ContMDiff (𝓡∂ n) IN ∞ g)
    (hU : (U : Set S) ⊆ (𝓡∂ n).interior S) (hK : IsCompact K) (hKU : ∀ p ∈ K, p.2 ∈ U)
    (hHK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, ∀ b ∈ U, H (t, a) = g b → (a, b) ∈ K)
    (h₀ : Transverse IA (𝓡∂ n) IN (fun a => H (0, a)) g)
    (h₁ : Transverse IA (𝓡∂ n) IN (fun a => H (1, a)) g) :
    ∑ᶠ p ∈ {p : A × S | p.2 ∈ U}, intersectionSign oA oS oN (fun a => H (0, a)) g p.1 p.2 =
      ∑ᶠ p ∈ {p : A × S | p.2 ∈ U}, intersectionSign oA oS oN (fun a => H (1, a)) g p.1 p.2 := by
  have : BoundarylessManifold (𝓡∂ n) U := boundarylessManifold_of_subset_interior n U hU
  let j := partInclusion n U
  have hj := contMDiff_partInclusion n U
  have hjr : range j = U := range_partInclusion n U
  have hje : Topology.IsEmbedding j := isEmbedding_partInclusion n U
  have key (t : ℝ) (ht : ContMDiff IA IN ∞ fun a => H (t, a)) :
      ∑ᶠ p ∈ {p : A × S | p.2 ∈ U}, intersectionSign oA oS oN (fun a => H (t, a)) g p.1 p.2 =
        intersectionNumber oA
          (oS.comap j (hj.of_le (by simp)) (bijective_mfderiv_partInclusion n U))
          oN (fun a => H (t, a)) (g ∘ j) := by
    have hr : {p : A × S | p.2 ∈ U} = range (Prod.map id j) := by
      ext p
      rw [range_prodMap, hjr]
      simp
    rw [hr, finsum_mem_range (injective_id.prodMap hje.injective)]
    exact finsum_congr fun p => (DiscEmbedding.intersectionSign_comp (σ := id) oN
      (oA.preservesAt_id p.1) (Orientation.preserves_comap oS j _ _ p.2) mdifferentiableAt_id
      (hj.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))).symm
  have hHt (t : ℝ) : ContMDiff IA IN ∞ fun a => H (t, a) :=
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  rw [key 0 (hHt 0), key 1 (hHt 1)]
  refine Published5.intersectionNumber_eq_of_homotopy (K := Prod.map id j ⁻¹' K)
    (by rw [finrank_euclideanSpace_fin, hdim]) hH (hg.comp hj)
    (((Topology.IsEmbedding.id.prodMap hje).isInducing.isCompact_preimage_iff ?_).2 hK)
    (fun t ht a b h => hHK t ht a (j b) (hjr.le (mem_range_self b)) h)
    (h₀.comp_partInclusion (hHt 0) hg) (h₁.comp_partInclusion (hHt 1) hg)
  rw [range_prodMap, hjr]
  exact fun p hp => ⟨⟨p.1, rfl⟩, hKU p hp⟩

variable {G : Type*} [AddCommGroup G] {κ : S → G}

/-- **Homotopy invariance with weights**: a homotopy whose points on `g` form a compact set over the
interior keeps their number, counted with signs and locally constant weights. -/
theorem finsum_intersectionSign_smul_eq_of_isCompact (oA : Orientation IA A)
    (oS : Orientation (𝓡∂ n) S) (oN : Orientation IN N)
    (hdim : finrank ℝ EA + n = finrank ℝ EN)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H) (hg : ContMDiff (𝓡∂ n) IN ∞ g)
    (hκ : IsLocallyConstant κ) (hK : IsCompact K) (hKi : ∀ p ∈ K, p.2 ∈ (𝓡∂ n).interior S)
    (hHK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, H (t, a) = g b → (a, b) ∈ K)
    (h₀ : Transverse IA (𝓡∂ n) IN (fun a => H (0, a)) g)
    (h₁ : Transverse IA (𝓡∂ n) IN (fun a => H (1, a)) g) :
    ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (0, a)) g p.1 p.2 • κ p.2 =
      ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (1, a)) g p.1 p.2 • κ p.2 := by
  classical
  have hV : ((fun p : A × S => κ p.2) '' K).Finite := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    rw [image_eq_range]
    exact (hκ.comp_continuous (continuous_snd.comp continuous_subtype_val)).range_finite
  let U (v : G) : TopologicalSpace.Opens S := ⟨(𝓡∂ n).interior S ∩ κ ⁻¹' {v},
    ((𝓡∂ n).isOpen_interior one_ne_zero).inter (hκ {v})⟩
  have hHt (t : ℝ) : ContMDiff IA IN ∞ fun a => H (t, a) :=
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have key (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (h : Transverse IA (𝓡∂ n) IN (fun a => H (t, a)) g) :
      ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (t, a)) g p.1 p.2 • κ p.2 =
        ∑ v ∈ hV.toFinset, (∑ᶠ p ∈ {p : A × S | p.2 ∈ U v},
          intersectionSign oA oS oN (fun a => H (t, a)) g p.1 p.2) • v := by
    have hfin := h.finite_inter_of_subset_interior hdim (hHt t) hg hK hKi
    have hmem (p : A × S) (hp : intersectionSign oA oS oN (fun a => H (t, a)) g p.1 p.2 ≠ 0) :
        p ∈ hfin.toFinset := by
      have he := (intersectionSign_ne_zero_iff.1 hp).1
      exact hfin.mem_toFinset.2 ⟨hHK t ht _ _ he, he⟩
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun p hp =>
      hmem p fun h0 => hp (by simp only [h0, zero_smul])]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : A × S => κ p.2) (t := hV.toFinset)
      fun p hp => hV.mem_toFinset.2 ⟨p, (hfin.mem_toFinset.1 hp).1, rfl⟩]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [finsum_mem_eq_sum_of_subset (t := {p ∈ hfin.toFinset | κ p.2 = v}) _ ?_ ?_,
      Finset.sum_smul]
    · exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    · exact fun p hp => Finset.mem_filter.2 ⟨hmem p hp.2, hp.1.2⟩
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact ⟨hKi p (hfin.mem_toFinset.1 h1).1, h2⟩
  rw [key 0 (left_mem_Icc.2 zero_le_one) h₀, key 1 (right_mem_Icc.2 zero_le_one) h₁]
  refine Finset.sum_congr rfl fun v _ => congrArg (· • v) ?_
  refine finsum_mem_intersectionSign_eq_of_homotopy (U := U v) (K := K ∩ {p | κ p.2 = v}) oA oS oN
    hdim hH hg inter_subset_left (hK.inter_right ?_) (fun p hp => ⟨hKi p hp.1, hp.2⟩)
    (fun t ht a b hb' h => ⟨hHK t ht a b h, hb'.2⟩) h₀ h₁
  exact (hκ.isClosed_fiber v).preimage continuous_snd

/-- A homotopy of a compact manifold which misses the boundary of a proper map `g` keeps the number
of points on `g`, counted with signs and locally constant weights. -/
theorem finsum_intersectionSign_smul_eq_of_homotopy [CompactSpace A] (oA : Orientation IA A)
    (oS : Orientation (𝓡∂ n) S) (oN : Orientation IN N)
    (hdim : finrank ℝ EA + n = finrank ℝ EN)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H) (hg : ContMDiff (𝓡∂ n) IN ∞ g)
    (hgp : IsProperMap g) (hκ : IsLocallyConstant κ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, ∀ b ∈ (𝓡∂ n).boundary S, H (t, a) ≠ g b)
    (h₀ : Transverse IA (𝓡∂ n) IN (fun a => H (0, a)) g)
    (h₁ : Transverse IA (𝓡∂ n) IN (fun a => H (1, a)) g) :
    ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (0, a)) g p.1 p.2 • κ p.2 =
      ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (1, a)) g p.1 p.2 • κ p.2 := by
  refine finsum_intersectionSign_smul_eq_of_isCompact oA oS oN hdim hH hg hκ
    (isCompact_setOf_homotopy_eq hH.continuous hgp) ?_ (fun t ht a b h => ⟨t, ht, h⟩) h₀ h₁
  rintro ⟨a, b⟩ ⟨t, ht, h⟩
  by_contra hc
  exact hb t ht a b (((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint b).2 hc) h

end Pieces

end Manifold
