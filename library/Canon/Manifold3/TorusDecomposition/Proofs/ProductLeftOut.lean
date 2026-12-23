/-
A torus next to a product region can be left out of a torus decomposition.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.AbsorbProduct
import Canon.Manifold3.TorusDecomposition.Proofs.ProductSide
import Canon.Lemmas.NormalSurfaces.TorusFamily.Remove
import Canon.Manifold3.TorusDecomposition.Proofs.Collar
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# A torus next to a product region can be left out

Let a torus of a decomposition cobound a product with another torus of it or with a component of
the boundary, and let no other torus of the family meet the product.  Then the piece on the far
side of the first torus absorbs the product, so the family without this torus is a decomposition.

## Main results

* `NormalSurfaces.TorusUniqueness.isTorusDecomposition_sdiff_of_isParallelBy`.
-/

open Set Function Topology Filter Manifold3
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

open TorusFamily

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {𝒯 : Set (Set M)} {T : Set M}

/-- A parametrised torus of a disjoint family, as an open part of the union of the tori. -/
theorem exists_isOpenEmbedding_torus (hfin : 𝒯.Finite) (hd : 𝒯.PairwiseDisjoint id)
    (hinc : ∀ S ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) S) (hT : T ∈ 𝒯)
    {q : Circle × Circle → M} (hq : Continuous q) (hqi : Injective q) (hr : range q = T) :
    ∃ j : Circle × Circle → ↥(⋃₀ 𝒯), IsOpenEmbedding j ∧ (∀ k, (j k : M) = q k) ∧
      range j = (↑) ⁻¹' T := by
  let j : Circle × Circle → ↥(⋃₀ 𝒯) := fun k =>
    ⟨q k, subset_sUnion_of_mem hT (hr ▸ mem_range_self k)⟩
  have hrj : range j = (↑) ⁻¹' T := by
    ext x
    refine ⟨fun ⟨k, hk⟩ => hk ▸ (hr ▸ mem_range_self k : q k ∈ T), fun hx => ?_⟩
    obtain ⟨k, hk⟩ := hr.ge hx
    exact ⟨k, Subtype.ext hk⟩
  refine ⟨j, ⟨((hq.subtype_mk _).isClosedEmbedding fun a b e =>
    hqi (congrArg Subtype.val e)).isEmbedding, ?_⟩, fun k => rfl, hrj⟩
  rw [hrj]
  exact isOpen_preimage_of_mem hfin hd hinc hT

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A collar of the tori meets them in its middle only. -/
theorem eq_of_collar_mem {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : Injective c) (h0 : ∀ x, c (x, 0) = x)
    {p : ↥(⋃₀ 𝒯) × ℝ} (hp : c p ∈ ⋃₀ 𝒯) : p.2 = 0 ∧ (p.1 : M) = c p := by
  have e : p = (⟨c p, hp⟩, 0) := hc (h0 ⟨c p, hp⟩).symm
  exact ⟨congrArg Prod.snd e, congrArg (fun x => (x.1 : M)) e⟩

variable [SecondCountableTopology M]

/-- A collar of the tori of a disjoint family lies in the interior. -/
theorem collar_mem_interior (hfin : 𝒯.Finite) (hd : 𝒯.PairwiseDisjoint id)
    (hinc : ∀ S ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) S)
    {c : ↥(⋃₀ 𝒯) × ℝ → M}
    (hc : IsOpenEmbedding c) (p : ↥(⋃₀ 𝒯) × ℝ) : c p ∈ Canon.manifoldInterior 3 M := by
  obtain ⟨S, hS, hp⟩ := p.1.2
  obtain ⟨φ⟩ := nonempty_homeomorph (hinc S hS)
  obtain ⟨j, hj, hjq, hjr⟩ := exists_isOpenEmbedding_torus hfin hd hinc hS
    (continuous_subtype_val.comp φ.continuous) (Subtype.val_injective.comp φ.injective)
    (by rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_coe])
  obtain ⟨k, hk⟩ := hjr.ge (show p.1 ∈ Subtype.val ⁻¹' S from hp)
  exact (isOpen_image_and_subset_interior_torusLine
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace isOpen_univ
    (hc.comp (hj.prodMap .id)).continuous.continuousOn
    (hc.comp (hj.prodMap .id)).injective.injOn).2
    ⟨(k, p.2), mem_univ _, congrArg c (Prod.ext hk rfl)⟩

/-- **The product without the band at its second end**: a product with the band of the torus at
its second end taken away is again one with the same first end. -/
theorem exists_sdiff_end_band (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    {Φ : (Circle × Circle) × I → M} (hΦ : IsEmbedding Φ) (hT : T ∈ 𝒯) {G : Set M} (hG : G ∈ 𝒯)
    (hΦ0 : range (fun k => Φ (k, 0)) = T) (hΦ1 : range (fun k => Φ (k, 1)) = G)
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hother : ∀ p, (p.1 : M) ∉ T → (p.1 : M) ∉ G → c p ∉ range Φ) :
    ∃ Ψ : (Circle × Circle) × I → M, Continuous Ψ ∧ Injective Ψ ∧
      (∀ k, Ψ (k, 0) = Φ (k, 0)) ∧
      range Ψ = range Φ \ c '' {p | (p.1 : M) ∉ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1} := by
  have hmid := fun p => eq_of_collar_mem hc.injective h0 (p := p)
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hTG : ∀ k, Φ (k, 1) ∉ T := fun k hk => by
    obtain ⟨k', hk'⟩ := hΦ0.ge hk
    exact zero_ne_one (congrArg Prod.snd (hΦ.injective hk'))
  let flip₁ : (Circle × Circle) × I ≃ₜ (Circle × Circle) × I :=
    (Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph
  have hfr : range (Φ ∘ flip₁) = range Φ := flip₁.surjective.range_comp Φ
  obtain ⟨j₁, hj₁, hj₁q, hj₁r⟩ :=
      exists_isOpenEmbedding_torus (TorusFamily.finite h) (pairwiseDisjoint h)
    (fun _ => isIncompressibleTorus_of_mem h) hG
    (q := fun k => Φ (k, 1)) (hΦ.continuous.comp (by fun_prop))
    (fun a b e => congrArg Prod.fst (hΦ.injective e)) hΦ1
  have hj₁G : ∀ k, (j₁ k : M) ∈ G := fun k => hj₁r.le (mem_range_self k)
  obtain ⟨r, hr, hside₁⟩ := exists_side (hΦ.comp flip₁.isEmbedding) hM
    (d := fun p => c (j₁ p.1, p.2)) (hc.comp (hj₁.prodMap .id))
    (fun k => (h0 _).trans ((hj₁q k).trans (by simp [flip₁])))
    fun k ⟨p, hp⟩ => by
      have hp' : c (j₁ p.1, p.2) = Φ (k, 0) := hp.trans (by simp [flip₁])
      have hkT : Φ (k, 0) ∈ T := hΦ0.le ⟨k, rfl⟩
      have h1 := (hmid _ (hp' ▸ subset_sUnion_of_mem hT hkT)).2
      obtain ⟨k', hk'⟩ := hΦ1.ge (hj₁G p.1)
      exact hTG k' (show Φ (k', 1) ∈ T by
        rw [show Φ (k', 1) = _ from hk', h1, hp']; exact hkT)
  have hr2 : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
  let e : (Circle × Circle) × ℝ → M := fun p => c (j₁ p.1, r * p.2)
  have he : IsOpenEmbedding e := hc.comp <| hj₁.prodMap
    (Homeomorph.mulLeft₀ r (by rcases hr with rfl | rfl <;> norm_num)).isOpenEmbedding
  obtain ⟨u, hu⟩ := exists_homeomorph_sdiff_halfBand (isCompact_range hΦ.continuous) he
    fun p _ => by
      have := hside₁ (p.1, r * p.2)
      rw [hfr, ← mul_assoc, hr2, one_mul] at this
      exact this
  have heq : range Φ \ e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
      range Φ \ c '' {p | (p.1 : M) ∉ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1} := by
    ext y
    refine and_congr_right fun hy => not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(j₁ p.1, r * p.2), ⟨fun hpT => ?_, ?_⟩, rfl⟩
      · obtain ⟨k', hk'⟩ := hΦ1.ge (hj₁G p.1)
        exact hTG k' (show Φ (k', 1) ∈ T by rw [show Φ (k', 1) = _ from hk']; exact hpT)
      · have hp' : p.2 ∈ Ioo (-1 : ℝ) 1 := hp
        rcases hr with rfl | rfl <;> constructor <;> linarith [hp'.1, hp'.2]
    · rintro ⟨p, ⟨hpT, hp⟩, rfl⟩
      have hpG : (p.1 : M) ∈ G := by_contra fun hpG => hother p hpT hpG hy
      obtain ⟨k, hk⟩ := hj₁r.ge (show p.1 ∈ Subtype.val ⁻¹' G from hpG)
      refine ⟨(k, r * p.2), ?_, congrArg c (Prod.ext hk ?_)⟩
      · rcases hr with rfl | rfl <;> constructor <;> linarith [hp.1, hp.2]
      · show r * (r * p.2) = p.2
        rw [← mul_assoc, hr2, one_mul]
  let ε := hΦ.toHomeomorph
  refine ⟨fun p => u (ε p), continuous_subtype_val.comp (u.continuous.comp ε.continuous),
    Subtype.val_injective.comp (u.injective.comp ε.injective), fun k => hu _ ?_, ?_⟩
  · rintro ⟨p, -, hp⟩
    have hp' : c (j₁ p.1, r * p.2) = Φ (k, 0) := hp
    have hkT : Φ (k, 0) ∈ T := hΦ0.le ⟨k, rfl⟩
    have h1 := (hmid _ (hp' ▸ subset_sUnion_of_mem hT hkT)).2
    obtain ⟨k', hk'⟩ := hΦ1.ge (hj₁G p.1)
    exact hTG k' (show Φ (k', 1) ∈ T by rw [show Φ (k', 1) = _ from hk', h1, hp']; exact hkT)
  · rw [← heq, show (fun p => ((u (ε p)) : M)) = Subtype.val ∘ (u ∘ ε) from rfl, range_comp,
      (u.surjective.comp ε.surjective).range_eq, image_univ, Subtype.range_coe]

/-- The band of a torus that is neither end of a product and misses it misses the product. -/
private theorem notMem_range_of_off_ends (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) {G : Set M}
    {Φ : (Circle × Circle) × I → M} (hΦ : IsEmbedding Φ) (hT : T ∈ 𝒯)
    (hG : G ∈ 𝒯 ∨ ∃ x, G = connectedComponentIn ((𝓡∂ 3).boundary M) x)
    (hΦ0 : range (fun k => Φ (k, 0)) = T) (hno : ∀ S ∈ 𝒯, S ≠ T → S ≠ G → Disjoint S (range Φ))
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hG1 : ∀ k p, c p = Φ (k, 1) → (p.1 : M) ∈ G) :
    ∀ p, (p.1 : M) ∉ T → (p.1 : M) ∉ G → c p ∉ range Φ := by
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hinc := fun S (hS : S ∈ 𝒯) => isIncompressibleTorus_of_mem h hS
  have hmid := fun p => eq_of_collar_mem hc.injective h0 (p := p)
  intro p hpT hpG
  obtain ⟨S, hS, hpS⟩ := p.1.2
  have hST : S ≠ T := fun e => hpT (e ▸ hpS)
  have hSG : S ≠ G := fun e => hpG (e ▸ hpS)
  have hcon : IsPreconnected (c '' {p | (p.1 : M) ∈ S}) := by
    rw [show {p : ↥(⋃₀ 𝒯) × ℝ | (p.1 : M) ∈ S} = (Subtype.val ⁻¹' S) ×ˢ univ by ext; simp]
    refine (IsPreconnected.prod ?_ isPreconnected_univ).image c hc.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (subset_sUnion_of_mem hS)]
    exact (TorusFamily.isConnected (hinc S hS)).isPreconnected
  have hnone : ∀ q : ↥(⋃₀ 𝒯) × ℝ, (q.1 : M) ∈ S → ∀ k,
      c q ≠ Φ (k, 0) ∧ c q ≠ Φ (k, 1) := fun q hq k => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have hkT : Φ (k, 0) ∈ T := hΦ0.le ⟨k, rfl⟩
      have h1 := (hmid q (e ▸ subset_sUnion_of_mem hT hkT)).2
      exact disjoint_left.1 (pairwiseDisjoint h hS hT hST) hq
        (show (q.1 : M) ∈ T by rw [h1, e]; exact hkT)
    · have hqG := (hG1 k q e)
      rcases hG with hG | ⟨x, rfl⟩
      · exact disjoint_left.1 (pairwiseDisjoint h hS hG hSG) hq hqG
      · have hb := connectedComponentIn_subset _ _ hqG
        rw [← Canon.manifoldBoundary_eq_boundary, ← h0 q.1] at hb
        exact hb
          (collar_mem_interior (TorusFamily.finite h) (pairwiseDisjoint h) hinc hc (q.1, 0))
  rcases subset_or_disjoint_of_isPreconnected hΦ hM hcon
    (fun k ⟨q, hq, e⟩ => (hnone q hq k).1 e) (fun k ⟨q, hq, e⟩ => (hnone q hq k).2 e) with
    hin | hout
  · exact (disjoint_left.1 (hno S hS hST hSG) hpS
      (h0 p.1 ▸ hin ⟨(p.1, 0), hpS, rfl⟩)).elim
  · exact disjoint_left.1 hout ⟨p, hpS, rfl⟩

/-- A component of a closed set off the ends of a product is in the product or misses it. -/
private theorem connectedComponentIn_split [CompactSpace M] {Φ : (Circle × Circle) × I → M}
    (hΦ : IsEmbedding Φ) {G Z : Set M} (hZ0 : ∀ k, Φ (k, 0) ∉ Z)
    (hG : Disjoint G Z ∨ ∃ x, G = connectedComponentIn ((𝓡∂ 3).boundary M) x)
    (hΦ1 : range (fun k => Φ (k, 1)) = G) (hΦ0i : ∀ k, Φ (k, 0) ∈ Canon.manifoldInterior 3 M)
    {y : M} (hy : y ∈ Z) :
    (connectedComponentIn Z y ⊆ range Φ ↔ y ∈ range Φ) ∧
      (y ∉ range Φ → Disjoint (connectedComponentIn Z y) (range Φ)) := by
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hWnhds : ∀ x ∈ range Φ, x ∈ Z → range Φ ∈ 𝓝 x := by
    rintro _ ⟨⟨k, t⟩, rfl⟩ hZ
    by_cases ht0 : t = 0
    · exact absurd (ht0 ▸ hZ) (hZ0 k)
    by_cases ht1 : t = 1
    · subst ht1
      rcases hG with hG | ⟨x, rfl⟩
      · exact absurd hZ (disjoint_left.1 hG (hΦ1.le ⟨k, rfl⟩))
      · exact range_mem_nhds_boundary_end hΦ hM hΦ0i (x := x)
          (by rw [hΦ1, Canon.manifoldBoundary_eq_boundary]) k
    · exact mem_of_superset ((isOpen_product_off_ends hΦ hM).1.mem_nhds ⟨(k, t), ⟨ht0, ht1⟩, rfl⟩)
        (image_subset_range _ _)
  have hcl' : IsClosed (range Φ) := (isCompact_range hΦ.continuous).isClosed
  rcases (isPreconnected_connectedComponentIn (x := y) (F := Z)).subset_or_subset isOpen_interior
    hcl'.isOpen_compl (disjoint_left.2 fun x hx hx' => hx' (interior_subset hx))
    (fun x hx => (em (x ∈ range Φ)).imp
      (fun hxW => mem_interior_iff_mem_nhds.2 (hWnhds x hxW (connectedComponentIn_subset _ _ hx)))
      id) with hin | hout
  · have hyW := interior_subset (hin (mem_connectedComponentIn hy))
    exact ⟨iff_of_true (hin.trans interior_subset) hyW, fun e => absurd hyW e⟩
  · have hyW : y ∉ range Φ := hout (mem_connectedComponentIn hy)
    exact ⟨iff_of_false (fun e => hyW (e (mem_connectedComponentIn hy))) hyW,
      fun _ => subset_compl_iff_disjoint_right.1 hout⟩

/-- The collar of the torus at the first end of a product, turned so that its positive side is in
the product. -/
private theorem exists_productCollar (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    {Φ : (Circle × Circle) × I → M} (hΦ : IsEmbedding Φ) (hT : T ∈ 𝒯)
    (hΦ0 : range (fun k => Φ (k, 0)) = T) {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) (hG1 : ∀ k p, c p = Φ (k, 1) → p.2 = 0) :
    ∃ (b : ↥(⋃₀ 𝒯)) (s : ℝ) (d : (Circle × Circle) × ℝ → M), (b : M) ∈ T ∧ (s = 1 ∨ s = -1) ∧
      IsOpenEmbedding d ∧ (∀ p, d p ∈ range Φ ↔ 0 ≤ p.2) ∧ (∀ k, d (k, 0) = Φ (k, 0)) ∧
      (∀ t, d ((1, 1), t) = c (b, s * t)) ∧ (∀ p, ∀ q, c q = d p → (q.1 : M) ∈ T) ∧
      (∀ p, d p ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ↔ p.2 ∉ Ioo (-1 : ℝ) 1) ∧
      d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1} := by
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hTG : ∀ k, Φ (k, 1) ∉ T := fun k hk => by
    obtain ⟨k', hk'⟩ := hΦ0.ge hk
    exact zero_ne_one (congrArg Prod.snd (hΦ.injective hk'))
  have hq0 : Continuous fun k => Φ (k, 0) := hΦ.continuous.comp (by fun_prop)
  obtain ⟨j, hj, hjq, hjr⟩ :=
      exists_isOpenEmbedding_torus (TorusFamily.finite h) (pairwiseDisjoint h)
    (fun _ => isIncompressibleTorus_of_mem h) hT hq0
    (fun a b e => congrArg Prod.fst (hΦ.injective e)) hΦ0
  have hjT : ∀ k, (j k : M) ∈ T := fun k => hjr.le (mem_range_self k)
  obtain ⟨s, hs, hside⟩ := exists_side hΦ hM (d := fun p => c (j p.1, p.2))
    (hc.comp (hj.prodMap .id)) (fun k => (h0 _).trans (hjq k))
    fun k ⟨p, hp⟩ => hTG k <| by
      have hp0 := hG1 k _ hp
      rw [← hp]
      show c (j p.1, p.2) ∈ T
      rw [show p.2 = 0 from hp0, h0]
      exact hjT _
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let d : (Circle × Circle) × ℝ → M := fun p => c (j p.1, s * p.2)
  have hd : IsOpenEmbedding d := hc.comp <| hj.prodMap
    (Homeomorph.mulLeft₀ s (by rcases hs with rfl | rfl <;> norm_num)).isOpenEmbedding
  have hdW : ∀ p, d p ∈ range Φ ↔ 0 ≤ p.2 := fun p => by
    refine (hside (p.1, s * p.2)).trans ?_
    rw [← mul_assoc, hs2, one_mul]
  have hd0 : ∀ k, d (k, 0) = Φ (k, 0) := fun k => by
    simp only [d, mul_zero, h0, hjq]
  have habs : ∀ {a t : ℝ}, s * t ∈ Ioo (-a) a ↔ t ∈ Ioo (-a) a := fun {a t} => by
    rcases hs with rfl | rfl
    · rw [one_mul]
    · constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hband : ∀ a : ℝ, d '' {p | p.2 ∈ Ioo (-a) a} =
      c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-a) a} := fun a => by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(j p.1, s * p.2), ⟨hjT _, habs.2 hp⟩, rfl⟩
    · rintro ⟨p, ⟨hpT, hp⟩, rfl⟩
      obtain ⟨k, hk⟩ := hjr.ge (show p.1 ∈ Subtype.val ⁻¹' T from hpT)
      refine ⟨(k, s * p.2), habs.2 hp, congrArg c (Prod.ext hk ?_)⟩
      show s * (s * p.2) = p.2
      rw [← mul_assoc, hs2, one_mul]
  refine ⟨j (1, 1), s, d, hjT _, hs, hd, hdW, hd0, fun t => rfl, fun p q e => ?_, fun p => ?_,
    hband 1⟩
  · rw [hc.injective e]
    exact hjT p.1
  · refine ⟨fun hp hp' => hp ⟨(j p.1, s * p.2), habs.2 hp', rfl⟩, fun hp ⟨q, hq, e⟩ => hp ?_⟩
    rw [hc.injective e] at hq
    exact habs.1 hq

/-- The product without the band of the torus or boundary component at its second end. -/
private theorem exists_sdiff_far_band (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) {G : Set M}
    {Φ : (Circle × Circle) × I → M} (hΦ : IsEmbedding Φ) (hT : T ∈ 𝒯)
    (hG : G ∈ 𝒯 ∨ ∃ x, G = connectedComponentIn ((𝓡∂ 3).boundary M) x)
    (hΦ0 : range (fun k => Φ (k, 0)) = T) (hΦ1 : range (fun k => Φ (k, 1)) = G)
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hother : ∀ p, (p.1 : M) ∉ T → (p.1 : M) ∉ G → c p ∉ range Φ) :
    ∃ Ψ : (Circle × Circle) × I → M, Continuous Ψ ∧ Injective Ψ ∧
      (∀ k, Ψ (k, 0) = Φ (k, 0)) ∧
      range Ψ = range Φ \ c '' {p | (p.1 : M) ∉ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1} := by
  have hinc := fun S (hS : S ∈ 𝒯) => isIncompressibleTorus_of_mem h hS
  rcases hG with hG | ⟨x, rfl⟩
  · exact exists_sdiff_end_band h hΦ hT hG hΦ0 hΦ1 hc h0 hother
  · refine ⟨Φ, hΦ.continuous, hΦ.injective, fun k => rfl, ?_⟩
    rw [sdiff_eq_left.2]
    refine disjoint_left.2 ?_
    rintro _ hy ⟨p, ⟨hpT, -⟩, rfl⟩
    refine hother p hpT (fun hpG => ?_) hy
    have hb := connectedComponentIn_subset _ _ hpG
    rw [← Canon.manifoldBoundary_eq_boundary, ← h0 p.1] at hb
    exact hb (collar_mem_interior (TorusFamily.finite h) (pairwiseDisjoint h) hinc hc (p.1, 0))

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [SecondCountableTopology M] in
/-- The far piece, half the band and the product make both pieces and the band. -/
private theorem union_pieces_eq {d : (Circle × Circle) × ℝ → M} {P Q R : Set M}
    (hQd : ∀ p : (Circle × Circle) × ℝ, p.2 = -1 → d p ∈ Q)
    (hP : R \ d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = P) (hRd : ∀ p, 0 ≤ p.2 → d p ∈ R) :
    Q ∪ d '' {p | p.2 ∈ Icc (-1 : ℝ) 0} ∪ R = P ∪ Q ∪ d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
  refine Subset.antisymm (union_subset (union_subset ?_ ?_) fun y hy => ?_) ?_
  · exact fun y hy => .inl (.inr hy)
  · rintro _ ⟨p, hp, rfl⟩
    rcases hp.1.eq_or_lt with h' | h'
    · exact .inl (.inr (hQd p h'.symm))
    · exact .inr ⟨p, ⟨h', by linarith [hp.2]⟩, rfl⟩
  · by_cases hb : y ∈ d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
    · exact .inr hb
    · exact .inl (.inl (hP.le ⟨hy, hb⟩))
  · rintro y ((hy | hy) | ⟨p, hp, rfl⟩)
    · exact .inr (hP.ge hy).1
    · exact .inl (.inl hy)
    · rcases le_or_gt 0 p.2 with h' | h'
      · exact .inr (hRd p h')
      · exact .inl (.inr ⟨p, ⟨hp.1.le, h'.le⟩, rfl⟩)

/-- **A torus next to a product left out**: if a torus of a decomposition and another torus of it,
or a component of the boundary, bound a product which the other tori miss, then the family
without the first is a decomposition. -/
theorem isTorusDecomposition_sdiff_of_isParallelBy [CompactSpace M] {G W : Set M}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hT : T ∈ 𝒯)
    (hG : G ∈ 𝒯 ∨ ∃ x, G = connectedComponentIn ((𝓡∂ 3).boundary M) x)
    (hW : IsParallelBy T G W) (hno : ∀ S ∈ 𝒯, S ≠ T → S ≠ G → Disjoint S W) :
    IsTorusDecomposition (𝓡∂ 3) (𝒯 \ {T}) := by
  obtain ⟨Φ, hΦ, rfl, hΦ0, hΦ1⟩ := hW
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  obtain ⟨c, hc, h0, hcl, hpiece⟩ := exists_closed_band h
  have hinc := fun S (hS : S ∈ 𝒯) => isIncompressibleTorus_of_mem h hS
  have hmid := fun p => eq_of_collar_mem hc.injective h0 (p := p)
  have hTG : ∀ k, Φ (k, 1) ∉ T := fun k hk => by
    obtain ⟨k', hk'⟩ := hΦ0.ge hk
    exact zero_ne_one (congrArg Prod.snd (hΦ.injective hk'))
  have hTi : ∀ x ∈ T, x ∈ Canon.manifoldInterior 3 M := fun x hx => by
    have := collar_mem_interior (TorusFamily.finite h) (pairwiseDisjoint h) hinc hc
      (⟨x, subset_sUnion_of_mem hT hx⟩, 0)
    rwa [h0] at this
  have hG1 : ∀ k p, c p = Φ (k, 1) → (p.1 : M) ∈ G ∧ p.2 = 0 := fun k p hp => by
    have hkG : Φ (k, 1) ∈ G := hΦ1.le ⟨k, rfl⟩
    rcases hG with hG | ⟨x, rfl⟩
    · obtain ⟨hp0, hp1⟩ := hmid p (hp ▸ subset_sUnion_of_mem hG hkG)
      exact ⟨hp1 ▸ hp ▸ hkG, hp0⟩
    · have hb := connectedComponentIn_subset _ _ hkG
      rw [← Canon.manifoldBoundary_eq_boundary, ← hp] at hb
      exact absurd (collar_mem_interior (TorusFamily.finite h) (pairwiseDisjoint h) hinc hc p) hb
  -- the collar at the torus, and the side of the product
  obtain ⟨b, s, d, hbT, hs, hd, hdW, hd0, hbd, hdT, hZd, hband⟩ :=
    exists_productCollar h hΦ hT hΦ0 hc h0 fun k p hp => (hG1 k p hp).2
  -- the bands of the tori off the ends miss the product
  have hother := notMem_range_of_off_ends h hΦ hT hG hΦ0 hno hc h0
    fun k p hp => (hG1 k p hp).1
  -- the product without the band at its second end
  obtain ⟨Ψ, hΨc, hΨi, hΨ0, hΨr⟩ := exists_sdiff_far_band h hΦ hT hG hΦ0 hΦ1 hc h0 hother
  -- the two pieces at the torus
  let Z : Set M := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  have hZc : IsClosed Z := isClosed_compl_band hc
  have hsplit : ∀ y ∈ Z, (connectedComponentIn Z y ⊆ range Φ ↔ y ∈ range Φ) ∧
      (y ∉ range Φ → Disjoint (connectedComponentIn Z y) (range Φ)) := fun y hy =>
    connectedComponentIn_split hΦ
      (fun k hk => (hZd (k, 0)).1 ((hd0 k).symm ▸ hk) (by norm_num))
      (hG.imp (fun hG => disjoint_left.2 fun x hx hxZ =>
        hxZ ⟨(⟨x, subset_sUnion_of_mem hG hx⟩, 0), by norm_num, h0 _⟩) id)
      hΦ1 (fun k => hTi _ (hΦ0.le ⟨k, rfl⟩)) hy
  set P := connectedComponentIn Z (c (b, s))
  set Q := connectedComponentIn Z (c (b, -s))
  have hd1 : d ((1, 1), 1) = c (b, s) := by rw [hbd, mul_one]
  have hd2 : d ((1, 1), -1) = c (b, -s) := by rw [hbd, mul_neg_one]
  have hPZ : c (b, s) ∈ Z := hd1 ▸ (hZd _).2 (by norm_num)
  have hQZ : c (b, -s) ∈ Z := hd2 ▸ (hZd _).2 (by norm_num)
  have hPW : c (b, s) ∈ range Φ := hd1 ▸ (hdW _).2 zero_le_one
  have hQW : Disjoint Q (range Φ) :=
    (hsplit _ hQZ).2 (hd2 ▸ fun e => absurd ((hdW _).1 e) (by norm_num))
  have hΨW : range Ψ ⊆ range Φ := hΨr.trans_subset sdiff_subset
  have hΨd : ∀ p : (Circle × Circle) × ℝ, 0 ≤ p.2 → d p ∈ range Ψ := fun p hp => by
    refine hΨr.ge ⟨(hdW p).2 hp, ?_⟩
    rintro ⟨q, ⟨hqT, -⟩, e⟩
    exact hqT (hdT p q e)
  obtain ⟨u, -⟩ := exists_homeomorph_sdiff_halfBand (isCompact_range hΨc) hd
    fun p _ => ⟨fun hp => (hdW p).1 (hΨW hp), hΨd p⟩
  have hZW : range Ψ \ d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = range Φ ∩ Z := by
    rw [hΨr, hband]
    refine Subset.antisymm (fun y hy => ⟨hy.1.1, ?_⟩) fun y hy =>
      ⟨⟨hy.1, fun ⟨p, hp, e⟩ => hy.2 ⟨p, hp.2, e⟩⟩, fun ⟨p, hp, e⟩ => hy.2 ⟨p, hp.2, e⟩⟩
    rintro ⟨p, hp, rfl⟩
    by_cases hpT : (p.1 : M) ∈ T
    · exact hy.2 ⟨p, ⟨hpT, hp⟩, rfl⟩
    · exact hy.1.2 ⟨p, ⟨hpT, hp⟩, rfl⟩
  have hPeq : P = range Φ ∩ Z := by
    refine Subset.antisymm (subset_inter ((hsplit _ hPZ).1.2 hPW)
      (connectedComponentIn_subset _ _)) ?_
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨hPW, hPZ⟩ inter_subset_right
    rw [← hZW]
    have : PreconnectedSpace ↥(range Ψ) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_range hΨc)
    rw [isPreconnected_iff_preconnectedSpace]
    exact u.surjective.denseRange.preconnectedSpace u.continuous
  -- the far piece absorbs the product
  have hQc : IsCompact Q := (isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hQZ))
      (hZc.closure_subset_iff.2 (connectedComponentIn_subset _ _)))).isCompact
  have hQd : ∀ p : (Circle × Circle) × ℝ, p.2 ∈ Icc (-2 : ℝ) (-1) → d p ∈ Q := by
    refine fun p hp => (((isPreconnected_univ.prod isPreconnected_Icc).image d
      hd.continuous.continuousOn).subset_connectedComponentIn
      ⟨((1, 1), -1), ⟨trivial, by norm_num⟩, hd2⟩ ?_) ⟨p, ⟨trivial, hp⟩, rfl⟩
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact (hZd q).2 fun hq' => by linarith [hq.2, hq'.1]
  obtain ⟨v⟩ := exists_homeomorph_absorbed_product hQc hd hΨc hΨi
    (fun k => (hΨ0 k).trans (hd0 k).symm) (fun p hp => (hdW p).1 (hΨW hp)) (hQW.mono_right hΨW)
    (fun p hp => ⟨fun hpQ => by_contra fun hlt => (le_or_gt 1 p.2).elim
        (fun h1 => disjoint_left.1 hQW hpQ ((hdW p).2 (zero_le_one.trans h1)))
        (fun h1 => (hZd p).1 (connectedComponentIn_subset _ _ hpQ) ⟨not_le.1 hlt, h1⟩),
      fun h1 => hQd p ⟨hp.1.le, h1⟩⟩)
    fun k => hQd _ ⟨le_rfl, by norm_num⟩
  have hFN : Q ∪ d '' {p | p.2 ∈ Icc (-1 : ℝ) 0} ∪ range Ψ =
      P ∪ Q ∪ c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1} := by
    rw [← hband]
    exact union_pieces_eq (fun p hp => hQd p ⟨by linarith, hp.le⟩) (hZW.trans hPeq.symm) hΨd
  refine isTorusDecomposition_sdiff_of_merged h hT hc h0 hcl hpiece (b := b) hbT
    (N := P ∪ Q ∪ c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1}) ?_ ?_
  · rcases hs with rfl | rfl
    · rfl
    · simp only [P, Q, Z, neg_neg, union_comm (connectedComponentIn _ (c (b, -1)))]
  · let w := (Homeomorph.setCongr hFN.symm).trans v
    exact (hpiece _ hQZ).imp (fun ⟨S⟩ => ⟨S.map w.symm⟩) (isAtoroidal_congr w.symm)

end NormalSurfaces.TorusUniqueness
