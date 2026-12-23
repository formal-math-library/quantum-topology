/-
Products in a piece give products in the manifold.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Parallel
import Canon.Manifold3.TorusDecomposition.Proofs.PieceManifold
import Canon.Manifold3.TorusDecomposition.Proofs.ProductLeftOut

/-!
# Products in a piece

A component of the boundary of a piece of a manifold cut along a collar of tori is a level of the
collar over one torus, or a component of the boundary of the manifold.  So a product inside a
piece that ends on its boundary continues along the collar to one that ends on a torus of the
family or on the boundary of the manifold, and a piece that is itself a product makes the torus
beside it parallel to another one or to the boundary, unless both ends lie beside that torus.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_isParallelBy_of_piece`.
* `NormalSurfaces.TorusUniqueness.exists_isParallelBy_or_ends_of_product`.
-/

noncomputable section

open Set Function Topology Manifold3
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {𝒰 : Set (Set M)}
  (hfin : 𝒰.Finite) (hd : 𝒰.PairwiseDisjoint id)
  (hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F) {c : ↥(⋃₀ 𝒰) × ℝ → M}
  (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)

include hfin hinc in
omit [T2Space M] [SecondCountableTopology M] in
/-- The union of the tori is compact. -/
private theorem isCompact_union : IsCompact (⋃₀ 𝒰) :=
  hfin.isCompact_sUnion fun F hF => TorusFamily.isCompact (hinc F hF)

include hfin hd hinc hc in
omit [SecondCountableTopology M] in
/-- The collar over one torus, parametrised by the torus. -/
private theorem exists_band_torus {T : Set M} (hT : T ∈ 𝒰) :
    ∃ d : (Circle × Circle) × ℝ → M, IsEmbedding d ∧
      ∀ J : Set ℝ, d '' {p | p.2 ∈ J} = c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ J} := by
  obtain ⟨φ⟩ := TorusFamily.nonempty_homeomorph (hinc T hT)
  obtain ⟨j, hj, -, hjr⟩ := exists_isOpenEmbedding_torus hfin hd hinc hT
    (q := fun k => (φ k : M)) (continuous_subtype_val.comp φ.continuous)
    (Subtype.val_injective.comp φ.injective) (by
      rw [show (fun k => (φ k : M)) = Subtype.val ∘ φ from rfl, φ.surjective.range_comp,
        Subtype.range_coe])
  refine ⟨c ∘ Prod.map j id, hc.isEmbedding.comp (hj.isEmbedding.prodMap IsEmbedding.id),
    fun J => ?_⟩
  rw [image_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hjr.subset (mem_range_self q.1), hq⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := hjr.symm.subset h1
    exact ⟨(k, p.2), h2, Prod.ext hk rfl⟩

include h0 in
omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The middle level over a torus is the torus. -/
private theorem image_middle {T : Set M} (hT : T ∈ 𝒰) :
    c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ ({0} : Set ℝ)} = T := by
  refine Subset.antisymm ?_ fun x hx => ⟨(⟨x, T, hT, hx⟩, 0), ⟨hx, rfl⟩, h0 _⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, rfl : t = 0⟩, rfl⟩
  rwa [h0]

include hfin hd hinc hc h0 in
omit [SecondCountableTopology M] in
/-- The part of the collar between a level over a torus and the torus is a product. -/
private theorem isParallelBy_level {T : Set M} (hT : T ∈ 𝒰) {t : ℝ} (ht : t ≠ 0) :
    IsParallelBy T (c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ ({t} : Set ℝ)})
      (c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ uIcc 0 t}) := by
  obtain ⟨d, hde, himg⟩ := exists_band_torus hfin hd hinc hc hT
  have h := isParallelBy_band hde ht.symm
  rw [show d '' {p | p.2 = (0 : ℝ)} = c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ ({0} : Set ℝ)} from himg {0},
    show d '' {p | p.2 = t} = c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ ({t} : Set ℝ)} from himg {t},
    himg (uIcc 0 t), image_middle h0 hT] at h
  exact h

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A height of the closed band that stays in the cut set is an end. -/
private theorem eq_of_mem_cutSet {S : Set M} {c : ↥S × ℝ → M} {p : ↥S × ℝ} {t : ℝ}
    (ht : t = 1 ∨ t = -1) (hp : p.2 ∈ uIcc 0 t) (hcut : c p ∈ cutSet c) : p.2 = t := by
  by_contra hne
  refine hcut ⟨p, ?_, rfl⟩
  rcases ht with rfl | rfl
  · rw [uIcc_of_le zero_le_one] at hp
    exact ⟨by linarith [hp.1], hp.2.lt_of_ne hne⟩
  · rw [uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 0)] at hp
    exact ⟨hp.1.lt_of_ne (Ne.symm hne), by linarith [hp.2]⟩

variable (hint : range c ⊆ (𝓡∂ 3).interior M) {y : M} (hy : y ∈ cutSet c)

omit [T2Space M] [SecondCountableTopology M] in
include hint in
/-- The collar misses the boundary. -/
private theorem notMem_boundary (p : ↥(⋃₀ 𝒰) × ℝ) : c p ∉ (𝓡∂ 3).boundary M := fun h =>
  ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint (mem_range_self p)) h

include hfin hd hinc hc hint hy in
/-- The component of the boundary of a piece at an end of the band is the level over a torus. -/
private theorem image_component_end {T : Set M} (hT : T ∈ 𝒰) {x : ↥(⋃₀ 𝒰)} (hxT : (x : M) ∈ T)
    {t : ℝ} (ht : t = 1 ∨ t = -1) (hxy : c (x, t) ∈ connectedComponentIn (cutSet c) y) :
    Subtype.val '' connectedComponentIn
        (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y)) ⟨c (x, t), hxy⟩ =
      c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ ({t} : Set ℝ)} := by
  have hS := isCompact_union hfin hinc
  set P := connectedComponentIn (cutSet c) y
  set L := c '' {p : ↥(⋃₀ 𝒰) × ℝ | (p.1 : M) ∈ T ∧ p.2 ∈ ({t} : Set ℝ)} with hL
  have hbd := manifoldBoundary_piece hS hc hy
  obtain ⟨d, hde, himg⟩ := exists_band_torus hfin hd hinc hc hT
  have hLc : IsPreconnected L := by
    rw [hL, ← himg {t}]
    refine IsPreconnected.image ?_ d hde.continuous.continuousOn
    rw [show {p : (Circle × Circle) × ℝ | p.2 ∈ ({t} : Set ℝ)} = univ ×ˢ {t} by ext p; simp]
    exact isPreconnected_univ.prod isPreconnected_singleton
  have hLcut : L ⊆ cutSet c := by
    rintro _ ⟨p, ⟨-, hp : p.2 = t⟩, rfl⟩ ⟨q, hq, he⟩
    rw [hc.injective he, mem_ofPred_eq, hp] at hq
    rcases ht with rfl | rfl <;> simp at hq
  have hmem : c (x, t) ∈ L := ⟨(x, t), ⟨hxT, rfl⟩, rfl⟩
  have hLP : L ⊆ P := by
    have := hLc.subset_connectedComponentIn hmem hLcut
    rwa [← connectedComponentIn_eq hxy] at this
  have hLB : ∀ z ∈ L, z ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} := by
    rintro _ ⟨p, ⟨-, hp : p.2 = t⟩, rfl⟩
    exact ⟨p, by rcases ht with rfl | rfl <;> simp [hp], rfl⟩
  have hz : (⟨c (x, t), hxy⟩ : P) ∈ Canon.manifoldBoundary 3 P :=
    hbd.symm.subset (.inl (hLB _ hmem))
  refine Subset.antisymm ?_ fun z hzL => ?_
  · set rest := c '' {p : ↥(⋃₀ 𝒰) × ℝ |
      ((p.1 : M) ∉ T ∧ (p.2 = 1 ∨ p.2 = -1)) ∨ p.2 = -t} ∪ (𝓡∂ 3).boundary M
    have hband := isClosed_band hS hc
    have hTo := TorusFamily.isOpen_preimage_of_mem hfin hd hinc hT
    have hLcl : IsClosed L := TorusFamily.isClosed_image_of_subset_band hc hband
      (((TorusFamily.isCompact (hinc T hT)).isClosed.preimage
        (continuous_subtype_val.comp continuous_fst)).inter
          (isClosed_singleton.preimage continuous_snd))
      fun p hp => by rcases ht with rfl | rfl <;> simp [show p.2 = _ from hp.2]
    have hrest : IsClosed rest := by
      refine (TorusFamily.isClosed_image_of_subset_band hc hband
        (((hTo.isClosed_compl.preimage continuous_fst).inter
          ((isClosed_eq continuous_snd continuous_const).union
            (isClosed_eq continuous_snd continuous_const))).union
          (isClosed_eq continuous_snd continuous_const)) fun p hp => ?_).union
        (Canon.manifoldBoundary_eq_boundary (n := 3) (M := M) ▸ Canon.isClosed_manifoldBoundary)
      rcases hp with ⟨-, h | h⟩ | h
      · simp [show p.2 = 1 from h]
      · simp [show p.2 = -1 from h]
      · rcases ht with rfl | rfl <;> simp [show p.2 = _ from h]
    have hcover : ∀ w ∈ Canon.manifoldBoundary 3 P, (w : M) ∈ L ∪ rest := fun w hw => by
      rcases hbd.subset hw with ⟨p, hp, he⟩ | hb
      · by_cases hpT : (p.1 : M) ∈ T
        · by_cases hpt : p.2 = t
          · exact .inl ⟨p, ⟨hpT, hpt⟩, he⟩
          · refine .inr (.inl ⟨p, .inr ?_, he⟩)
            rcases ht with rfl | rfl <;> rcases hp with hp | hp <;> simp [hp] at hpt ⊢
        · exact .inr (.inl ⟨p, .inl ⟨hpT, hp⟩, he⟩)
      · exact .inr (.inr hb)
    have hsep : Disjoint L rest := by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, ⟨hpT, hpt : p.2 = t⟩, rfl⟩ (⟨q, hq, he⟩ | hb)
      · rw [hc.injective he] at hq
        rcases hq with ⟨h, -⟩ | h
        · exact h hpT
        · rcases ht with rfl | rfl <;> norm_num [hpt] at h
      · exact notMem_boundary hint p hb
    rintro _ ⟨w, hw, rfl⟩
    refine ((hcover w (connectedComponentIn_subset _ _ hw)).resolve_right fun hwr => ?_)
    obtain ⟨v, -, hv1, hv2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      _ _ (hLcl.preimage continuous_subtype_val) (hrest.preimage continuous_subtype_val)
      (fun v hv => hcover v (connectedComponentIn_subset _ _ hv))
      ⟨⟨c (x, t), hxy⟩, mem_connectedComponentIn hz, hmem⟩ ⟨w, hw, hwr⟩
    exact disjoint_left.1 hsep hv1 hv2
  · refine ⟨⟨z, hLP hzL⟩, ?_, rfl⟩
    have hpre : IsPreconnected (Subtype.val ⁻¹' L : Set P) := by
      rwa [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hLP]
    exact hpre.subset_connectedComponentIn (x := ⟨c (x, t), hxy⟩) hmem
      (fun w hw => hbd.symm.subset (.inl (hLB _ hw))) hzL

include hfin hinc hc hint hy in
/-- The component of the boundary of a piece at a boundary point of the manifold is one of the
manifold. -/
private theorem image_component_boundary {z : ↥(connectedComponentIn (cutSet c) y)}
    (hz : (z : M) ∈ (𝓡∂ 3).boundary M) :
    Subtype.val '' connectedComponentIn
        (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y)) z =
      connectedComponentIn ((𝓡∂ 3).boundary M) z := by
  have hS := isCompact_union hfin hinc
  let P := connectedComponentIn (cutSet c) y
  have hbd := manifoldBoundary_piece hS hc hy
  have hzb : z ∈ Canon.manifoldBoundary 3 P := hbd.symm.subset (.inr hz)
  have hpre := isPreconnected_connectedComponentIn (F := (𝓡∂ 3).boundary M) (x := (z : M))
  have hsub : connectedComponentIn ((𝓡∂ 3).boundary M) z ⊆ P := by
    have h := hpre.subset_connectedComponentIn (mem_connectedComponentIn hz)
      (show _ ⊆ cutSet c from fun w hw ⟨p, _, he⟩ =>
        notMem_boundary hint p (he ▸ connectedComponentIn_subset _ _ hw))
    rwa [← connectedComponentIn_eq z.2] at h
  refine Subset.antisymm ?_ fun w hw => ?_
  · refine (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hzb, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    refine (hbd.subset (connectedComponentIn_subset _ _ hw)).resolve_left fun hwe => ?_
    obtain ⟨v, -, ⟨p, -, hp⟩, hv2⟩ := isPreconnected_closed_iff.1
      isPreconnected_connectedComponentIn _ _
      ((isClosed_ends hS hc).preimage continuous_subtype_val)
      ((Canon.manifoldBoundary_eq_boundary (n := 3) (M := M) ▸
        Canon.isClosed_manifoldBoundary).preimage continuous_subtype_val)
      (fun v hv => hbd.subset (connectedComponentIn_subset _ _ hv))
      ⟨w, hw, hwe⟩ ⟨z, mem_connectedComponentIn hzb, hz⟩
    exact notMem_boundary hint p (hp.symm ▸ hv2)
  · refine ⟨⟨w, hsub hw⟩, ?_, rfl⟩
    have hpre' : IsPreconnected
        (Subtype.val ⁻¹' connectedComponentIn ((𝓡∂ 3).boundary M) z : Set P) := by
      rwa [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hsub]
    exact hpre'.subset_connectedComponentIn (x := z) (mem_connectedComponentIn hz)
      (fun v hv => hbd.symm.subset (.inr (connectedComponentIn_subset _ _ hv))) hw

include hfin hd hinc hc h0 hint hy in
/-- **A product in a piece** between a set and a component of the boundary continues to one
between the set and a torus of the family or a component of the boundary of the manifold. -/
theorem exists_isParallelBy_of_piece {F : Set M}
    (hF : F ⊆ connectedComponentIn (cutSet c) y) {z : ↥(connectedComponentIn (cutSet c) y)}
    (hz : z ∈ Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y))
    {W : Set ↥(connectedComponentIn (cutSet c) y)}
    (hW : IsParallelBy (Subtype.val ⁻¹' F)
      (connectedComponentIn (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y)) z) W) :
    ∃ G W', (G ∈ 𝒰 ∨ ∃ x ∈ (𝓡∂ 3).boundary M, G = connectedComponentIn ((𝓡∂ 3).boundary M) x) ∧
      IsParallelBy F G W' := by
  have hW' := hW.image (f := Subtype.val) IsEmbedding.subtypeVal
  rw [Subtype.image_preimage_coe, inter_eq_right.2 hF] at hW'
  obtain ⟨z, hzP⟩ := z
  rcases (manifoldBoundary_piece (isCompact_union hfin hinc) hc hy).subset hz with
    ⟨⟨x, t⟩, ht, rfl⟩ | hzb
  · obtain ⟨T, hT, hxT⟩ := x.2
    rw [image_component_end hfin hd hinc hc hint hy hT hxT ht hzP] at hW'
    refine ⟨T, _, .inl hT, hW'.trans (isParallelBy_level hfin hd hinc hc h0 hT (t := t) (by
      rcases ht with rfl | rfl <;> norm_num)).symm ?_⟩
    rintro _ ⟨⟨w, -, hwe⟩, p, ⟨hpT, hpI⟩, rfl⟩
    exact ⟨p, ⟨hpT, eq_of_mem_cutSet ht hpI (connectedComponentIn_subset _ _ (hwe ▸ w.2))⟩, rfl⟩
  · rw [image_component_boundary hfin hinc hc hint hy hzb] at hW'
    exact ⟨_, _, .inr ⟨z, hzb, rfl⟩, hW'⟩

include hfin hd hinc hc h0 hint in
/-- **A piece that is a product**: the torus beside it is parallel to another torus or to the
boundary, or both ends of the piece lie beside it. -/
theorem exists_isParallelBy_or_ends_of_product {T : Set M} (hT : T ∈ 𝒰) (x : ↥(⋃₀ 𝒰))
    (hxT : (x : M) ∈ T) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (e : ↥(connectedComponentIn (cutSet c) (c (x, s))) ≃ₜ (Circle × Circle) × I) :
    (∃ G W, ((G ∈ 𝒰 ∧ G ≠ T) ∨
        ∃ x ∈ (𝓡∂ 3).boundary M, G = connectedComponentIn ((𝓡∂ 3).boundary M) x) ∧
      IsParallelBy T G W) ∨
    ∀ z : ↥(connectedComponentIn (cutSet c) (c (x, s))),
      z ∈ Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) (c (x, s))) →
        (z : M) ∈ c '' {p | (p.1 : M) ∈ T ∧ (p.2 = 1 ∨ p.2 = -1)} := by
  have hy : c (x, s) ∈ cutSet c := by
    rintro ⟨q, hq, he⟩
    rw [hc.injective he] at hq
    rcases hs with rfl | rfl <;> simp at hq
  let P := connectedComponentIn (cutSet c) (c (x, s))
  let D : P → Set P := connectedComponentIn (Canon.manifoldBoundary 3 P)
  by_cases hall : ∀ z : P, z ∈ Canon.manifoldBoundary 3 P →
      (z : M) ∈ c '' {p | (p.1 : M) ∈ T ∧ (p.2 = 1 ∨ p.2 = -1)}
  · exact .inr hall
  push Not at hall
  obtain ⟨z, hz, hzT⟩ := hall
  left
  have hbd := manifoldBoundary_piece (isCompact_union hfin hinc) hc hy
  let a : P := ⟨c (x, s), mem_connectedComponentIn hy⟩
  have ha : a ∈ Canon.manifoldBoundary 3 P := hbd.symm.subset (.inl ⟨(x, s), hs, rfl⟩)
  have himga : Subtype.val '' D a = c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ ({s} : Set ℝ)} :=
    image_component_end hfin hd hinc hc hint hy hT hxT hs _
  have hza : z ∉ D a := fun h => by
    obtain ⟨p, ⟨hpT, hps : p.2 = s⟩, hp⟩ := himga.subset (mem_image_of_mem _ h)
    exact hzT ⟨p, ⟨hpT, hps ▸ hs⟩, hp⟩
  have hend : ∀ p : P, p ∈ Canon.manifoldBoundary 3 P ↔ (e p).2 = 0 ∨ (e p).2 = 1 := fun p => by
    rw [← e.injective.mem_set_image, Canon.image_manifoldBoundary]
    exact Canon.mem_manifoldBoundary_torus_prod_interval_iff _
  have hlev : ∀ p ∈ Canon.manifoldBoundary 3 P,
      e ⁻¹' {q | q.2 = (e p).2} ⊆ D p := fun p hp => by
    have hpre : IsPreconnected (e ⁻¹' {q | q.2 = (e p).2}) := by
      rw [← e.image_symm, show {q : (Circle × Circle) × I | q.2 = (e p).2} =
        range fun k => (k, (e p).2) from ext fun q =>
          ⟨fun h => ⟨q.1, Prod.ext rfl h.symm⟩, by rintro ⟨k, rfl⟩; rfl⟩]
      exact (isPreconnected_range (Continuous.prodMk_left _)).image _
        e.symm.continuous.continuousOn
    exact hpre.subset_connectedComponentIn rfl fun q hq => (hend q).2 (by
      rw [show (e q).2 = (e p).2 from hq]; exact (hend p).1 hp)
  have hne : (e a).2 ≠ (e z).2 := fun h => hza (hlev a ha h.symm)
  have hD : ∀ p ∈ Canon.manifoldBoundary 3 P, (p = a ∨ p = z) →
      D p = e ⁻¹' {q | q.2 = (e p).2} := fun p hp hpaz => by
    refine Subset.antisymm (fun q hq => ?_) (hlev p hp)
    by_contra hqp
    have hqp' : (e q).2 ≠ (e p).2 := hqp
    have hq' := connectedComponentIn_subset _ _ hq
    have hother : ∀ r ∈ Canon.manifoldBoundary 3 P, (e r).2 ≠ (e p).2 → r ∈ D q := fun r hr hrp =>
      hlev q hq' (show (e r).2 = (e q).2 from by
        rcases (hend p).1 hp with h | h <;> rcases (hend q).1 hq' with h' | h' <;>
          rcases (hend r).1 hr with h'' | h'' <;> simp_all)
    have hDq : D q = D p := (connectedComponentIn_eq hq).symm
    rcases hpaz with rfl | rfl
    · exact hza (hDq ▸ hother z hz hne.symm)
    · refine hza ?_
      rw [show D a = D p from connectedComponentIn_eq (hDq.subset (hother a ha hne)) |>.symm]
      exact mem_connectedComponentIn hz
  have hprod : IsParallelBy (D a) (D z) univ := by
    have h01 : IsParallelBy (e ⁻¹' {q | q.2 = 0}) (e ⁻¹' {q | q.2 = 1}) univ := by
      refine ⟨e.symm, e.symm.isEmbedding, e.symm.surjective.range_eq, ?_, ?_⟩ <;>
      · ext q
        exact ⟨by rintro ⟨k, rfl⟩; simp, fun h => ⟨(e q).1, by
          rw [e.symm_apply_eq]; exact Prod.ext rfl h.symm⟩⟩
    rw [hD a ha (.inl rfl), hD z hz (.inr rfl)]
    rcases (hend a).1 ha with h | h <;> rcases (hend z).1 hz with h' | h' <;>
      simp only [h, h'] at hne ⊢
    exacts [(hne rfl).elim, h01, h01.symm, (hne rfl).elim]
  have hP := hprod.image (f := Subtype.val) IsEmbedding.subtypeVal
  rw [himga, image_univ, Subtype.range_coe] at hP
  have hT' := (isParallelBy_level hfin hd hinc hc h0 hT (t := s)
    (by rcases hs with rfl | rfl <;> norm_num)).trans hP (by
      rintro _ ⟨⟨p, ⟨hpT, hpI⟩, rfl⟩, hpP⟩
      exact ⟨p, ⟨hpT, eq_of_mem_cutSet hs hpI (connectedComponentIn_subset _ _ hpP)⟩, rfl⟩)
  obtain ⟨z, hzP⟩ := z
  rcases hbd.subset hz with ⟨⟨w, t⟩, ht, rfl⟩ | hzb
  · obtain ⟨R, hR, hwR⟩ := w.2
    rw [image_component_end hfin hd hinc hc hint hy hR hwR ht hzP] at hT'
    have hRT : R ≠ T := fun h => hzT ⟨(w, t), ⟨h ▸ hwR, ht⟩, rfl⟩
    refine ⟨R, _, .inl ⟨hR, hRT⟩, hT'.trans (isParallelBy_level hfin hd hinc hc h0 hR (t := t) (by
      rcases ht with rfl | rfl <;> norm_num)).symm ?_⟩
    rintro _ ⟨hq, p, ⟨hpR, hpI⟩, rfl⟩
    rcases hq with ⟨q, ⟨hqT, -⟩, hqp⟩ | hpP
    · rw [hc.injective hqp] at hqT
      exact absurd hpR (disjoint_left.1 (hd hT hR hRT.symm) hqT)
    · exact ⟨p, ⟨hpR, eq_of_mem_cutSet ht hpI (connectedComponentIn_subset _ _ hpP)⟩, rfl⟩
  · rw [image_component_boundary hfin hinc hc hint hy hzb] at hT'
    exact ⟨_, _, .inr ⟨z, hzb, rfl⟩, hT'⟩

end NormalSurfaces.TorusUniqueness

end
