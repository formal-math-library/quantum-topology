/-
Innermost products; the tori of a smallest decomposition are not parallel.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.ProductLeftOut
import Canon.Manifold3.TorusDecomposition.Proofs.ThickenedTorusPiece

/-!
# The tori of a smallest decomposition are not parallel

In a decomposition with the fewest tori no torus bounds a product with another one or with a
component of the boundary.  Such a product that other tori of the family meet contains them as
inner tori, each of them parallel inside it to the first end, and so a smaller such product; one
that no other torus meets lets the first torus be left out.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_isParallelBy_innermost`.
* `NormalSurfaces.TorusUniqueness.not_isParallelBy_of_minimal`.
-/

open Set Function Topology Manifold3
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

open TorusFamily

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M]
  {𝒯 : Set (Set M)} {T : Set M}

/-- The points of a product off its ends are interior points of the product. -/
theorem mem_interior_thickenedTorus {p : (Circle × Circle) × I} (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) :
    p ∈ Canon.manifoldInterior 3 ((Circle × Circle) × I) :=
  not_not.1 fun hp => by
    rcases manifold_thickenedTorus.1.le hp with e | e
    exacts [h0 e, h1 e]

variable (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
  (hinc : ∀ S ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) S)
  (hcol : ∃ c : ↥(⋃₀ 𝒯) × ℝ → M, IsOpenEmbedding c ∧ ∀ x, c (x, 0) = x)

include hfin hdis hinc hcol

/-- A torus of a collared family that meets a product off its ends is, seen from the product, an
inner torus of it. -/
theorem isInnerTorus_preimage_of_not_disjoint (hT : T ∈ 𝒯)
    {G : Set M} (hG : G ∈ 𝒯 ∨ ∃ x, G = connectedComponentIn ((𝓡∂ 3).boundary M) x)
    {Φ : (Circle × Circle) × I → M} (hΦ : IsEmbedding Φ)
    (hΦ0 : range (fun k => Φ (k, 0)) = T) (hΦ1 : range (fun k => Φ (k, 1)) = G)
    {S : Set M} (hS : S ∈ 𝒯) (hST : S ≠ T) (hSG : S ≠ G) (hSW : ¬ Disjoint S (range Φ)) :
    IsInnerTorus (Φ ⁻¹' S) ∧ S ⊆ range Φ := by
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  obtain ⟨c, hc, hc0⟩ := hcol
  obtain ⟨φ⟩ := nonempty_homeomorph (hinc S hS)
  obtain ⟨j, hj, hjq, -⟩ := exists_isOpenEmbedding_torus hfin hdis hinc hS
    (continuous_subtype_val.comp φ.continuous) (Subtype.val_injective.comp φ.injective)
    (by rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_coe])
  let d : (Circle × Circle) × ℝ → M := fun p => c (j p.1, p.2)
  have hd : IsOpenEmbedding d := hc.comp (hj.prodMap .id)
  have hd0 : ∀ k, d (k, 0) = φ k := fun k => (hc0 _).trans (hjq k)
  have hS0 : range (fun k => d (k, 0)) = S := by
    simp only [hd0]
    exact (φ.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have hint : ∀ p, d p ∈ Canon.manifoldInterior 3 M := fun p =>
    collar_mem_interior hfin hdis hinc hc _
  have hoff : ∀ p, ∀ R ∈ 𝒯, R ≠ S → d p ∉ R := fun p R hR hne hp => by
    obtain ⟨hp0, -⟩ := eq_of_collar_mem hc.injective hc0 (subset_sUnion_of_mem hR hp)
    have hpS : d p ∈ S := hS0.le ⟨p.1, congrArg d (Prod.ext rfl hp0.symm)⟩
    exact disjoint_left.1 (hdis hR hS hne) hp hpS
  have h0 : ∀ k, Φ (k, 0) ∉ range d := fun k ⟨p, hp⟩ =>
    hoff p T hT hST.symm (hp ▸ hΦ0.le ⟨k, rfl⟩)
  have h1 : ∀ k, Φ (k, 1) ∉ range d := fun k ⟨p, hp⟩ => by
    rcases hG with hG | ⟨x, rfl⟩
    · exact hoff p G hG hSG.symm (hp ▸ hΦ1.le ⟨k, rfl⟩)
    · have hb := connectedComponentIn_subset _ _ (hΦ1.le ⟨k, rfl⟩)
      rw [← Canon.manifoldBoundary_eq_boundary] at hb
      exact hb ((hp ▸ hint p : Φ (k, 1) ∈ Canon.manifoldInterior 3 M))
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hin : range d ⊆ range Φ :=
    (subset_or_disjoint_of_isPreconnected hΦ hM (isPreconnected_range hd.continuous) h0
      h1).resolve_right fun hdis => hSW (hdis.mono_left (hS0 ▸ range_comp_subset_range _ d))
  let e : (Circle × Circle) × ℝ → (Circle × Circle) × I := fun p =>
    hΦ.toHomeomorph.symm ⟨d p, hin (mem_range_self p)⟩
  have he : ∀ p, Φ (e p) = d p := fun p =>
    congrArg Subtype.val (hΦ.toHomeomorph.apply_symm_apply ⟨d p, hin (mem_range_self p)⟩)
  have hec : Continuous e := hΦ.toHomeomorph.symm.continuous.comp
    (hd.continuous.subtype_mk _)
  have heo : IsOpenEmbedding e := by
    refine ⟨IsEmbedding.of_comp hec hΦ.continuous ?_, ?_⟩
    · rw [show Φ ∘ e = d from funext he]
      exact hd.isEmbedding
    · rw [show range e = Φ ⁻¹' range d from Subset.antisymm
        (range_subset_iff.2 fun p => ⟨p, (he p).symm⟩)
        fun q ⟨p, hp⟩ => ⟨p, hΦ.injective ((he p).trans hp)⟩]
      exact hd.isOpen_range.preimage hΦ.continuous
  have heS : range (fun k => e (k, 0)) = Φ ⁻¹' S := by
    refine Subset.antisymm (range_subset_iff.2 fun k => ?_) fun q hq => ?_
    · rw [mem_preimage, he]
      exact hS0.le ⟨k, rfl⟩
    · obtain ⟨k, hk⟩ := hS0.ge hq
      exact ⟨k, hΦ.injective ((he _).trans hk)⟩
  have hSsub : S ⊆ range Φ := fun y hy => by
    obtain ⟨k, rfl⟩ := hS0.ge hy
    exact hin (mem_range_self _)
  refine ⟨⟨⟨e, heo, range_subset_iff.2 fun p => ?_, heS⟩, ?_⟩, hSsub⟩
  · refine mem_interior_thickenedTorus (fun e0 => ?_) fun e1 => ?_
    · exact h0 (e p).1 ⟨p, by rw [← he, ← e0]⟩
    · exact h1 (e p).1 ⟨p, by rw [← he, ← e1]⟩
  · refine Canon.IsPi1Injective.of_image hΦ ?_
    rw [image_preimage_eq_inter_range, inter_eq_left.2 hSsub]
    exact TorusFamily.isPi1Injective (hinc S hS)

/-- **An innermost product**: if a member of a finite collared family of disjoint incompressible
tori bounds a product with another one or with a component of the boundary, then inside that
product it bounds one which no other member meets. -/
theorem exists_isParallelBy_innermost {G W : Set M} (hT : T ∈ 𝒯)
    (hG : (G ∈ 𝒯 ∧ G ≠ T) ∨ ∃ x ∈ (𝓡∂ 3).boundary M,
      G = connectedComponentIn ((𝓡∂ 3).boundary M) x)
    (hW : IsParallelBy T G W) :
    ∃ G' W', ((G' ∈ 𝒯 ∧ G' ≠ T) ∨ ∃ x ∈ (𝓡∂ 3).boundary M,
        G' = connectedComponentIn ((𝓡∂ 3).boundary M) x) ∧
      IsParallelBy T G' W' ∧ W' ⊆ W ∧ ∀ S ∈ 𝒯, S ≠ T → S ≠ G' → Disjoint S W' := by
  induction hn : {S ∈ 𝒯 | S ≠ T ∧ S ≠ G ∧ ¬ Disjoint S W}.ncard using Nat.strong_induction_on
    generalizing G W with
  | _ n ih =>
  have hG' : G ∈ 𝒯 ∨ ∃ x, G = connectedComponentIn ((𝓡∂ 3).boundary M) x :=
    hG.imp And.left fun ⟨x, _, e⟩ => ⟨x, e⟩
  by_cases hsome : ∃ S ∈ 𝒯, S ≠ T ∧ S ≠ G ∧ ¬ Disjoint S W
  swap
  · push Not at hsome
    exact ⟨G, W, hG, hW, subset_rfl, hsome⟩
  obtain ⟨S, hS, hST, hSG, hSW⟩ := hsome
  obtain ⟨Φ, hΦ, rfl, hΦ0, hΦ1⟩ := hW
  obtain ⟨hF, hSsub⟩ :=
    isInnerTorus_preimage_of_not_disjoint hfin hdis hinc hcol hT hG' hΦ hΦ0 hΦ1 hS hST hSG hSW
  obtain ⟨_, Ψ, hΨ, rfl, hΨ0, hΨ1⟩ := exists_isParallelBy_end hF (a := 0) (.inl rfl)
  let flip₁ : (Circle × Circle) × I ≃ₜ (Circle × Circle) × I :=
    (Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph
  -- the part between the inner torus and the first end
  have hpar : IsParallelBy T S (Φ '' range Ψ) := by
    refine ⟨Φ ∘ Ψ ∘ flip₁, hΦ.comp (hΨ.comp flip₁.isEmbedding), ?_, ?_, ?_⟩
    · rw [← comp_assoc, flip₁.surjective.range_comp, range_comp]
    · rw [show (fun k => (Φ ∘ Ψ ∘ flip₁) (k, 0)) = Φ ∘ fun k => Ψ (k, 1) by
        ext k; simp [flip₁], range_comp, hΨ1, ← range_comp]
      exact hΦ0
    · rw [show (fun k => (Φ ∘ Ψ ∘ flip₁) (k, 1)) = Φ ∘ fun k => Ψ (k, 0) by
        ext k; simp [flip₁], range_comp, hΨ0, image_preimage_eq_inter_range,
        inter_eq_left.2 hSsub]
  have hlev : ∀ q ∈ range Ψ, q.2 ≠ 1 := by
    rintro _ ⟨⟨k, t⟩, rfl⟩ e
    rcases eq_or_ne t 0 with rfl | ht0
    · have hmem : Φ (Ψ (k, 0)) ∈ S := hΨ0.le ⟨k, rfl⟩
      rw [show Ψ (k, 0) = ((Ψ (k, 0)).1, 1) from Prod.ext rfl e] at hmem
      have hg : Φ ((Ψ (k, 0)).1, 1) ∈ G := hΦ1.le ⟨_, rfl⟩
      rcases hG with ⟨hG, -⟩ | ⟨x, -, rfl⟩
      · exact disjoint_left.1 (hdis hS hG hSG) hmem hg
      · obtain ⟨c, hc, hc0⟩ := hcol
        have hb := connectedComponentIn_subset _ _ hg
        rw [← Canon.manifoldBoundary_eq_boundary] at hb
        have hi := collar_mem_interior hfin hdis hinc hc
          (⟨_, subset_sUnion_of_mem hS hmem⟩, (0 : ℝ))
        rw [hc0] at hi
        exact hb hi
    rcases eq_or_ne t 1 with rfl | ht1
    · obtain ⟨k', hk'⟩ := hΨ1.le ⟨k, rfl⟩
      exact zero_ne_one ((congrArg Prod.snd hk').trans e)
    · exact manifold_thickenedTorus.1.ge (.inr e)
        ((isOpen_product_off_ends hΨ manifold_thickenedTorus.2.1.1).2
          ⟨(k, t), ⟨ht0, ht1⟩, rfl⟩)
  have hsub : {S' ∈ 𝒯 | S' ≠ T ∧ S' ≠ S ∧ ¬ Disjoint S' (Φ '' range Ψ)} ⊆
      {S' ∈ 𝒯 | S' ≠ T ∧ S' ≠ G ∧ ¬ Disjoint S' (range Φ)} \ {S} := fun S' ⟨hS', h1, h2, h3⟩ => by
    refine ⟨⟨hS', h1, fun e => h3 (disjoint_left.2 ?_),
      fun hd => h3 (hd.mono_right (image_subset_range _ _))⟩, h2⟩
    rintro _ hy ⟨q, hq, rfl⟩
    obtain ⟨k, hk⟩ := hΦ1.ge (e ▸ hy)
    exact hlev q hq (by rw [← hΦ.injective hk])
  obtain ⟨G'', W'', h1, h2, h3, h4⟩ := ih _ (hn ▸
    (ncard_le_ncard hsub (hfin.subset fun _ hx => hx.1.1)).trans_lt
      (ncard_sdiff_singleton_lt_of_mem ⟨hS, hST, hSG, hSW⟩
        (hfin.subset fun _ hx => hx.1))) (.inl ⟨hS, hST⟩) hpar rfl
  exact ⟨G'', W'', h1, h2, h3.trans (image_subset_range _ _), h4⟩

omit hfin hdis hinc hcol in
/-- **The tori of a minimal decomposition are not parallel**: none of them bounds a product with
another one or with a component of the boundary. -/
theorem not_isParallelBy_of_minimal [CompactSpace M] (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    {G W : Set M} (hT : T ∈ 𝒯)
    (hG : (G ∈ 𝒯 ∧ G ≠ T) ∨ ∃ x ∈ (𝓡∂ 3).boundary M,
      G = connectedComponentIn ((𝓡∂ 3).boundary M) x) :
    ¬ IsParallelBy T G W := fun hW => by
  obtain ⟨c, hc, h0, -⟩ := exists_closed_band h
  obtain ⟨G', W', hG', hW', -, hno⟩ := exists_isParallelBy_innermost (TorusFamily.finite h)
    (pairwiseDisjoint h) (fun _ => isIncompressibleTorus_of_mem h) ⟨c, hc, h0⟩ hT hG hW
  exact hleast _ (sdiff_singleton_ssubset.2 hT) (isTorusDecomposition_sdiff_of_isParallelBy h hT
    (hG'.imp And.left fun ⟨x, _, e⟩ => ⟨x, e⟩) hW' hno)

end NormalSurfaces.TorusUniqueness
