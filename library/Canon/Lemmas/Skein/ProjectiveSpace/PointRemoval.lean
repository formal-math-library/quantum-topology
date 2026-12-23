/-
Removing a point from projective space does not change the Kauffman bracket skein module.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.PointRemovalIsotopy
import Canon.Lemmas.Skein.ProjectiveSpace.S2
import Canon.Lemmas.Skein.OpensSpectator
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.FramedLinkOpens

/-!
# The skein module of an open subset into which compact sets can be pushed

Let `U` be an open subset of a Hausdorff oriented 3-manifold `M`.  The pictures defining the
relations of the Kauffman bracket skein module (a skein triple, a union with a trivial framed
knot) live in a compact proper subset of `M`: the links together with a compressed coordinate
ball.  If every compact proper subset is carried into `U` by a diffeomorphism of `M` isotopic
to the identity, every framed link of `M` is isotopic to a framed link of `U`, and every picture
of `M` is, up to isotopy of its links, a picture of `U`.  If moreover framed links of `U` which
are isotopic in `M` are isotopic in `U`, the inclusion induces a bijection of skein modules.

For real projective three-space and the complement of a point, the diffeomorphisms are given by
the homogeneity of projective space (`Skein.RP3.exists_isotopy_apply_eq`): a point outside the
compact set is moved to the removed point; and isotopies of framed links can be pushed off a
point (`Skein.RP3.isotopicB_of_isotopicB_map_val`).

## Main results

* `Skein.IsSkeinTriple.exists_isCompact_forall_opens`,
  `Skein.IsTrivialUnion.exists_isCompact_forall_opens`: the pictures of the skein relations live
  in a compact proper subset, and are pictures of every open subset containing it.
* `Skein.exists_opens_map_of_family`: the last map of an isotopy of `M`, as a map between open
  subsets.
* `Skein.SkeinModule.bijective_map_subtype_val_of_family`: the inclusion of an open subset into
  which compact proper subsets can be pushed induces a bijection of skein modules.
* `Skein.RP3.bijective_map_val_punctured`: removing a point does not change the skein module of
  projective space.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **A skein triple lives in a compact proper subset.**  For a skein triple of a Hausdorff
3-manifold there is a compact set, not the whole manifold, such that the three links are the
images of the links of a skein triple of every open subset containing it. -/
theorem IsSkeinTriple.exists_isCompact_forall_opens [T2Space M] [CompleteSpace E]
    (hE : Module.finrank ℝ E = 3) {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    ∃ C : Set M, IsCompact C ∧ C ≠ univ ∧ ∀ U : TopologicalSpace.Opens M, C ⊆ U →
      ∃ Kp K0 Ki : FramedLink I U, IsSkeinTriple (o.restrictOpens U) Kp K0 Ki ∧
        Subtype.val '' (Kp : Set U) = (Lp : Set M) ∧ Subtype.val '' (K0 : Set U) = (L0 : Set M) ∧
        Subtype.val '' (Ki : Set U) = (Li : Set M) := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hover, hunder⟩, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c, Q, -, -, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  obtain ⟨hDc₂, hDi₂⟩ := FramedLink.isClosed_union_interior_union hE L0 Li
  have hDc : IsClosed ((Lp : Set M) ∪ ((L0 : Set M) ∪ Li)) := Lp.isClosed_coe.union hDc₂
  have hDi : interior ((Lp : Set M) ∪ ((L0 : Set M) ∪ Li)) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty Lp.isClosed_coe hDi₂,
      FramedLink.interior_coe hE Lp]
  refine ⟨φ '' Q ∪ ((Lp : Set M) ∪ ((L0 : Set M) ∪ Li)), (hQ.image hφ.1.continuous).union
    (Lp.isCompact_coe.union (L0.isCompact_coe.union Li.isCompact_coe)), hQD _ hDc hDi,
    fun U hU => ?_⟩
  have hBQ : standardBall ⊆ Q := fun x hx => hcid x hx ▸ hcQ x
  obtain ⟨φ', hφ', hφeq⟩ := hφ.exists_opens (U := U) fun y hy => hU (Or.inl (image_mono hBQ hy))
  obtain ⟨b', hb', hbeq⟩ := hb.exists_opens (U := U) fun i s t ht =>
    hU (Or.inr (Or.inl (hLb ▸ ⟨i, s, t, ht, rfl⟩)))
  obtain ⟨K0, hK0⟩ := L0.exists_opens (U := U) fun y hy => hU (Or.inr (Or.inr (Or.inl hy)))
  obtain ⟨Ki, hKi⟩ := Li.exists_opens (U := U) fun y hy => hU (Or.inr (Or.inr (Or.inr hy)))
  obtain ⟨Kp, hKpb⟩ : ∃ Kp : FramedLink I U, (Kp : Set U) = bandSet b' :=
    ⟨⟨bandSet b', n, b', hb', rfl⟩, rfl⟩
  have hKp : Subtype.val '' (Kp : Set U) = (Lp : Set M) := by
    rw [hKpb]
    exact (image_val_bandSet hbeq).trans hLb.symm
  have hinj := Set.image_injective.2 (Subtype.val_injective (p := fun x : M => x ∈ U))
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ standardBall →
      Subtype.val '' (φ' '' S) = φ '' S := fun S hS => image_val_image_of_eqOn hφeq hS
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ p ∈ standardBall) →
      IsCrossStrip b φ σ → IsCrossStrip b' φ' σ := by
    rintro σ hσ ⟨i, t₀, c, e, hc, he, h⟩
    refine ⟨i, t₀, c, e, hc, he, fun t ht s hs => Subtype.ext ?_⟩
    have hes : |e * s| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.2 hs
    rw [hbeq i _ _ hes, h t ht s hs, hφeq _ (hσ (t, s) ⟨ht, hs⟩)]
  refine ⟨Kp, K0, Ki, ⟨φ', hφ', ⟨n, b', hb', hKpb,
    hstrip _ (fun p hp => overStrip_mem_standardBall hp) hover,
    hstrip _ (fun p hp => underStrip_mem_standardBall hp) hunder⟩, ?_, ?_, ?_, ?_, ?_⟩,
    hKp, hK0, hKi⟩
  · apply hinj
    rw [image_inter Subtype.val_injective, himg _ subset_rfl, himg _ inter_subset_right, hKp]
    exact h1
  · apply hinj
    rw [image_inter Subtype.val_injective, himg _ subset_rfl, himg _ inter_subset_right, hK0]
    exact h2
  · apply hinj
    rw [image_inter Subtype.val_injective, himg _ subset_rfl, himg _ inter_subset_right, hKi]
    exact h3
  · apply hinj
    rw [image_sdiff Subtype.val_injective, image_sdiff Subtype.val_injective,
      himg _ subset_rfl, hKp, hK0]
    exact h4
  · apply hinj
    rw [image_sdiff Subtype.val_injective, image_sdiff Subtype.val_injective,
      himg _ subset_rfl, hKp, hKi]
    exact h5

/-- **A union with a trivial framed knot lives in a compact proper subset.**  For a framed link
of a Hausdorff 3-manifold and its union with a trivial framed knot there is a compact set, not
the whole manifold, such that the two links are the images of such a pair of links of every open
subset containing it. -/
theorem IsTrivialUnion.exists_isCompact_forall_opens [T2Space M] [CompleteSpace E]
    (hE : Module.finrank ℝ E = 3) {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    ∃ C : Set M, IsCompact C ∧ C ≠ univ ∧ ∀ U : TopologicalSpace.Opens M, C ⊆ U →
      ∃ K K' : FramedLink I U, IsTrivialUnion (o.restrictOpens U) K K' ∧
        Subtype.val '' (K : Set U) = (L : Set M) ∧ Subtype.val '' (K' : Set U) = (L' : Set M) := by
  obtain ⟨φ, hφ, hd, e⟩ := h
  obtain ⟨c, Q, -, -, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  obtain ⟨hDc, hDi⟩ := FramedLink.isClosed_union_interior_union hE L L'
  refine ⟨φ '' Q ∪ ((L : Set M) ∪ L'), (hQ.image hφ.1.continuous).union
    (L.isCompact_coe.union L'.isCompact_coe), hQD _ hDc hDi, fun U hU => ?_⟩
  have hBQ : standardBall ⊆ Q := fun x hx => hcid x hx ▸ hcQ x
  obtain ⟨φ', hφ', hφeq⟩ := hφ.exists_opens (U := U) fun y hy => hU (Or.inl (image_mono hBQ hy))
  obtain ⟨K, hK⟩ := L.exists_opens (U := U) fun y hy => hU (Or.inr (Or.inl hy))
  obtain ⟨K', hK'⟩ := L'.exists_opens (U := U) fun y hy => hU (Or.inr (Or.inr hy))
  have hinj := Set.image_injective.2 (Subtype.val_injective (p := fun x : M => x ∈ U))
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ standardBall →
      Subtype.val '' (φ' '' S) = φ '' S := fun S hS => image_val_image_of_eqOn hφeq hS
  refine ⟨K, K', ⟨φ', hφ', ?_, ?_⟩, hK, hK'⟩
  · rw [← himg _ subset_rfl, ← hK] at hd
    exact (disjoint_image_iff Subtype.val_injective).1 hd
  · apply hinj
    rw [image_union, himg _ standardAnnulus_subset_standardBall, hK, hK']
    exact e

/-- **Pushing into an open subset.**  Let `G u` be a smooth family of injective
orientation-preserving maps of `M` to itself which starts at the identity, and `U` an open
subset of `M`.  The last map `G 1` restricts to a smooth injective orientation-preserving map
from the open subset `V` of the points which it sends into `U` to the manifold `U`, and every
framed link of `V` is isotopic in `M` to its image under this map. -/
theorem exists_opens_map_of_family [T2Space M] (U : TopologicalSpace.Opens M) {C : Set M}
    {G : ℝ → M → M}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => G p.1 p.2)
    (hinj : ∀ u, Injective (G u)) (ho : ∀ u, o.Preserves o (G u)) (h0 : G 0 = id)
    (hC : G 1 '' C ⊆ U) :
    ∃ (V : TopologicalSpace.Opens M) (g : V → U), C ⊆ V ∧ ContMDiff I I ∞ g ∧ Injective g ∧
      (o.restrictOpens V).Preserves (o.restrictOpens U) g ∧
      ∀ K : FramedLink I V, (K.map Subtype.val : FramedLink I M).IsotopicB
        ((K.map g : FramedLink I U).map Subtype.val) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hGu : ∀ u, ContMDiff I I ∞ (G u) := fun u =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  let V : TopologicalSpace.Opens M :=
    ⟨G 1 ⁻¹' (U : Set M), U.isOpen.preimage (hGu 1).continuous⟩
  let g : V → U := fun v => ⟨G 1 v, v.2⟩
  have hg : ContMDiff I I ∞ g :=
    (ContMDiff.subtypeVal_comp_iff U g).1 ((hGu 1).comp contMDiff_subtype_val)
  have hginj : Injective g := fun v w h => Subtype.ext (hinj 1 (congrArg Subtype.val h))
  have hgo : (o.restrictOpens V).Preserves (o.restrictOpens U) g :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := G 1) (fun _ => rfl)
      (fun v => (hg v).mdifferentiableAt (by simp))
      (fun x _ => (hGu 1 x).mdifferentiableAt (by simp)) (fun x _ => ho 1 x)
  refine ⟨V, g, fun x hx => hC ⟨x, hx, rfl⟩, hg, hginj, hgo, fun K => ?_⟩
  obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I M).exists_bands
  have hce : (∅ : Set M) = bandSet c := hce
  refine FramedLink.BandIsotopic.isotopic (FramedLink.bandIsotopic_of_family_union hG
    (fun u _ => hinj u) (fun u _ => ho u) hc (fun u _ => by rw [← hce]; exact disjoint_empty _)
    (K.map Subtype.val) ?_ ?_)
  · rw [h0, image_id, ← hce, union_empty]
  · rw [FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves U), FramedLink.coe_map hg hginj hgo,
      FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves V), ← hce, union_empty, image_image, image_image]

namespace SkeinModule

/-- **An open subset into which compact sets can be pushed has the same skein module.**  Let
`U` be an open subset of a Hausdorff oriented 3-manifold `M`.  Suppose that every compact
proper subset of `M` is carried into `U` by the last map of a smooth family of injective
orientation-preserving maps of `M` starting at the identity, and that framed links of `U` which
are isotopic in `M` are isotopic in `U`.  Then the inclusion of `U` induces a bijection of
Kauffman bracket skein modules. -/
theorem bijective_map_subtype_val_of_family [T2Space M] [CompleteSpace E]
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) (U : TopologicalSpace.Opens M)
    (hmove : ∀ C : Set M, IsCompact C → C ≠ univ → ∃ G : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => G p.1 p.2) ∧ (∀ u, Injective (G u)) ∧
        (∀ u, o.Preserves o (G u)) ∧ G 0 = id ∧ G 1 '' C ⊆ U)
    (hiso : ∀ K₀ K₁ : FramedLink I U,
      (K₀.map Subtype.val : FramedLink I M).IsotopicB (K₁.map Subtype.val) → K₀.IsotopicB K₁) :
    Bijective (map (o.restrictOpens U) o R A (Subtype.val : U → M)) := by
  have hj : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hjinj : Injective (Subtype.val : U → M) := Subtype.val_injective
  have ho := o.restrictOpens_preserves U
  -- every compact proper subset is pushed into `U`
  have hpush : ∀ C : Set M, IsCompact C → C ≠ univ →
      ∃ (V : TopologicalSpace.Opens M) (g : V → U), C ⊆ V ∧ ContMDiff I I ∞ g ∧ Injective g ∧
        (o.restrictOpens V).Preserves (o.restrictOpens U) g ∧
        ∀ K : FramedLink I V, (K.map Subtype.val : FramedLink I M).IsotopicB
          ((K.map g : FramedLink I U).map Subtype.val) := by
    intro C hC hCne
    obtain ⟨G, hG, hinj, hGo, h0, hGC⟩ := hmove C hC hCne
    exact exists_opens_map_of_family U hG hinj hGo h0 hGC
  -- a framed link of `M` inside an open subset is the image of a framed link of the subset
  have hmapval : ∀ (V : TopologicalSpace.Opens M) (K : FramedLink I V) (L : FramedLink I M),
      Subtype.val '' (K : Set V) = (L : Set M) → (K.map Subtype.val : FramedLink I M) = L :=
    fun V K L h => FramedLink.ext ((FramedLink.coe_map contMDiff_subtype_val
      Subtype.val_injective (o.restrictOpens_preserves V) K).trans h)
  -- every framed link of `M` is isotopic to the image of a framed link of `U`
  have hlink : ∀ L : FramedLink I M, ∃ K : FramedLink I U, L.IsotopicB (K.map Subtype.val) := by
    intro L
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
    · refine ⟨∅, ?_⟩
      have hL : L = ∅ := FramedLink.ext (Set.eq_empty_of_isEmpty _)
      rw [FramedLink.map_empty, hL]
      exact Relation.EqvGen.refl _
    · have hne : (L : Set M) ≠ univ := by
        intro h
        have h1 := FramedLink.interior_coe hE L
        rw [h, interior_univ] at h1
        exact (h1 ▸ mem_univ x : x ∈ (∅ : Set M))
      obtain ⟨V, g, hCV, hg, hginj, hgo, hgiso⟩ := hpush L L.isCompact_coe hne
      obtain ⟨K, hK⟩ := L.exists_opens hCV
      exact ⟨K.map g, hmapval V K L hK ▸ hgiso K⟩
  choose κ hκ using hlink
  -- the class of any link of `U` whose image is isotopic to `L`
  have key : ∀ (L : FramedLink I M) (K : FramedLink I U), L.IsotopicB (K.map Subtype.val) →
      mk (o.restrictOpens U) R A (κ L) = mk (o.restrictOpens U) R A K := fun L K h =>
    mk_eq_of_isotopic _ _ _
      (hiso _ _ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hκ L)) h))
  -- the inverse map
  let f : SkeinModule o R A →ₗ[R] SkeinModule (o.restrictOpens U) R A :=
    lift o R A (fun L => mk (o.restrictOpens U) R A (κ L))
      (fun L L' h => key L (κ L') (Relation.EqvGen.trans _ _ _ h (hκ L')))
      (fun Lp L0 Li h => by
        obtain ⟨C, hC, hCne, hCU⟩ := h.exists_isCompact_forall_opens hE
        obtain ⟨V, g, hCV, hg, hginj, hgo, hgiso⟩ := hpush C hC hCne
        obtain ⟨Kp, K0, Ki, hT, hp, h0, hi⟩ := hCU V hCV
        rw [key Lp (Kp.map g) (hmapval V Kp Lp hp ▸ hgiso Kp),
          key L0 (K0.map g) (hmapval V K0 L0 h0 ▸ hgiso K0),
          key Li (Ki.map g) (hmapval V Ki Li hi ▸ hgiso Ki)]
        exact mk_image_skeinTriple hg hginj hgo Kp K0 Ki hT _ _ _
          (FramedLink.coe_map hg hginj hgo Kp) (FramedLink.coe_map hg hginj hgo K0)
          (FramedLink.coe_map hg hginj hgo Ki))
      (fun L L' h => by
        obtain ⟨C, hC, hCne, hCU⟩ := h.exists_isCompact_forall_opens hE
        obtain ⟨V, g, hCV, hg, hginj, hgo, hgiso⟩ := hpush C hC hCne
        obtain ⟨K, K', hT, hK, hK'⟩ := hCU V hCV
        rw [key L' (K'.map g) (hmapval V K' L' hK' ▸ hgiso K'),
          key L (K.map g) (hmapval V K L hK ▸ hgiso K)]
        exact mk_image_trivialUnion hg hginj hgo K K' hT _ _
          (FramedLink.coe_map hg hginj hgo K) (FramedLink.coe_map hg hginj hgo K'))
  have hf : ∀ L : FramedLink I M, f (mk o R A L) = mk (o.restrictOpens U) R A (κ L) :=
    fun L => lift_mk _ _ _ _ _ _ _ L
  have hleft : f.comp (map (o.restrictOpens U) o R A Subtype.val) = LinearMap.id :=
    hom_ext _ _ _ fun K => by
      rw [LinearMap.comp_apply, map_mk hj hjinj ho, hf,
        key (K.map Subtype.val) K (Relation.EqvGen.refl _)]
      rfl
  have hright : (map (o.restrictOpens U) o R A Subtype.val).comp f = LinearMap.id :=
    hom_ext _ _ _ fun L => by
      rw [LinearMap.comp_apply, hf, map_mk hj hjinj ho, ← mk_eq_of_isotopic _ _ _ (hκ L)]
      rfl
  exact ⟨fun x y hxy => by
      have h1 := congrArg f hxy
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hleft] at h1,
    fun y => ⟨f y, by rw [← LinearMap.comp_apply, hright]; rfl⟩⟩

end SkeinModule

namespace RP3

/-- **Removing a point does not change the skein module of projective space**: the inclusion of
the complement of the point `[0, 0, 0, 1]` induces a bijection of Kauffman bracket skein modules,
for each orientation. -/
theorem bijective_map_val_punctured (o : Manifold.Orientation (𝓡 3) Space) (R : Type*)
    [CommRing R] (A : Rˣ) :
    Bijective (SkeinModule.map (o.restrictOpens punctured) o R A
      (Subtype.val : punctured → Space)) := by
  refine SkeinModule.bijective_map_subtype_val_of_family finrank_euclideanSpace_fin o R A
    punctured (fun C _ hC => ?_) isotopicB_of_isotopicB_map_val
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem C).1 hC
  obtain ⟨G, hG, hbij, hGo, h0, h1⟩ := exists_isotopy_apply_eq x basePoint
  refine ⟨G, hG, fun u => (hbij u).injective, hGo o, h0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ h
  have h' : G 1 y = basePoint := h
  exact hx ((hbij 1).injective (h'.trans h1.symm) ▸ hy)

end RP3

end Skein
