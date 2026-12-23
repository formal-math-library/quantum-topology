/-
Tori of a chamber that are parallel to the boundary in a larger manifold.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.TopBandFamily
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# Parallel tori in a chamber

Let a compact 3-manifold `X` lie in a 3-manifold `D` with a connected rest of the interior whose
closure meets two components of the boundary of `D`, as a copy in the colour cover does.  Cut both
along tori of `X`.  A torus in a piece of `X` that is parallel in the piece of `D` to a component
of its boundary is parallel in the piece of `X`: the product region cannot hold the rest of `D`,
so it lies in `X`.

## Main results

* `Manifold3.GeometricDecompositionExistence.mapsTo_piece_map`
* `Manifold3.GeometricDecompositionExistence.exists_isParallelBy_of_map`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open NormalSurfaces (TorusFamily.isOpen_product_off_ends
  TorusFamily.subset_or_disjoint_of_isPreconnected TorusFamily.range_mem_nhds_boundary_end)
open NormalSurfaces.TorusUniqueness (TopBandFamily IsParallelBy connectedComponentIn_eq_of_isClopen)

namespace Manifold3.GeometricDecompositionExistence

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D]

/-- An embedding of one 3-manifold in another carries interior points to interior points. -/
theorem mem_manifoldInterior_map (hD : Canon.IsTopologicalManifoldWithBoundary 3 D) {j : X → D}
    (hj : IsEmbedding j) {x : X} (hx : x ∈ Canon.manifoldInterior 3 X) :
    j x ∈ Canon.manifoldInterior 3 D := by
  obtain ⟨e, he⟩ := hx
  exact (Canon.isOpen_image_and_subset_manifoldInterior hD e.open_target
    (f := j ∘ e.symm) (hj.continuous.comp_continuousOn e.continuousOn_symm)
    (hj.injective.comp_injOn e.symm.injOn)).2
    ⟨e x, e.map_source he, congrArg j (e.left_inv he)⟩

variable {hD : Canon.IsTopologicalManifoldWithBoundary 3 D} {j : C(X, D)} {hj : IsEmbedding j}
  {hji : ∀ x, Injective (FundamentalGroup.map j x)} (S : TopBandFamily X)

/-- A point is in the cut manifold exactly when its image is in that of the image family. -/
theorem map_mem_cut_iff {x : X} : j x ∈ (S.map hD j hj hji).cut ↔ x ∈ S.cut := by
  simp only [TopBandFamily.cut, mem_compl_iff, mem_iUnion]
  refine not_congr ⟨fun ⟨i, p, hp, hpx⟩ => ⟨i, p, hp, hj.injective hpx⟩, ?_⟩
  rintro ⟨i, p, hp, rfl⟩
  exact ⟨i, p, hp, rfl⟩

/-- A point is on the ends exactly when its image is on those of the image family. -/
theorem map_mem_ends_iff {x : X} : j x ∈ (S.map hD j hj hji).ends ↔ x ∈ S.ends := by
  simp only [TopBandFamily.ends, mem_iUnion]
  refine ⟨fun ⟨i, p, hp, hpx⟩ => ⟨i, p, hp, hj.injective hpx⟩, ?_⟩
  rintro ⟨i, p, hp, rfl⟩
  exact ⟨i, p, hp, rfl⟩

/-- A piece goes into the piece of the image point. -/
theorem mapsTo_piece_map {y : X} (hy : y ∈ S.cut) :
    MapsTo j (S.piece y) ((S.map hD j hj hji).piece (j y)) := fun x hx =>
  ((S.isPreconnected_piece y).image j j.continuous.continuousOn).subset_connectedComponentIn
    ⟨y, S.mem_piece hy, rfl⟩
    (image_subset_iff.2 fun _ hz => (map_mem_cut_iff S).2 (S.piece_subset y hz))
    ⟨x, hx, rfl⟩

variable [T2Space X] [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [CompactSpace X] [T2Space D] [SecondCountableTopology D]
  [ChartedSpace (EuclideanHalfSpace 3) D]

/-- **A parallelism in a chamber.** A torus of a piece of `X` that is parallel in the piece of
`D` to a component of its boundary is parallel in the piece of `X`. -/
theorem exists_isParallelBy_of_map
    (hC : IsPreconnected ((range j)ᶜ ∩ Canon.manifoldInterior 3 D)) {a b : D}
    (ha : a ∈ closure ((range j)ᶜ ∩ Canon.manifoldInterior 3 D))
    (hb : b ∈ closure ((range j)ᶜ ∩ Canon.manifoldInterior 3 D))
    (haB : a ∈ Canon.manifoldBoundary 3 D) (hbB : b ∈ Canon.manifoldBoundary 3 D)
    (hab : b ∉ connectedComponentIn (Canon.manifoldBoundary 3 D) a)
    {y : X} (hy : y ∈ S.cut) {F : Set ↥(S.piece y)}
    (hF : F ⊆ Canon.manifoldInterior 3 ↥(S.piece y))
    {z : ↥((S.map hD j hj hji).piece (j y))}
    {W : Set ↥((S.map hD j hj hji).piece (j y))}
    (hW : IsParallelBy ((mapsTo_piece_map S hy).restrict j _ _ '' F)
      (connectedComponentIn (Canon.manifoldBoundary 3 ↥((S.map hD j hj hji).piece (j y))) z) W) :
    ∃ x ∈ Canon.manifoldBoundary 3 ↥(S.piece y), ∃ W',
      IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 ↥(S.piece y)) x) W' := by
  set T := S.map hD j hj hji
  set C := (range j)ᶜ ∩ Canon.manifoldInterior 3 D
  have hjy : j y ∈ T.cut := (map_mem_cut_iff S).2 hy
  have hbP := T.manifoldBoundary_piece hjy
  have hP := T.isTopologicalManifoldWithBoundary_piece hjy
  have hY := S.isTopologicalManifoldWithBoundary_piece hy
  have hbY := S.manifoldBoundary_piece hy
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1⟩ := hW
  set ι := (mapsTo_piece_map (hD := hD) (j := j) (hj := hj) (hji := hji) S hy).restrict j _ _
  have hιv : ∀ w, (ι w : D) = j w := fun _ => rfl
  have hιi : Injective ι := fun u v h => Subtype.ext (hj.injective (congrArg Subtype.val h))
  have h0 : ∀ k, ∃ f ∈ F, ι f = Φ (k, 0) := fun k => hΦ0.le ⟨k, rfl⟩
  -- the first end is interior
  have hint : ∀ k, Φ (k, 0) ∈ Canon.manifoldInterior 3 ↥(T.piece (j y)) := fun k => by
    obtain ⟨f, hf, hfk⟩ := h0 k
    by_contra hn
    have h : Φ (k, 0) ∈ Canon.manifoldBoundary 3 ↥(T.piece (j y)) := hn
    rw [hbP, ← hfk] at h
    have hf' : f ∉ Canon.manifoldBoundary 3 ↥(S.piece y) := fun h => h (hF hf)
    rw [hbY] at hf'
    rcases h with h | h
    · exact hf' (.inl ((map_mem_ends_iff S).1 h))
    · exact h (mem_manifoldInterior_map hD hj (by_contra fun h' => hf' (.inr h')))
  have hopen := TorusFamily.isOpen_product_off_ends hΦ hP
  have hmid : ∀ k (t : I), t ≠ 0 → t ≠ 1 →
      (Φ (k, t) : D) ∈ Canon.manifoldInterior 3 D := fun k t h0' h1' => by
    by_contra hn
    exact (hbP.symm ▸ (.inr hn : (Φ (k, t) : D) ∈ T.ends ∪ Canon.manifoldBoundary 3 D) :
      Φ (k, t) ∈ Canon.manifoldBoundary 3 ↥(T.piece (j y)))
      (hopen.2 ⟨(k, t), ⟨h0', h1'⟩, rfl⟩)
  have hend : ∀ k, Φ (k, 1) ∈ Canon.manifoldBoundary 3 ↥(T.piece (j y)) := fun k =>
    connectedComponentIn_subset _ _ (hΦ1.le ⟨k, rfl⟩)
  -- the open product lies in the chamber
  have hin : ∀ k (t : I), t ≠ 0 → t ≠ 1 → (Φ (k, t) : D) ∈ range j := fun k t h0' h1' => by
    by_contra hn
    have hCcut : C ⊆ T.cut := fun w hw => by
      simp only [TopBandFamily.cut, mem_compl_iff, mem_iUnion, not_exists]
      rintro i ⟨p, -, hpw⟩
      exact hw.1 ⟨_, hpw⟩
    have hpC : (Φ (k, t) : D) ∈ C := ⟨hn, hmid k t h0' h1'⟩
    have hCP : C ⊆ T.piece (j y) := by
      rw [TopBandFamily.piece, connectedComponentIn_eq (Φ (k, t)).2]
      exact hC.subset_connectedComponentIn hpC hCcut
    have hC' : IsPreconnected (Subtype.val ⁻¹' C : Set ↥(T.piece (j y))) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCP])
    have hCΦ : (Subtype.val ⁻¹' C : Set ↥(T.piece (j y))) ⊆ range Φ := by
      refine (TorusFamily.subset_or_disjoint_of_isPreconnected hΦ hP hC' (fun k' hk' => ?_)
        fun k' hk' => ?_).resolve_right fun h => disjoint_left.1 h hpC (mem_range_self _)
      · obtain ⟨f, -, hfk⟩ := h0 k'
        exact hk'.1 ⟨f, congrArg Subtype.val hfk⟩
      · rcases hbP.le (hend k') with h | h
        · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
          exact hk'.1 ⟨_, hp⟩
        · exact h hk'.2
    have hcl : closure C ⊆ Subtype.val '' range Φ := by
      refine closure_minimal (fun w hw => ⟨⟨w, hCP hw⟩, hCΦ hw, rfl⟩) ?_
      exact ((isCompact_range hΦ.continuous).image continuous_subtype_val).isClosed
    set G : Set D := range fun k => (Φ (k, 1) : D)
    have hlast : ∀ w ∈ closure C, w ∈ Canon.manifoldBoundary 3 D → w ∈ G := by
      intro w hw hwB
      obtain ⟨_, ⟨⟨k', t'⟩, rfl⟩, rfl⟩ := hcl hw
      have hwP : Φ (k', t') ∈ Canon.manifoldBoundary 3 ↥(T.piece (j y)) := hbP.ge (.inr hwB)
      by_cases ht0 : t' = 0
      · exact absurd (ht0 ▸ hint k') hwP
      by_cases ht1 : t' = 1
      · exact ⟨k', by rw [ht1]⟩
      · exact absurd hwB (fun h => h (hmid k' t' ht0 ht1))
    have hG : IsPreconnected G := isPreconnected_range
      (continuous_subtype_val.comp (hΦ.continuous.comp (by fun_prop)))
    have hGsub : G ⊆ Canon.manifoldBoundary 3 D := by
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 hG _ _
        Canon.isClosed_manifoldBoundary T.isClosed_ends ?_ ?_).resolve_right fun h =>
          haB (T.ends_subset_interior (h (hlast a ha haB)))
      · rintro _ ⟨k', rfl⟩
        exact (hbP.le (hend k')).symm
      · exact eq_empty_of_forall_notMem fun w hw => hw.2.1 (T.ends_subset_interior hw.2.2)
    exact hab (hG.subset_connectedComponentIn (hlast a ha haB) hGsub (hlast b hb hbB))
  -- so does the whole product
  have hr : ∀ p, (Φ p : D) ∈ range j := fun ⟨k, t⟩ => by
    by_cases ht0 : t = 0
    · obtain ⟨f, -, hfk⟩ := h0 k
      exact ⟨f, ht0 ▸ congrArg Subtype.val hfk⟩
    by_cases ht1 : t = 1
    · let g : ℝ → D := fun r => Φ (k, projIcc 0 1 zero_le_one r)
      have hg : Continuous g := continuous_subtype_val.comp (hΦ.continuous.comp (by fun_prop))
      have hIoo : Ioo (0 : ℝ) 1 ⊆ g ⁻¹' range j := fun r hr => by
        refine hin k _ (fun e => ?_) fun e => ?_ <;>
          rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hr), Subtype.ext_iff] at e
        · exact hr.1.ne' e
        · exact hr.2.ne e
      have h1 : (1 : ℝ) ∈ g ⁻¹' range j :=
        closure_minimal hIoo ((isCompact_range j.continuous).isClosed.preimage hg)
          (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
      simpa [g, ht1] using h1
    exact hin k t ht0 ht1
  -- the product in the piece
  let e := hj.toHomeomorph
  let ψ : C((Circle × Circle) × I, X) := ⟨fun p => e.symm ⟨Φ p, hr p⟩,
    e.symm.continuous.comp ((continuous_subtype_val.comp hΦ.continuous).subtype_mk _)⟩
  have hψj : ∀ p, j (ψ p) = Φ p := fun p => congrArg Subtype.val (e.apply_symm_apply _)
  have hψY : ∀ p, ψ p ∈ S.piece y := by
    obtain ⟨f, -, hfk⟩ := h0 (1, 1)
    have hf : ψ ((1, 1), 0) = f := hj.injective ((hψj _).trans (congrArg Subtype.val hfk).symm)
    intro p
    rw [TopBandFamily.piece, connectedComponentIn_eq f.2]
    exact (isPreconnected_range ψ.continuous).subset_connectedComponentIn ⟨_, hf⟩
      (range_subset_iff.2 fun q => (map_mem_cut_iff S).1
        ((hψj q).symm ▸ T.piece_subset _ (Φ q).2 :)) (mem_range_self p)
  let Ψ : (Circle × Circle) × I → ↥(S.piece y) := fun p => ⟨ψ p, hψY p⟩
  have hιΨ : ∀ p, ι (Ψ p) = Φ p := fun p => Subtype.ext (hψj p)
  have hΨi : Injective Ψ := fun p q h => hΦ.injective (by rw [← hιΨ, ← hιΨ, h])
  have hΨ : IsEmbedding Ψ :=
    ((ψ.continuous.subtype_mk _).isClosedEmbedding hΨi).isEmbedding
  have hΨ0 : range (fun k => Ψ (k, 0)) = F := by
    refine Subset.antisymm (range_subset_iff.2 fun k => ?_) fun f hf => ?_
    · obtain ⟨f, hf, hfk⟩ := h0 k
      rwa [hιi ((hιΨ _).trans hfk.symm)]
    · obtain ⟨k, hk⟩ := hΦ0.ge ⟨f, hf, rfl⟩
      exact ⟨k, hιi ((hιΨ _).trans hk)⟩
  have hΨb : ∀ k, Ψ (k, 1) ∈ Canon.manifoldBoundary 3 ↥(S.piece y) := fun k => by
    rw [hbY]
    have h : ι (Ψ (k, 1)) ∈ Canon.manifoldBoundary 3 ↥(T.piece (j y)) := (hιΨ _).symm ▸ hend k
    rw [hbP] at h
    exact h.imp (map_mem_ends_iff S).1 fun h h' => h (mem_manifoldInterior_map hD hj h')
  set L : Set ↥(S.piece y) := range fun k => Ψ (k, 1)
  set B := Canon.manifoldBoundary 3 ↥(S.piece y)
  have hLB : L ⊆ B := range_subset_iff.2 hΨb
  have hL : IsClopen (Subtype.val ⁻¹' L : Set B) := by
    refine ⟨(isCompact_range (hΨ.continuous.comp (by fun_prop))).isClosed.preimage
      continuous_subtype_val, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨_, hw⟩ ⟨k, rfl⟩
    have hn : ι ⁻¹' range Φ ∈ 𝓝 (Ψ (k, 1)) := by
      refine ((j.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt ?_
      show range Φ ∈ 𝓝 (ι (Ψ (k, 1)))
      rw [hιΨ]
      exact TorusFamily.range_mem_nhds_boundary_end hΦ hP hint hΦ1 k
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt hn) ?_
    rintro ⟨w, hwB⟩ ⟨⟨k', t'⟩, hkt⟩
    obtain rfl : Ψ (k', t') = w := hιi ((hιΨ _).trans hkt)
    by_cases ht0 : t' = 0
    · exact absurd (hF (hΨ0.le ⟨k', by rw [ht0]⟩)) hwB
    by_cases ht1 : t' = 1
    · subst ht1
      exact ⟨k', rfl⟩
    · exact absurd ((TorusFamily.isOpen_product_off_ends hΨ hY).2
        ⟨(k', t'), ⟨ht0, ht1⟩, rfl⟩) hwB
  refine ⟨Ψ ((1, 1), 1), hΨb _, range Ψ, Ψ, hΨ, rfl, hΨ0, ?_⟩
  rw [connectedComponentIn_eq_of_isClopen hLB hL ⟨(1, 1), rfl⟩]
  exact ((isPreconnected_range (hΨ.continuous.comp (by fun_prop))).connectedComponentIn
    ⟨(1, 1), rfl⟩).symm

end Manifold3.GeometricDecompositionExistence

end
