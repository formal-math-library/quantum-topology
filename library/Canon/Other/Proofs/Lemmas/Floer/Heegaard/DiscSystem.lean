import Canon.Other.Proofs.Floer.Heegaard.Diagram

/-!
# Systems of discs cutting into balls

The middle levels of the product neighbourhoods of a disc system are disjoint discs, finitely many
disjoint closed balls covering what is left make a disc system, and embeddings carry disc systems
to disc systems.
-/

noncomputable section

open Set Function Metric Topology

namespace Canon.Floer.Heegaard

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {m : ℕ} {U F : Set M}
  {c : Fin m → Set M}

/-- The middle levels of a disc system are disjoint properly embedded discs bounded by the
curves. -/
theorem BoundsDiscSystem.exists_discs (h : BoundsDiscSystem U F c) :
    ∃ d : Fin m → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
      (∀ i, IsEmbedding (d i) ∧ range (d i) ⊆ U ∧
        (∀ z, d i z ∈ F ↔ ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
        d i '' {z | ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1} = c i) ∧
      Pairwise (Disjoint on fun i => range (d i)) := by
  obtain ⟨e, he, hd, -⟩ := h
  let z₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  refine ⟨fun i u => e i (u, z₀), fun i => ⟨(he i).1.comp (isEmbedding_prodMkLeft z₀),
    (range_subset_iff.2 fun u => (he i).2.1 (mem_range_self _)), fun u => (he i).2.2.1 _, ?_⟩,
    fun i j hij => (hd hij).mono (range_subset_iff.2 fun u => mem_range_self _)
      (range_subset_iff.2 fun u => mem_range_self _)⟩
  rw [← (he i).2.2.2]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u, z₀), ⟨hu, rfl⟩, rfl⟩
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    obtain rfl : t = z₀ := Subtype.ext ht
    exact ⟨u, hu, rfl⟩

/-- The component of a union of finitely many disjoint closed connected sets is one of them. -/
theorem connectedComponentIn_iUnion_eq {ι : Type*} [Finite ι] {P : ι → Set M}
    (hcl : ∀ i, IsClosed (P i)) (hpre : ∀ i, IsPreconnected (P i))
    (hd : Pairwise (Disjoint on P)) {z : M} {i : ι} (hz : z ∈ P i) :
    connectedComponentIn (⋃ j, P j) z = P i := by
  refine Subset.antisymm ?_ ((hpre i).subset_connectedComponentIn hz (subset_iUnion P i))
  have hdis : Disjoint (P i) (⋃ j ∈ ({i}ᶜ : Set ι), P j) := by
    simp only [Set.disjoint_iUnion_right]
    exact fun j hj => hd fun h => hj h.symm
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    _ _ (hcl i) ((Set.toFinite _).isClosed_biUnion fun j _ => hcl j) ?_ ?_).resolve_right
    fun h => Set.disjoint_left.1 hdis hz (h (mem_connectedComponentIn (mem_iUnion.2 ⟨i, hz⟩)))
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    rcases eq_or_ne j i with rfl | hne
    · exact Or.inl hj
    · exact Or.inr (mem_biUnion (show j ∈ ({i}ᶜ : Set ι) from hne) hj)
  · rw [hdis.inter_eq, inter_empty]

/-- A set homeomorphic to a closed ball is connected. -/
theorem isPreconnected_of_homeomorph_closedBall {s : Set M}
    (h : Nonempty (s ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) : IsPreconnected s := by
  obtain ⟨φ⟩ := h
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  exact isPreconnected_iff_preconnectedSpace.2
    (φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous)

/-- Discs with product neighbourhoods off which finitely many disjoint closed balls are left form a
disc system. -/
theorem boundsDiscSystem_of_pieces {ι : Type*} [Finite ι]
    (e : Fin m → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → M)
    (he : ∀ i, IsEmbedding (e i) ∧ range (e i) ⊆ U ∧
      (∀ z, e i z ∈ F ↔ ‖(z.1 : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      e i '' {z | ‖(z.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (z.2 : ℝ) = 0} = c i)
    (hd : Pairwise (Disjoint on fun i => range (e i))) (P : ι → Set M)
    (hP : U \ ⋃ i, e i '' {w | |(w.2 : ℝ)| < 1} = ⋃ k, P k) (hcl : ∀ k, IsClosed (P k))
    (hPd : Pairwise (Disjoint on P))
    (hball : ∀ k, Nonempty (P k ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    BoundsDiscSystem U F c := by
  refine ⟨e, he, hd, fun z hz => ?_⟩
  rw [hP] at hz ⊢
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  rw [connectedComponentIn_iUnion_eq hcl
    (fun j => isPreconnected_of_homeomorph_closedBall (hball j)) hPd hk]
  exact hball k

/-- A closed set that is a ball needs no discs. -/
theorem boundsDiscSystem_of_ball {c : Fin 0 → Set M} (hU : IsClosed U)
    (h : Nonempty (U ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) : BoundsDiscSystem U F c :=
  boundsDiscSystem_of_pieces Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
    (fun _ : Unit => U) (by simp [iUnion_of_empty, iUnion_const]) (fun _ => hU)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => h

/-- A map embedding a set carries a disc system of it to one of its image. -/
theorem BoundsDiscSystem.image (h : BoundsDiscSystem U F c) {f : M → N}
    (hf : IsEmbedding (U.domRestrict f)) :
    BoundsDiscSystem (f '' U) (f '' (F ∩ U)) (fun i => f '' c i) := by
  obtain ⟨e, he, hd, hball⟩ := h
  have hinj : InjOn f U := injOn_iff_injective.2 hf.injective
  have hmem : ∀ i w, e i w ∈ U := fun i w => (he i).2.1 (mem_range_self w)
  have hrange : ∀ i, range (f ∘ e i) = f '' range (e i) := fun i => range_comp f (e i)
  refine ⟨fun i => f ∘ e i, fun i => ⟨hf.comp ((he i).1.codRestrict U (hmem i)),
    range_subset_iff.2 fun w => mem_image_of_mem f (hmem i w), fun z => ⟨?_, fun hz => ?_⟩, ?_⟩,
    fun i j hij => ?_, ?_⟩
  · rintro ⟨y, ⟨hyF, hyU⟩, hy⟩
    exact ((he i).2.2.1 z).1 (hinj hyU (hmem i z) hy ▸ hyF)
  · exact mem_image_of_mem f ⟨((he i).2.2.1 z).2 hz, hmem i z⟩
  · rw [image_comp, (he i).2.2.2]
  · show Disjoint (range (f ∘ e i)) (range (f ∘ e j))
    rw [hrange, hrange]
    exact (hd hij).image hinj (he i).2.1 (he j).2.1
  · set S := ⋃ i, e i '' {w | |(w.2 : ℝ)| < 1}
    have hS : S ⊆ U := iUnion_subset fun i => image_subset_iff.2 fun w _ => hmem i w
    have hrest : f '' U \ ⋃ i, (f ∘ e i) '' {w | |(w.2 : ℝ)| < 1} = f '' (U \ S) := by
      simp only [image_comp, ← image_iUnion]
      rw [hinj.image_sdiff_subset hS]
    rw [hrest]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨φ⟩ := hball x hx
    have hsub : connectedComponentIn (U \ S) x ⊆ U :=
      (connectedComponentIn_subset _ _).trans sdiff_subset
    have hcont : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 hf.continuous
    have hcomp : connectedComponentIn (f '' (U \ S)) (f x) =
        f '' connectedComponentIn (U \ S) x := by
      refine Subset.antisymm ?_ ((isPreconnected_connectedComponentIn.image f
        (hcont.mono hsub)).subset_connectedComponentIn
          (mem_image_of_mem f (mem_connectedComponentIn hx))
          (image_mono (connectedComponentIn_subset _ _)))
      set C := connectedComponentIn (f '' (U \ S)) (f x)
      let D : Set U := U.domRestrict f ⁻¹' C
      have hD : IsPreconnected D := by
        rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset ?_]
        · exact isPreconnected_connectedComponentIn
        · exact (connectedComponentIn_subset _ _).trans fun y ⟨u, hu, hy⟩ => ⟨⟨u, hu.1⟩, hy⟩
      intro y hy
      obtain ⟨u, hu, rfl⟩ := connectedComponentIn_subset _ _ hy
      refine mem_image_of_mem f ((hD.image _ continuous_subtype_val.continuousOn
        ).subset_connectedComponentIn (s := Subtype.val '' D) ?_ ?_ ⟨⟨u, hu.1⟩, hy, rfl⟩)
      · exact ⟨⟨x, hx.1⟩, mem_connectedComponentIn (mem_image_of_mem f hx), rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨v', hv', e'⟩ := connectedComponentIn_subset _ _ hv
        exact hinj hv'.1 v.2 e' ▸ hv'
    rw [hcomp]
    have hr : range (U.domRestrict f ∘ inclusion hsub) = f '' connectedComponentIn (U \ S) x := by
      rw [range_comp, range_inclusion]
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hsub hv⟩, hv, rfl⟩
    exact ⟨((hf.comp (IsEmbedding.inclusion hsub)).toHomeomorph.trans
      (Homeomorph.setCongr hr)).symm.trans φ⟩

/-- Only the points of the body on the boundary matter. -/
theorem BoundsDiscSystem.congr_boundary (h : BoundsDiscSystem U F c) {F' : Set M}
    (hF : ∀ x ∈ U, x ∈ F ↔ x ∈ F') : BoundsDiscSystem U F' c := by
  obtain ⟨e, he, hd, hball⟩ := h
  exact ⟨e, fun i => ⟨(he i).1, (he i).2.1,
    fun z => (hF _ ((he i).2.1 (mem_range_self z))).symm.trans ((he i).2.2.1 z), (he i).2.2.2⟩,
    hd, hball⟩

end Canon.Floer.Heegaard

end
