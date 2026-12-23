/-
Products with two-handles, in terms of two maps.
-/
import Canon.Lemmas.HandleAttachment.Families
import Canon.Lemmas.Sutured.TwoHandles.Basic

/-!
# Products with two-handles, written out

A sutured manifold is defined by a sutured Heegaard diagram if it is a product with two-handles.
Here this is written out for the embedding of the product and the embeddings of the handles alone.

## Main results

* `Sutured.isDefinedBy_iff_exists_embeddings`
-/

open Function Metric Published2 Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type*} [TopologicalSpace M]

/-- The attaching region of a handle which meets an end of a product in an annulus around a
circle. -/
theorem exists_isTube {b : S × I → M} (hb : IsEmbedding b) {η : TwoHandle → M} (hη : IsEmbedding η)
    {τ : I} {c : Circle → S}
    (h1 : η '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1} ⊆ b '' ((𝓡∂ 2).interior S ×ˢ {τ}))
    (h2 : η '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (p.2 : ℝ) = 0} =
      b '' (range c ×ˢ {τ})) :
    ∃ φ : AttachingRegion → S, IsTube c φ ∧
      ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) y,
        η (⟨x, sphere_subset_closedBall x.2⟩, y) = b (φ (x, y), τ) := by
  let k : AttachingRegion → TwoHandle := fun p => (⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2)
  have hk : IsEmbedding k := (IsEmbedding.inclusion sphere_subset_closedBall).prodMap .id
  have hk1 : ∀ p, ‖((k p).1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun p =>
    mem_sphere_zero_iff_norm.1 p.1.2
  have h3 : ∀ p, ∃ x ∈ (𝓡∂ 2).interior S, b (x, τ) = η (k p) := fun p => by
    obtain ⟨⟨x, t⟩, ⟨hx, rfl⟩, he⟩ := h1 ⟨k p, hk1 p, rfl⟩
    exact ⟨x, hx, he⟩
  choose φ hφ hφe using h3
  refine ⟨φ, ⟨?_, hφ, ?_⟩, fun x y => (hφe (x, y)).symm⟩
  · have h4 : IsEmbedding fun x : S => b (x, τ) := hb.comp (isEmbedding_prodMkLeft τ)
    refine (h4.of_comp_iff (f := φ)).1 ?_
    rw [show (fun x : S => b (x, τ)) ∘ φ = η ∘ k from funext hφe]
    exact hη.comp hk
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨⟨y, t⟩, ⟨hy, rfl⟩, he⟩ := h2.le ⟨k p, ⟨hk1 p, hp⟩, rfl⟩
      have h5 : y = φ p := congrArg Prod.fst (hb.injective (he.trans (hφe p).symm))
      exact h5 ▸ hy
    · intro hx
      obtain ⟨p, ⟨hp1, hp2⟩, he⟩ := h2.ge ⟨(x, τ), ⟨hx, rfl⟩, rfl⟩
      let q : AttachingRegion := (⟨p.1, mem_sphere_zero_iff_norm.2 hp1⟩, p.2)
      exact ⟨q, hp2, congrArg Prod.fst (hb.injective ((hφe q).trans he))⟩

omit [TopologicalSpace M] in
/-- The attaching region of a handle which is glued to an annulus around a circle. -/
theorem IsTube.image {b : S × I → M} {η : TwoHandle → M} {τ : I} {c : Circle → S}
    {φ : AttachingRegion → S} (h : IsTube c φ)
    (hg : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) y,
      η (⟨x, sphere_subset_closedBall x.2⟩, y) = b (φ (x, y), τ)) :
    η '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1} ⊆ b '' ((𝓡∂ 2).interior S ×ˢ {τ}) ∧
      η '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (p.2 : ℝ) = 0} =
        b '' (range c ×ˢ {τ}) := by
  have h1 : ∀ p : TwoHandle, ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 →
      ∃ q : AttachingRegion, η p = b (φ q, τ) ∧ q.2 = p.2 := fun p hp =>
    ⟨(⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, p.2), hg ⟨p.1, _⟩ p.2, rfl⟩
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, -⟩ := h1 p hp
    exact ⟨(φ q, τ), ⟨h.mem_interior q, mem_singleton τ⟩, hq.symm⟩
  · rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
    obtain ⟨q, hq, hq2⟩ := h1 p hp
    exact ⟨(φ q, τ), ⟨h.core.le ⟨q, (congrArg Subtype.val hq2).trans hp0, rfl⟩, mem_singleton τ⟩,
      hq.symm⟩
  · rintro _ ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := h.core.ge hx
    exact ⟨(⟨x, sphere_subset_closedBall x.2⟩, y), ⟨mem_sphere_zero_iff_norm.1 x.2, hp⟩, hg x y⟩

variable [IsManifold (𝓡∂ 2) ∞ S] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {m n : ℕ} {γ : SuturedManifold o} {oS : Manifold.Orientation (𝓡∂ 2) S}
  {α : Fin m → Circle → S} {β : Fin n → Circle → S}

/-- **Products with two-handles.**  The map `b` embeds the product, the maps `η k` the handles. -/
theorem isDefinedBy_iff_exists_embeddings [CompactSpace S] : IsDefinedBy γ oS α β ↔ γ.tori = ∅ ∧
    ∃ (b : S × I → M) (η : Fin m ⊕ Fin n → TwoHandle → M), IsEmbedding b ∧
      (∀ k, IsEmbedding (η k)) ∧ (range b ∪ ⋃ k, range (η k)) = univ ∧
      (Pairwise fun k l => Disjoint (range (η k)) (range (η l))) ∧
      (∀ k p, η k p ∈ range b → ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      (∀ i, η (.inl i) '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1} ⊆
          b '' ((𝓡∂ 2).interior S ×ˢ {0}) ∧
        η (.inl i) '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (p.2 : ℝ) = 0} =
          b '' (range (α i) ×ˢ {0})) ∧
      (∀ j, η (.inr j) '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1} ⊆
          b '' ((𝓡∂ 2).interior S ×ˢ {1}) ∧
        η (.inr j) '' {p | ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (p.2 : ℝ) = 0} =
          b '' (range (β j) ×ˢ {1})) ∧
      (∀ x ∈ (𝓡∂ 2).interior S, ∀ t ∈ Ioo (0 : I) 1,
        IsLocalDiffeomorphAt ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ b (x, t) ∧
          (oS.prod (Manifold.Orientation.icc 0 1)).PreservesAt o b (x, t)) ∧
      γ.rMinus = (b '' (univ ×ˢ {0}) \ ⋃ i, η (.inl i) '' {p | |(p.2 : ℝ)| < 1}) ∪
        ⋃ i, η (.inl i) '' {p | |(p.2 : ℝ)| = 1} ∧
      γ.rPlus = (b '' (univ ×ˢ {1}) \ ⋃ j, η (.inr j) '' {p | |(p.2 : ℝ)| < 1}) ∪
        ⋃ j, η (.inr j) '' {p | |(p.2 : ℝ)| = 1} ∧
      γ.annuli = b '' ((𝓡∂ 2).boundary S ×ˢ univ) ∧
      ⋃ i, range (γ.suture i) = b '' ((𝓡∂ 2).boundary S ×ˢ {t : I | (t : ℝ) = 1 / 2}) := by
  have h0 : ∀ t : I, {p : S × I | p.2 = t} = univ ×ˢ {t} := fun t => by
    ext p
    simp
  have h1 : {p : S × I | p.1 ∈ (𝓡∂ 2).boundary S} = (𝓡∂ 2).boundary S ×ˢ univ := by
    ext p
    simp
  constructor
  · rintro ⟨P⟩
    have hP := P.isAttachment
    have hgl : ∀ i (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) y,
        P.lowerHandle i (⟨x, sphere_subset_closedBall x.2⟩, y) =
          P.product (P.lowerTube i (x, y), 0) := fun i x y => by
      simpa only [Fin.append_left] using hP.glue (Fin.castAdd n i) x y
    have hgu : ∀ j (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) y,
        P.upperHandle j (⟨x, sphere_subset_closedBall x.2⟩, y) =
          P.product (P.upperTube j (x, y), 1) := fun j x y => by
      simpa only [Fin.append_right] using hP.glue (Fin.natAdd m j) x y
    have hl : ∀ i, Fin.append P.lowerHandle P.upperHandle (finSumFinEquiv (.inl i)) =
        P.lowerHandle i := fun i => by rw [finSumFinEquiv_apply_left, Fin.append_left]
    have hu : ∀ j, Fin.append P.lowerHandle P.upperHandle (finSumFinEquiv (.inr j)) =
        P.upperHandle j := fun j => by rw [finSumFinEquiv_apply_right, Fin.append_right]
    refine ⟨P.tori_eq, P.product,
      fun k => Fin.append P.lowerHandle P.upperHandle (finSumFinEquiv k),
      hP.isClosedEmbedding_base.isEmbedding, fun k => (hP.isClosedEmbedding_handle _).isEmbedding,
      ?_, fun k l hkl => hP.disjoint (finSumFinEquiv.injective.ne hkl),
      fun k p ⟨z, hz⟩ => hP.norm_eq_one _ p z hz.symm, fun i => ?_, fun j => ?_, P.smooth,
      ?_, ?_, ?_, ?_⟩
    · rw [← hP.union]
      exact congrArg _ (finSumFinEquiv.surjective.iUnion_comp fun k =>
        range (Fin.append P.lowerHandle P.upperHandle k))
    · simp only [hl]
      exact (P.isTube_lower i).image (hgl i)
    · simp only [hu]
      exact (P.isTube_upper j).image (hgu j)
    · simp only [hl]
      rw [P.rMinus_eq, HandleAttachment.newBoundary_eq hP.isClosedEmbedding_base.injective hgl
        fun i p z he => hP.norm_eq_one (Fin.castAdd n i) p z (by rwa [Fin.append_left]), h0]
      rfl
    · simp only [hu]
      rw [P.rPlus_eq, HandleAttachment.newBoundary_eq hP.isClosedEmbedding_base.injective hgu
        fun j p z he => hP.norm_eq_one (Fin.natAdd m j) p z (by rwa [Fin.append_right]), h0]
      rfl
    · rw [P.annuli_eq, h1]
    · rw [P.sutures_eq]
      rfl
  · rintro ⟨hT, b, η, hb, hη, hunion, hd, hn, hlo, hup, hsm, hm, hp, ha, hs⟩
    choose φ hφ hφg using fun i => exists_isTube hb (hη (.inl i)) (hlo i).1 (hlo i).2
    choose ψ hψ hψg using fun j => exists_isTube hb (hη (.inr j)) (hup j).1 (hup j).2
    refine ⟨{
      product := b
      lowerTube := φ
      upperTube := ψ
      lowerHandle := fun i => η (.inl i)
      upperHandle := fun j => η (.inr j)
      isTube_lower := hφ
      isTube_upper := hψ
      isAttachment := HandleAttachment.isAttachment_append
        (hb.continuous.isClosedEmbedding hb.injective)
        (fun i => (hη _).continuous.isClosedEmbedding (hη _).injective)
        (fun j => (hη _).continuous.isClosedEmbedding (hη _).injective) (fun i p => Or.inl rfl)
        (fun j p => Or.inr rfl) hφg hψg (fun i p z he => hn _ p ⟨z, he.symm⟩)
        (fun j p z he => hn _ p ⟨z, he.symm⟩) (fun i j hij => hd (Sum.inl_injective.ne hij))
        (fun i j hij => hd (Sum.inr_injective.ne hij)) (fun i j => hd Sum.inl_ne_inr) fun x => ?_
      smooth := hsm
      rMinus_eq := ?_
      rPlus_eq := ?_
      tori_eq := hT
      annuli_eq := ha.trans (congrArg _ h1.symm)
      sutures_eq := hs }⟩
    · refine (hunion.ge (mem_univ x)).imp_right fun hx => ?_
      obtain ⟨i | j, hx⟩ := mem_iUnion.1 hx
      exacts [Or.inl ⟨i, hx⟩, Or.inr ⟨j, hx⟩]
    · rw [HandleAttachment.newBoundary_eq hb.injective hφg fun i p z he => hn _ p ⟨z, he.symm⟩, h0]
      exact hm
    · rw [HandleAttachment.newBoundary_eq hb.injective hψg fun j p z he => hn _ p ⟨z, he.symm⟩, h0]
      exact hp

end Sutured
