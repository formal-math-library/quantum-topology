/-
Products above embeddings of half-open cylinders over the sphere that keep graphs.
-/
import Canon.Lemmas.Topology.CutOpen.Surface
import Canon.Lemmas.Topology.EndProduct.Graph
import Canon.Lemmas.Topology.EndProduct.Proofs.Parts

/-!
# Half-open cylinders over spheres with graphs

An embedding of half-open cylinders over two spheres that keeps graphs in them leaves a product, and
the product structure keeps the graph and its vertices.  It is found over the graph first, and then
over the surfaces into which the graph cuts the sphere.

## Main results

* `EndProduct.exists_isProductAbove_of_graph`: what is left is a product.
-/

open Set Topology TopologicalSpace Filter TopManifold
open scoped unitInterval

namespace Topology

/-- The part that is not cut open keeps its topology. -/
theorem IsCutOpen.isOpenEmbedding_coe {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {R : Set X} {π : P → X} (h : IsCutOpen R π) (hR : IsOpen R) {S : Set P} (hS : S = π ⁻¹' R) :
    IsOpenEmbedding fun p : S => π p := by
  subst hS
  have hπ := h.isProperMap.restrictPreimage R
  have h1 : IsClosedEmbedding (R.restrictPreimage π) :=
    .of_continuous_injective_isClosedMap hπ.continuous (fun p p' e => Subtype.ext
      (h.bijOn.injOn p.2 p'.2 (congrArg Subtype.val e))) hπ.isClosedMap
  refine hR.isOpenEmbedding_subtypeVal.comp ⟨h1.isEmbedding, ?_⟩
  convert isOpen_univ
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨p, hp, e⟩ := h.bijOn.surjOn x.2
  exact ⟨⟨p, hp⟩, Subtype.ext e⟩

end Topology

namespace EndProduct

variable {X Y P₁ P₂ Q₁ Q₂ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P₁]
  [TopologicalSpace P₂] [TopologicalSpace Q₁] [TopologicalSpace Q₂] [MetrizableSpace P₁]
  [MetrizableSpace P₂] [MetrizableSpace Q₁] [MetrizableSpace Q₂] {π₁ : P₁ → X} {π₂ : P₂ → X}
  {ρ₁ : Q₁ → Y} {ρ₂ : Q₂ → Y} {Γ V : Set X} {Γ' V' : Set Y}
  {k : Y × Ioo (0 : ℝ) 2 → X × Ioc (0 : ℝ) 1}

/-- **Above a half-open cylinder on a sphere there is a product that keeps a graph**, and that is
vertical near the vertices off the graph if the embedding is straight there. -/
theorem exists_isProductAbove_of_graph (eX : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (eY : Y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hΓ : IsGraphIn Γ V)
    (hΓ' : IsGraphIn Γ' V') (hπ₁ : IsCutOpen (Γ \ V) π₁) (hπ₂ : IsCutOpen Γᶜ π₂)
    (hρ₁ : IsCutOpen (Γ' \ V') ρ₁) (hρ₂ : IsCutOpen Γ'ᶜ ρ₂) (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) (hkΓ : ∀ q, (k q).1 ∈ Γ ↔ q.1 ∈ Γ')
    (hkV : ∀ q, (k q).1 ∈ V ↔ q.1 ∈ V') {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ x ∈ V \ Γ, ∀ᶠ y in 𝓝 x, ∀ t : Ioc (0 : ℝ) 1,
      (y, t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r) :
    ∃ Φ, IsProductAbove (k ∘ inclusion) univ Φ ∧ (∀ q, (Φ q).1 ∈ Γ ↔ q.1 ∈ Γ) ∧
      (∀ q, (Φ q).1 ∈ V ↔ q.1 ∈ V) ∧ ∀ x ∈ V \ Γ, ∀ᶠ y in 𝓝 x, ∀ t,
        (Φ (y, t)).1 = y ∧ ((Φ (y, t)).2 : ℝ) = r + (1 - r) * t := by
  have : CompactSpace X := eX.symm.compactSpace
  have : CompactSpace Y := eY.symm.compactSpace
  have : T2Space X := eX.isEmbedding.t2Space
  have : T2Space Y := eY.isEmbedding.t2Space
  have : CompactSpace P₂ := isCompact_univ_iff.1 (hπ₂.isProperMap.isCompact_preimage isCompact_univ)
  have : CompactSpace Q₂ := isCompact_univ_iff.1 (hρ₂.isProperMap.isCompact_preimage isCompact_univ)
  have hπc := hπ₂.isProperMap.continuous
  -- over the graph
  obtain ⟨Φ₁, h₁, hfix, haway⟩ := exists_isProductAbove_graph hΓ hΓ' hπ₁ hρ₁ hk hj hkΓ hkV
  -- the surfaces cut open
  obtain ⟨k', hk', hj', hkk', hT⟩ := exists_lift hπ₂ hρ₂ hk hj fun q => not_congr (hkΓ q)
  have hlt := image_comp_inclusion hT (Iio_subset_Iic_self (a := (1 : ℝ)))
  have heq := image_comp_inclusion hT (singleton_subset_iff.2 (mem_Iic.2 (le_refl (1 : ℝ))))
  obtain ⟨Φ', h', hΦ'⟩ := exists_isProductAbove_preimage hπ₂.isProperMap hπ₂.finite_fiber
    hΓ.isClosed_vertices (hΓ.isCoveringMapOn hπ₂) hlt heq h₁ hfix haway
  obtain ⟨hP, hPb⟩ := hΓ.isTopologicalManifold hπ₂
  obtain ⟨hQ, hQb⟩ := hΓ'.isTopologicalManifold hρ₂
  have hfst (q) : π₂ (k' q).1 = (k (Prod.map ρ₂ id q)).1 := congrArg Prod.fst (hkk' q)
  obtain ⟨Ψ, hΨ, hΨb, hΨB⟩ := exists_isProductAbove_of_markedSurface hP hQ
    (eX.isOpenEmbedding.comp (hπ₂.isOpenEmbedding_coe hΓ.isClosed.isOpen_compl
      (congrArg compl hPb)))
    (eY.isOpenEmbedding.comp (hρ₂.isOpenEmbedding_coe hΓ'.isClosed.isOpen_compl
      (congrArg compl hQb))) hk' hj' (hPb ▸ h') (B := π₂ ⁻¹' (V \ Γ)) (B' := ρ₂ ⁻¹' (V' \ Γ'))
    (hΓ.finite_vertices.sdiff.preimage' fun x _ => hπ₂.finite_fiber x)
    (hPb ▸ disjoint_sdiff_left.preimage π₂)
    (fun q => by
      rw [mem_preimage, hfst]
      exact and_congr (hkV _) (not_congr (hkΓ _))) hr fun p hp => by
        filter_upwards [hπc.continuousAt.eventually (hs _ hp)] with y hy t
        rw [← hy t]
        exact hlt ▸ Iff.rfl
  have hB (p) (hp : π₂ p ∈ V \ Γ) (t) : (Ψ (p, t)).1 = p ∧ ((Ψ (p, t)).2 : ℝ) = r + (1 - r) * t :=
    (hΨB p hp).self_of_nhds t
  have hΨΓ : EqOn Ψ Φ' ((π₂ ⁻¹' Γ) ×ˢ univ) := fun q hq => hΨb q.1 (hPb ▸ hq.1) q.2
  -- the two parts
  obtain ⟨Φ, hΦ, hΦ₁, hΦΓ, hΦΨ⟩ := exists_isProductAbove_of_lift hπ₂ hΓ.isClosed disjoint_compl_left
    (fun p => (em' _)) hlt heq h₁ hΨ (h'.congr hΨΓ.symm) fun p t hp => by
      rw [hΨΓ (show (p, t) ∈ _ from ⟨hp, trivial⟩), hΦ' p t hp]
  rw [compl_union_self] at hΦ hΦΓ
  have hΦΓ' (q) : (Φ q).1 ∈ Γ ↔ q.1 ∈ Γ := not_iff_not.1 (hΦΓ q ⟨trivial, trivial⟩)
  refine ⟨Φ, hΦ, hΦΓ', ?_, ?_⟩
  · rintro ⟨x, t⟩
    by_cases hx : x ∈ Γ
    · rw [hΦ₁ (show (x, t) ∈ _ from ⟨hx, trivial⟩)]
      by_cases hV : x ∈ V
      · rw [hfix x hx hV]
      · exact iff_of_false (haway x hx hV t) hV
    · obtain ⟨p, -, rfl⟩ := hπ₂.bijOn.surjOn hx
      rw [hΦΨ]
      refine ⟨fun hV => ?_, fun hV => by rwa [Prod.map_fst, (hB p ⟨hV, hx⟩ t).1]⟩
      -- the lines over the other vertices are vertical
      have hp' : π₂ (Ψ (p, t)).1 ∈ V \ Γ := ⟨hV, fun h => hx ((hΦΓ' (π₂ p, t)).1 (hΦΨ p t ▸ h))⟩
      have hu : r ≤ (Ψ (p, t)).2 := not_lt.1 fun h =>
        (hΨ.image_eq.le ⟨(p, t), ⟨trivial, trivial⟩, rfl⟩).2
          (hlt.ge (((hs _ hp').self_of_nhds _).2 h))
      have hr1 : 0 < 1 - r := sub_pos.2 hr.2
      let t' : I := ⟨((Ψ (p, t)).2 - r) / (1 - r), div_nonneg (sub_nonneg.2 hu) hr1.le,
        (div_le_one hr1).2 (sub_le_sub_right (Ψ (p, t)).2.2.2 r)⟩
      have h2 : Ψ ((Ψ (p, t)).1, t') = Ψ (p, t) := by
        refine Prod.ext (hB _ hp' t').1 (Subtype.ext ((hB _ hp' t').2.trans ?_))
        simp only [t', mul_div_cancel₀ _ hr1.ne', add_sub_cancel]
      have h3 := congrArg Prod.fst (hΨ.injOn ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ h2)
      exact (congrArg π₂ h3 ▸ hp' : π₂ p ∈ V \ Γ).1
  · rintro x hx
    obtain ⟨p, -, rfl⟩ := hπ₂.bijOn.surjOn hx.2
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 (hΨB p hx)
    filter_upwards [hπ₂.eventually_mem hOo fun p' hp' =>
      hπ₂.bijOn.injOn (show π₂ p' ∈ Γᶜ from hp' ▸ hx.2) hx.2 hp' ▸ hpO,
      hΓ.isClosed.isOpen_compl.mem_nhds hx.2] with y hy hyΓ t
    obtain ⟨p', -, rfl⟩ := hπ₂.bijOn.surjOn hyΓ
    have h := hO p' (hy rfl) t
    rw [hΦΨ]
    exact ⟨congrArg π₂ h.1, h.2⟩

end EndProduct
