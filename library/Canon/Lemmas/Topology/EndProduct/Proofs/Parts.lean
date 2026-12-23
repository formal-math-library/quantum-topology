/-
Products above embeddings of half-open cylinders on planar surfaces with several components.
-/
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.Topology.EndProduct.Components
import Canon.Lemmas.Topology.EndProduct.Proofs.Marked

/-!
# Planar surfaces with several components

The product above an embedding of half-open cylinders on planar surfaces
(`EndProduct.exists_isProductAbove_of_marked`) is found for one component at a time.

## Main result

* `EndProduct.exists_isProductAbove_of_markedSurface`: the product.
-/

open Set Function Topology TopManifold Filter
open scoped unitInterval

namespace EndProduct

/-- The interior of an open part of a surface is open in the interior of the surface. -/
theorem exists_isOpenEmbedding_compl_boundary {P : Type*} [TopologicalSpace P] {C : Set P}
    (hC : IsOpen C) :
    ∃ f : ↥(TopManifold.boundary 2 C)ᶜ → ↥(TopManifold.boundary 2 P)ᶜ, IsOpenEmbedding f := by
  have hb (x : C) := mem_boundary_iff_of_isOpenEmbedding (n := 2) hC.isOpenEmbedding_subtypeVal x
  have he : IsEmbedding fun x : ↥(TopManifold.boundary 2 C)ᶜ => x.1.1 :=
    IsEmbedding.subtypeVal.comp .subtypeVal
  refine ⟨fun x => ⟨x.1.1, fun h => x.2 ((hb _).1 h)⟩, .of_comp (by fun_prop)
    continuous_subtype_val he, ?_⟩
  convert hC.preimage (continuous_subtype_val (p := (· ∈ (TopManifold.boundary 2 P)ᶜ))) using 1
  refine Subset.antisymm ?_ fun y hy => ⟨⟨⟨y, hy⟩, fun h => y.2 ((hb _).2 h)⟩, rfl⟩
  rintro _ ⟨x, rfl⟩
  exact x.1.2

variable {P Q : Type} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Q] [CompactSpace Q]
  {k : Q × Ioo (0 : ℝ) 2 → P × Ioc (0 : ℝ) 1} {Φ₀ : P × I → P × Ioc (0 : ℝ) 1}

/-- **Above a half-open cylinder on a planar surface there is a product**, with given values on the
side over the boundary, which is vertical near finitely many lines where the embedding is straight.
The surfaces may have several components. -/
theorem exists_isProductAbove_of_markedSurface (hP : IsTopologicalManifold 2 P)
    (hQ : IsTopologicalManifold 2 Q)
    {f : ↥(TopManifold.boundary 2 P)ᶜ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : IsOpenEmbedding f)
    {g : ↥(TopManifold.boundary 2 Q)ᶜ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hg : IsOpenEmbedding g) (hk : IsOpenEmbedding k) (hj : IsEndEmbedding (k ∘ inclusion))
    (h₀ : IsProductAbove (k ∘ inclusion) (TopManifold.boundary 2 P) Φ₀) {B : Set P} {B' : Set Q}
    (hB : B.Finite) (hBb : Disjoint B (TopManifold.boundary 2 P))
    (hkB : ∀ q, (k q).1 ∈ B ↔ q.1 ∈ B') {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, ∀ t : Ioc (0 : ℝ) 1,
      (y, t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r) :
    ∃ Φ, IsProductAbove (k ∘ inclusion) univ Φ ∧
      (∀ x ∈ TopManifold.boundary 2 P, ∀ t, Φ (x, t) = Φ₀ (x, t)) ∧
      ∀ x ∈ B, ∀ᶠ y in 𝓝 x, ∀ t, (Φ (y, t)).1 = y ∧ ((Φ (y, t)).2 : ℝ) = r + (1 - r) * t := by
  have := hP.locallyPathConnectedSpace
  obtain ⟨Φ, hΦ, hΦ₀, hΦB⟩ := exists_isProductAbove_of_components hk hj h₀ (M := B)
    (Ω := fun q => (q.1, heightBetween ⟨r, hr.1, hr.2.le⟩ ⟨1, one_pos, le_rfl⟩ q.2))
    fun C D κ Ψ₀ hC hCc hD hDc hκ hκj hκk hT hΨ₀ => by
      have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isClosed.isCompact
      have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isClosed.isCompact
      have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCc
      have : ConnectedSpace D := isConnected_iff_connectedSpace.1 hDc
      obtain ⟨f', hf'⟩ := exists_isOpenEmbedding_compl_boundary hC.isOpen
      obtain ⟨g', hg'⟩ := exists_isOpenEmbedding_compl_boundary hD.isOpen
      rw [← boundary_subtype_of_isOpen hC.isOpen] at hΨ₀ ⊢
      have hκB (q : D × Ioo (0 : ℝ) 2) :
          (κ q).1 ∈ (Subtype.val ⁻¹' B : Set C) ↔ q.1 ∈ (Subtype.val ⁻¹' B' : Set D) := by
        have h := hkB (Prod.map (↑) id q)
        rwa [← hκk] at h
      have hκs : ∀ x ∈ (Subtype.val ⁻¹' B : Set C), ∀ᶠ y in 𝓝 x, ∀ t : Ioc (0 : ℝ) 1,
          (y, t) ∈ (κ ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r := fun x hx =>
        (continuous_subtype_val.continuousAt.eventually (hs x hx)).mono fun y hy t => by
          rw [← hy t]
          exact Set.ext_iff.1 (hT (Iio 1)) (y, t)
      have hBC : Disjoint (Subtype.val ⁻¹' B : Set C) (TopManifold.boundary 2 C) := by
        rw [boundary_subtype_of_isOpen hC.isOpen]
        exact hBb.preimage _
      obtain ⟨Ψ, hΨ, hΨ', hΨB⟩ := exists_isProductAbove_of_marked (hP.of_isOpen hC.isOpen)
        (hQ.of_isOpen hD.isOpen) (hf.comp hf') (hg.comp hg') hκ hκj hΨ₀
        (hB.preimage Subtype.val_injective.injOn) hBC hκB hr hκs
      refine ⟨Ψ, hΨ, fun q hq => hΨ' q.1 hq.1 q.2, fun x hx => (hΨB x hx).mono fun y hy t => ?_⟩
      refine Prod.ext (congrArg Subtype.val (hy t).1) (Subtype.ext ((hy t).2.trans ?_))
      simp only [heightBetween, smul_eq_mul]
      ring
  refine ⟨Φ, hΦ, fun x hx t => hΦ₀ ⟨hx, trivial⟩, fun x hx => (hΦB x hx).mono fun y hy t => ?_⟩
  rw [hy]
  refine ⟨rfl, ?_⟩
  simp only [heightBetween, smul_eq_mul]
  ring

end EndProduct
