/-
Products above embeddings of half-open cylinders, over a graph.
-/
import Canon.Lemmas.Topology.CutOpen.Lines
import Canon.Lemmas.Topology.EndProduct.CutOpen
import Canon.Lemmas.Topology.EndProduct.Finite
import Canon.Lemmas.Topology.EndProduct.Lift
import Canon.Lemmas.Topology.EndProduct.OneManifold
import Canon.Lemmas.Topology.EndProduct.Straight

/-!
# Half-open cylinders over graphs

An embedding of half-open cylinders over surfaces that keeps graphs leaves a product over the graph:
over the vertices first, and then over the edges, which are arcs and circles when the graph is cut
open at its vertices.

## Main results

* `EndProduct.exists_isProductAbove_graph`: what is left over the graph is a product.
-/

open Set Topology TopologicalSpace
open scoped unitInterval

namespace EndProduct

variable {X Y P Q : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] {π : P → X} {ρ : Q → Y} {k : Y × Ioo (0 : ℝ) 2 → X × Ioc (0 : ℝ) 1}
  {Γ V : Set X} {Γ' V' : Set Y}

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q] in
/-- The images of the lifted embedding. -/
theorem image_comp_inclusion {k' : Q × Ioo (0 : ℝ) 2 → P × Ioc (0 : ℝ) 1}
    (h : ∀ T : Set ℝ, k' '' {q | (q.2 : ℝ) ∈ T} = Prod.map π id ⁻¹' (k '' {q | (q.2 : ℝ) ∈ T}))
    {T : Set ℝ} (hT : T ⊆ Iic 1) : (k' ∘ inclusion) '' {q | (q.2 : ℝ) ∈ T} =
      Prod.map π id ⁻¹' ((k ∘ inclusion) '' {q | (q.2 : ℝ) ∈ T}) := by
  rw [image_comp, image_comp, inclusion_image hT, inclusion_image hT, h]

/-- **What is left over a graph is a product**, constant over the vertices. -/
theorem exists_isProductAbove_graph [CompactSpace X] [T1Space X] [CompactSpace Y]
    [T3Space P] [T3Space Q] (hΓ : IsGraphIn Γ V) (hΓ' : IsGraphIn Γ' V')
    (hπ : IsCutOpen (Γ \ V) π) (hρ : IsCutOpen (Γ' \ V') ρ) (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) (hkΓ : ∀ q, (k q).1 ∈ Γ ↔ q.1 ∈ Γ')
    (hkV : ∀ q, (k q).1 ∈ V ↔ q.1 ∈ V') :
    ∃ Φ, IsProductAbove (k ∘ inclusion) Γ Φ ∧ (∀ x ∈ Γ, x ∈ V → ∀ t, (Φ (x, t)).1 = x) ∧
      ∀ x ∈ Γ, x ∉ V → ∀ t, (Φ (x, t)).1 ∉ V := by
  have hP : CompactSpace P := ⟨hπ.isProperMap.isCompact_preimage isCompact_univ⟩
  have hQ : CompactSpace Q := ⟨hρ.isProperMap.isCompact_preimage isCompact_univ⟩
  have : LocallyConnectedSpace P := hπ.locallyConnectedSpace
  -- over the vertices
  obtain ⟨Φ₀, h₀, hf₀⟩ := exists_isProductAbove_of_finite hj
    (hΓ.finite_vertices.subset (inter_subset_right (s := Γ))) (V' := Γ' ∩ V') fun q =>
      and_congr (hkΓ q) (hkV q)
  -- the graph cut open
  obtain ⟨k', hk', hj', hkk', hT⟩ := exists_lift hπ hρ hk hj fun q =>
    and_congr (hkΓ q) (not_congr (hkV q))
  have hlt := image_comp_inclusion hT (Iio_subset_Iic_self (a := (1 : ℝ)))
  have heq := image_comp_inclusion hT (singleton_subset_iff.2 (mem_Iic.2 (le_refl (1 : ℝ))))
  have hπΓ (p) : π p ∈ Γ := closure_minimal (fun p hp => hp.1)
    (hΓ.isClosed.preimage hπ.isProperMap.continuous) (hπ.dense p)
  have hV : π ⁻¹' (Γ ∩ V) = π ⁻¹' V := Set.ext fun p => and_iff_right (hπΓ p)
  obtain ⟨Φ₁, h₁, hΦ₁⟩ := exists_isProductAbove_preimage hπ.isProperMap hπ.finite_fiber
    hΓ.isClosed_vertices (fun x hx => absurd x.2.2 hx) hlt heq h₀ (fun x hx _ => hf₀ x hx)
    fun x hx h => absurd hx.2 h
  obtain ⟨Φ₂, h₂, hΦ₂⟩ := exists_isProductAbove_of_oneManifold (hΓ.isOneManifold hπ)
    (hΓ'.isOneManifold hρ) hk' hj' (fun q => by
      have h := hkV (Prod.map ρ id q)
      rwa [← hkk' q] at h) (hV ▸ h₁)
  rw [← hV] at hΦ₂
  obtain ⟨Φ, hΦ, hΦ₀, hΦR, -⟩ := exists_isProductAbove_of_lift hπ
    (hΓ.isClosed.inter hΓ.isClosed_vertices) (disjoint_left.2 fun x h h' => h.2 h'.2)
    (fun p => (em (π p ∈ V)).elim (fun h => .inr ⟨hπΓ p, h⟩) fun h => .inl ⟨hπΓ p, h⟩) hlt heq h₀ h₂
    (h₁.congr hΦ₂.symm) fun p t hp =>
      (congrArg _ (hΦ₂ (show (p, t) ∈ _ from ⟨hp, trivial⟩))).trans (hΦ₁ p t hp)
  rw [sdiff_union_inter] at hΦ hΦR
  exact ⟨Φ, hΦ, fun x hx hxV t => by rw [hΦ₀ ⟨⟨hx, hxV⟩, trivial⟩, hf₀ x ⟨hx, hxV⟩],
    fun x hx hxV t => ((hΦR (x, t) ⟨hx, trivial⟩).2 ⟨hx, hxV⟩).2⟩

end EndProduct
