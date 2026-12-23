/-
Embeddings of half-open cylinders over one-dimensional manifolds.
-/
import Canon.Lemmas.Topology.EndProduct.Circle
import Canon.Lemmas.Topology.EndProduct.Components
import Canon.Lemmas.Topology.EndProduct.Interval
import Canon.Lemmas.Topology.OneManifold.Boundary

/-!
# Half-open cylinders over one-dimensional manifolds

An embedding of half-open cylinders over compact one-dimensional manifolds leaves a product, with
given values over the boundary.

## Main results

* `EndProduct.exists_isProductAbove_of_oneManifold`: what is left is a product.
-/

open Set Topology
open scoped unitInterval

namespace EndProduct

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace P] [CompactSpace Q]
  [T2Space P] [T2Space Q] {B : Set P} {B' : Set Q} {k : Q × Ioo (0 : ℝ) 2 → P × Ioc (0 : ℝ) 1}

/-- **Above half-open cylinders over one-dimensional manifolds there are products**, with given
values over the boundary. -/
theorem exists_isProductAbove_of_oneManifold [LocallyConnectedSpace P]
    (hB : IsOneManifold B) (hB' : IsOneManifold B') (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) (hkB : ∀ q, (k q).1 ∈ B ↔ q.1 ∈ B')
    {Φ₀ : P × I → P × Ioc (0 : ℝ) 1} (h₀ : IsProductAbove (k ∘ inclusion) B Φ₀) :
    ∃ Φ, IsProductAbove (k ∘ inclusion) univ Φ ∧ EqOn Φ Φ₀ (B ×ˢ univ) := by
  obtain ⟨Φ, hΦ, hΦe, -⟩ := exists_isProductAbove_of_components hk hj (M := ∅) (Ω := Φ₀) h₀
    fun C D κ Ψ₀ hC hCc hD hDc hκ hκj hκk hT hΨ₀ => by
      obtain ⟨c, hc⟩ := hCc.nonempty
      obtain ⟨d, hd⟩ := hDc.nonempty
      have hC' : connectedComponent c = C :=
        (hC.connectedComponent_subset hc).antisymm (hCc.isPreconnected.subset_connectedComponent hc)
      have hD' : connectedComponent d = D :=
        (hD.connectedComponent_subset hd).antisymm (hDc.isPreconnected.subset_connectedComponent hd)
      suffices h : ∃ Ψ, IsProductAbove (κ ∘ inclusion) univ Ψ ∧
          EqOn Ψ Ψ₀ (((↑) ⁻¹' B) ×ˢ univ) by
        obtain ⟨Ψ, h1, h2⟩ := h
        exact ⟨Ψ, h1, h2, fun x hx => hx.elim⟩
      have hcB := hB.arc_or_circle c
      have hdB := hB'.arc_or_circle d
      rw [hC'] at hcB
      rw [hD'] at hdB
      have hκB (q) : ((κ q).1 : P) ∈ B ↔ (q.1 : Q) ∈ B' := by
        have h := hkB (Prod.map (↑) id q)
        rwa [← hκk q] at h
      rcases hcB with ⟨e, he⟩ | ⟨⟨e⟩, he⟩ <;> rcases hdB with ⟨e', he'⟩ | ⟨⟨e'⟩, he'⟩
      · refine exists_isProductAbove_of_homeomorph hκj e e' hΨ₀ fun κ' Ψ₀' hκ' hκ'j h' => ?_
        have h01 : e ⁻¹' ((↑) ⁻¹' B) = ({0, 1} : Set I) := Set.ext he
        rw [h01] at h' ⊢
        refine exists_isProductAbove_interval hκ'j (fun q hq => ?_) h'
        rw [← h01, hκ', mem_preimage, e.apply_symm_apply] at hq
        exact (he' _).1 ((hκB (inclusion (e' q.1, q.2))).1 hq)
      · obtain ⟨ε, hε, h⟩ := hκj.exists_mem_range
        obtain ⟨q, hq⟩ := h (e 0, ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _⟩)
          ((min_le_left _ _).trans_lt (half_lt_self hε))
        refine absurd ((hκB (inclusion q)).1 ?_) (he' _ q.1.2)
        rw [show κ (inclusion q) = _ from hq]
        exact (he 0).2 (.inl rfl)
      · exact absurd ((hκB (e' 0, ⟨1, one_pos, one_lt_two⟩)).2 ((he' 0).2 (.inl rfl)))
          (he _ (κ _).1.2)
      · refine exists_isProductAbove_of_homeomorph hκj e.symm e'.symm hΨ₀ fun κ' Ψ₀' _ hκ'j _ => ?_
        obtain ⟨Ψ, hΨ⟩ := exists_isProductAbove_circle hκ'j
        exact ⟨Ψ, hΨ, fun q hq => absurd hq.1 (he _ (e.symm q.1).2)⟩
  exact ⟨Φ, hΦ, hΦe⟩

end EndProduct
