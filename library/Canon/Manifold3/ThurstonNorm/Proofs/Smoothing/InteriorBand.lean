/-
Smoothing an embedded product in the interior of a three-manifold.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.CollarBand
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model

/-!
# Smoothing an embedded product in the interior

An open embedding of the product of a compact surface with the line into a compact three-manifold
that is a local diffeomorphism near the boundary band becomes one on the whole band
`F × [-1, 1]` after an isotopy of the three-manifold, as homeomorphisms of three-manifolds are
smoothed by isotopies; so every embedded product has the collapse of a band-smooth one, up to
homotopy.

## Main results

* `Manifold3.exists_regular_band`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  [TopologicalSpace F] [T2Space F] [CompactSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [CompactSpace N] in
/-- An embedded product that is a local diffeomorphism on the band over an open set containing the
boundary becomes one on the whole band by an isotopy of the three-manifold that fixes the
boundary. -/
theorem exists_isotopicToId_regular_band {e : F × ℝ → N} (he : IsOpenEmbedding e) {O : Set F}
    (hO : IsOpen O) (hbd : (𝓡∂ 2).boundary F ⊆ O)
    (hreg : ∀ x ∈ O, ∀ t ∈ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ e (x, t)) :
    ∃ T : N ≃ₜ N, Canon.IsIsotopicToIdRel ((𝓡∂ 3).boundary N) T ∧ ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (T ∘ e) (x, t) := by
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨X, _, _, _, _, ιF, hιF, hιFe, hιFr⟩ :=
    Canon.exists_interiorManifold_of_equiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) L
  obtain ⟨Y, _, _, _, _, ιN, hιN, hιNe, hιNr⟩ :=
    Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) N
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  have hint : ∀ p : F × ℝ, p ∈ range ιF ↔ p.1 ∉ (𝓡∂ 2).boundary F := fun p => by
    rw [hιFr, ModelWithCorners.interior_prod, mem_prod,
      ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ)) (M := ℝ),
      ← ModelWithCorners.compl_interior]
    simp
  -- the embedding between the interiors
  have hlift : ∀ y, ∃ z, ιN z = e (ιF y) := fun y => by
    have h := (hint (ιF y)).1 (mem_range_self y)
    rw [← mem_boundary_iff_of_prodLine he, ← ModelWithCorners.compl_interior, notMem_compl_iff,
      ← hιNr] at h
    exact h
  choose g hg using hlift
  have hge : IsOpenEmbedding g := IsOpenEmbedding.of_comp g hιNe
    (show IsOpenEmbedding (ιN ∘ g) by rw [show ιN ∘ g = e ∘ ιF from funext hg]; exact he.comp hιFe)
  let V : TopologicalSpace.Opens Y := ⟨range g, hge.isOpen_range⟩
  let f : X ≃ₜ V := hge.isEmbedding.toHomeomorph
  have hf : ∀ y, (f y : Y) = g y := fun y => rfl
  -- the neighbourhoods of the boundary
  have hbdc : IsClosed ((𝓡∂ 2).boundary F) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := F) (n := ∞) (by simp)
  obtain ⟨O₁, hO₁, hbd₁, hO₁O⟩ := normal_exists_closure_subset hbdc hO hbd
  obtain ⟨O₂, hO₂, hbd₂, hO₂O₁⟩ := normal_exists_closure_subset hbdc hO₁ hbd₁
  have hcpt : ∀ (W : Set F) (a b : ℝ), IsOpen W → (𝓡∂ 2).boundary F ⊆ W →
      IsCompact (ιF ⁻¹' (Wᶜ ×ˢ Icc a b)) := fun W a b hW hbW =>
    hιFe.isInducing.isCompact_preimage' (hW.isClosed_compl.isCompact.prod isCompact_Icc)
      fun p hp => (hint p).2 fun h => hp.1 (hbW h)
  have hK : ιF ⁻¹' (closure O₁ ×ˢ Icc (-1) 1) ⊆ Canon.Smoothing.regularSet f := fun y hy => by
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ (e ∘ ιF) y :=
      (hιF y).comp (K := 𝓡∂ 3) (P := N) (hreg _ (hO₁O hy.1) _ hy.2)
    have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y :=
      (hιN (g y)).of_comp hge.continuous.continuousAt
        (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => hg z))
    exact (V.isLocalDiffeomorph_val (f y)).of_comp f.continuous.continuousAt
      (h2.congr_of_eventuallyEq (Eventually.of_forall hf))
  obtain ⟨φ, hφ, -, hφreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f
    (hcpt O₁ (-1) 1 hO₁ hbd₁) ((isClosed_closure.prod isClosed_Icc).preimage hιFe.continuous) hK
    (U := ιF ⁻¹' ((closure O₂)ᶜ ×ˢ Ioo (-2) 2))
    ((isClosed_closure.isOpen_compl.prod isOpen_Ioo).preimage hιFe.continuous)
    fun y hy => ⟨fun h => hy.1 (hO₂O₁ h), by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hD := hcpt O₂ (-2) 2 hO₂ hbd₂
  have hDA : (ιF ⁻¹' (O₂ᶜ ×ˢ Icc (-2) 2))ᶜ ⊆
      (ιF ⁻¹' ((closure O₂)ᶜ ×ˢ Ioo (-2) 2))ᶜ ∪ ιF ⁻¹' (closure O₁ ×ˢ Icc (-1) 1) := fun y hy =>
    .inl fun h => hy ⟨fun h' => h.1 (subset_closure h'), Ioo_subset_Icc_self h.2⟩
  obtain ⟨T, hT, hTj, hTout⟩ := hφ.exists_extend (he.comp hιFe) hD hDA
  have hfix : (𝓡∂ 3).boundary N ⊆ ((e ∘ ιF) '' (ιF ⁻¹' (O₂ᶜ ×ˢ Icc (-2) 2)))ᶜ := by
    rintro z hz ⟨y, -, rfl⟩
    exact (hint (ιF y)).1 (mem_range_self y) ((mem_boundary_iff_of_prodLine he _).1 hz)
  refine ⟨T, hT.mono (hfix.trans subset_union_left), fun x t ht => ?_⟩
  by_cases hx : x ∈ (𝓡∂ 2).boundary F
  · refine (hreg x (hbd hx) t ht).congr_of_eventuallyEq ?_
    have hcl : IsClosed ((e ∘ ιF) '' (ιF ⁻¹' (O₂ᶜ ×ˢ Icc (-2) 2))) :=
      (hD.image (he.comp hιFe).continuous).isClosed
    have hnot : e (x, t) ∉ (e ∘ ιF) '' (ιF ⁻¹' (O₂ᶜ ×ˢ Icc (-2) 2)) := fun ⟨y, _, h⟩ =>
      (hint (x, t)).1 ⟨y, he.injective h⟩ hx
    filter_upwards [he.continuous.continuousAt.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds hnot)] with p hp
    exact hTout _ hp
  · obtain ⟨y, hy⟩ := (hint (x, t)).2 hx
    have hyreg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ.trans f) y := hφreg (by
      by_cases h : x ∈ O₁
      · exact .inr (by rw [mem_preimage, hy]; exact ⟨subset_closure h, ht⟩)
      · exact .inl (by rw [mem_preimage, hy]; exact ⟨h, ht⟩))
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ ((T ∘ e) ∘ ιF) y := by
      refine ((hyreg.comp (K := 𝓡 3) (P := Y) (V.isLocalDiffeomorph_val _)).comp (K := 𝓡∂ 3)
        (P := N) (hιN _)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      exact (hTj z).trans (hg (φ z)).symm
    exact hy ▸ (hιF y).of_comp_right h1

/-- An embedded product is, up to a homotopy of its collapse, a local diffeomorphism on the
band. -/
theorem exists_regular_band {σ : ℝ → ℝ} (hσ : IsSaturatingProfile σ) {e : F × ℝ → N}
    (he : IsOpenEmbedding e) :
    ∃ (e' : F × ℝ → N) (he' : IsOpenEmbedding e'),
      (∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
        IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ e' (x, t)) ∧
      ContinuousMap.Homotopic ⟨collapseCircle σ e, continuous_collapseCircle hσ he⟩
        ⟨collapseCircle σ e', continuous_collapseCircle hσ he'⟩ := by
  obtain ⟨e₂, he₂, O, hO, hbd, hreg, -, hhom, -⟩ := exists_regular_near_boundary hσ he
  obtain ⟨T, hT, hTreg⟩ := exists_isotopicToId_regular_band he₂ hO hbd hreg
  exact ⟨T ∘ e₂, T.isOpenEmbedding.comp he₂, hTreg,
    hhom.trans (homotopic_collapseCircle_of_isotopicToId hσ he₂ hT)⟩

end Manifold3
