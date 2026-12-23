import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried

/-!
# Ribbon graphs carried through images

A map that carries a graph onto another carries it on through an immersion, and a composite that
carries a graph carries its image under the first map by the second.

## Main results

* `Canon.EmbeddedRibbonGraph.IsCarriedBy.comp_map`
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.map_source`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
  {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}
  {T'' : EmbeddedRibbonGraph κ Coupon K P}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- A carried graph is carried on through a smooth injective immersion. -/
theorem IsCarriedBy.comp_map {f : M → N} {g : N → P} (hg : ContMDiff J K ∞ g)
    (hginj : Function.Injective g) (hgi : ∀ y, Function.Injective (mfderiv J K g y))
    (hf : ∀ x ∈ T.image, MDifferentiableAt I J f x) (h : IsCarriedBy f T T') :
    IsCarriedBy (g ∘ f) T (T'.map hg hginj hgi) := by
  obtain ⟨eL, eE, eC, hL, hE, hC, hc, hl, he⟩ := h
  have hs : ∀ (e : T.Strand) (e' : T'.Strand) (ρ : ℝ → ℝ) (S : Set ℝ)
      (F : ℝ × ℝ → TangentBundle J N), MapsTo ρ (T.domain e) (T'.domain e') → S ⊆ T.domain e →
      CarriesStrand f T T' e e' ρ S F →
      CarriesStrand (g ∘ f) T (T'.map hg hginj hgi) e e' ρ S (tangentMap J K g ∘ F) := by
    rintro e e' ρ S F hρ hS ⟨hcur, hsm, hind, hends, hfix⟩
    refine ⟨fun t ht => ?_, ?_, fun u hu t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩,
      fun u hu t ht => ?_⟩
    · exact (congrArg g (hcur t ht)).trans (T'.curve_map hg hginj hgi e' _).symm
    · exact (hg.contMDiff_tangentMap (by simp)).comp_contMDiffOn hsm
    · exact (congrArg g (hind u hu t ht).1).trans (T'.curve_map hg hginj hgi e' _).symm
    · obtain ⟨hp, hli⟩ := hind u hu t ht
      show LinearIndependent ℝ ![(T'.map hg hginj hgi).velocity e' (ρ t),
        (differential J K g (F (u, t)).proj (F (u, t)).2 : E'')]
      rw [T'.velocity_map hg hginj hgi e' (hρ ht), hp]
      exact linearIndependent_differential (I := J) (J := K) (v := (T'.velocity e' (ρ t) : E'))
        (c := 1) (hgi _) (one_smul ℝ _).symm hli
    · obtain ⟨hp, -⟩ := hind 0 (by simp) t ht
      show (differential J K g (F (0, t)).proj (F (0, t)).2 : E'') =
        differential I K (g ∘ f) (T.curve e t) (T.band e t).2
      have hm : T.curve e t ∈ T.image := .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
      rw [hp, (hends t ht).1, differential, differential, differential,
        mfderiv_comp _ (hg.mdifferentiableAt (by simp)) (hf _ hm), hcur t ht]
      rfl
    · obtain ⟨hp, -⟩ := hind 1 (by simp) t ht
      show (differential J K g (F (1, t)).proj (F (1, t)).2 : E'') = _
      rw [hp, (hends t ht).2, T'.band_map hg hginj hgi e' (ρ t)]
      rfl
    · obtain ⟨a, ha, e₁⟩ := hfix u hu t ht
      refine ⟨a, ha, ?_⟩
      show (differential J K g (F (u, t)).proj (F (u, t)).2 : E'') =
        a • differential J K g (F (0, t)).proj (F (0, t)).2
      rw [(hind u hu t (hS ht)).1, (hind 0 (by simp) t (hS ht)).1, e₁]
      exact map_smul _ _ _
  refine ⟨eL, eE, eC, hL, hE, hC, fun c => ?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨ρ, hρ, hb, hfix, hp⟩ := hc c
    exact ⟨ρ, hρ, hb, hfix, fun p hpI => congrArg g (hp p hpI)⟩
  · obtain ⟨ρ, F, hF, hper⟩ := hl j
    exact ⟨ρ, _, hs _ _ _ _ _ (mapsTo_univ _ _) (empty_subset _) hF,
      fun u t => congrArg (tangentMap J K g) (hper u t)⟩
  · obtain ⟨ρ, F, hF⟩ := he j
    exact ⟨ρ, _, hs _ _ _ _ _ (fun x hx => ρ.mem_Icc hx)
      (show ({0, 1} : Set ℝ) ⊆ Icc 0 1 by rintro x (rfl | rfl) <;> simp) hF⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- A graph carried by a composite has its image under the first map carried by the second. -/
theorem IsCarriedBy.map_source {f : M → N} {g : N → P} (hf : ContMDiff I J ∞ f)
    (hfinj : Function.Injective f) (hfi : ∀ x, Function.Injective (mfderiv I J f x))
    (hg : ∀ x ∈ T.image, MDifferentiableAt J K g (f x)) (h : IsCarriedBy (g ∘ f) T T'') :
    IsCarriedBy g (T.map hf hfinj hfi) T'' := by
  obtain ⟨eL, eE, eC, hL, hE, hC, hc, hl, he⟩ := h
  have hs : ∀ (e : T.Strand) (e' : T''.Strand) (ρ : ℝ → ℝ) (S : Set ℝ)
      (F : ℝ × ℝ → TangentBundle K P),
      CarriesStrand (g ∘ f) T T'' e e' ρ S F →
      CarriesStrand g (T.map hf hfinj hfi) T'' e e' ρ S F := by
    rintro e e' ρ S F ⟨hcur, hsm, hind, hends, hfix⟩
    have hdom : (T.map hf hfinj hfi).domain e = T.domain e := by rcases e with i | i <;> rfl
    refine ⟨fun t ht => ?_, hdom.symm ▸ hsm, fun u hu t ht => hind u hu t (hdom ▸ ht),
      fun t ht => ⟨?_, (hends t (hdom ▸ ht)).2⟩, hfix⟩
    · rw [T.curve_map hf hfinj hfi e t]
      exact hcur t (hdom ▸ ht)
    · have hm : T.curve e t ∈ T.image := .inl (mem_iUnion.2 ⟨e, t, hdom ▸ ht, rfl⟩)
      rw [(hends t (hdom ▸ ht)).1, T.band_map hf hfinj hfi e t, T.curve_map hf hfinj hfi e t,
        differential, differential, mfderiv_comp _ (hg _ hm) (hf.mdifferentiableAt (by simp))]
      rfl
  refine ⟨eL, eE, eC, hL, hE, hC, fun c => ?_, fun j => ?_, fun j => ?_⟩
  · exact hc c
  · obtain ⟨ρ, F, hF, hper⟩ := hl j
    exact ⟨ρ, F, hs _ _ _ _ _ hF, hper⟩
  · obtain ⟨ρ, F, hF⟩ := he j
    exact ⟨ρ, F, hs _ _ _ _ _ hF⟩

end Canon.EmbeddedRibbonGraph

end
