import Canon.Lemmas.FurtherTheory.StolzTeichner.FibreComponents
import Canon.Lemmas.Supergeometry.Line.HalfLine

/-!
# Components of bordisms

The components of the fibres of a bordism are locally constant.

## Main results

* `Supermanifold.LineBordism.exists_components`
-/

open TopologicalSpace Set Filter Topology

noncomputable section

universe u

namespace Supermanifold.LineBordism

variable {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)

/-- The core of a bordism is, locally and on each fibre, connected. -/
theorem isFibrewiseConnected :
    FurtherTheory.IsFibrewiseConnected fun x : B.core => B.family.proj x.1 := by
  rintro ⟨x, hx⟩ N hN
  obtain ⟨c, hc, hxc⟩ := B.family.exists_chart x
  obtain ⟨N', hN', hNN'⟩ := (mem_nhds_subtype _ _ N).1 hN
  obtain ⟨V₀, hV₀, H₀, hH₀, h₀⟩ :=
    Y₀.exists_convex_image B.isIsometry_source B.core_subset_source hc ⟨x, hxc⟩ (.inl rfl)
  obtain ⟨V₁, hV₁, H₁, hH₁, h₁⟩ :=
    Y₁.exists_convex_image B.isIsometry_target B.core_subset_target hc ⟨x, hxc⟩ (.inr rfl)
  have hf : IsOpenEmbedding (c.position B.family.proj) := (B.family.isOpenEmbedding c hc).1
  let f := c.position B.family.proj
  have hfo := hf.isOpenMap.image_mem_nhds (inter_mem (inter_mem h₀ h₁)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hN'
      (mem_interior_iff_mem_nhds.1 (B.isThickening V₀ V₁ hV₀ hV₁ hx)))))
  obtain ⟨V, hV, D, hD, hVD⟩ := mem_nhds_prod_iff.1 hfo
  obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhds_iff.1 hD
  let w₀ := (f ⟨x, hxc⟩).2
  have hgood : ∀ q : c.domain, f q ∈ V ×ˢ Metric.ball w₀ ε → q.1 ∈ N' ∧
      (q.1 ∈ B.core ↔ (f q).2 ∈ H₀ (f q).1 ∩ H₁ (f q).1) := fun q hq => by
    obtain ⟨q', ⟨⟨h₀, h₁⟩, hN, h⟩, hq'⟩ := hVD (prod_mono subset_rfl hεD hq)
    obtain rfl := hf.injective hq'
    refine ⟨hN, fun hq => ⟨?_, ?_⟩, fun hq => ?_⟩
    · by_contra hn
      exact hq (.inl (B.source.image_mono inter_subset_right (h₀.2 hn)))
    · by_contra hn
      exact hq (.inr (B.target.image_mono inter_subset_right (h₁.2 hn)))
    · exact (h.resolve_right fun h => h₁.1 h hq.2).resolve_right fun h => h₀.1 h hq.1
  have hW : Subtype.val '' (f ⁻¹' (V ×ˢ Metric.ball w₀ ε)) ∈ 𝓝 x :=
    c.domain.isOpenEmbedding'.isOpenMap.image_mem_nhds (x := ⟨x, hxc⟩)
      (hf.continuous.continuousAt.preimage_mem_nhds (prod_mem_nhds hV (Metric.ball_mem_nhds _ hε)))
  refine ⟨Subtype.val ⁻¹' (Subtype.val '' (f ⁻¹' (V ×ˢ Metric.ball w₀ ε))),
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW, ?_, ?_⟩
  · rintro q ⟨q', hq', h⟩
    exact hNN' (show q.1 ∈ N' from h ▸ (hgood q' hq').1)
  · filter_upwards [hV, B.isOpenMap_core.image_mem_nhds
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hW)] with t ht hne
    refine ⟨hne, ?_⟩
    have hC := ((isPreconnected_singleton (x := t)).prod ((convex_ball w₀ ε).inter
      ((hH₀ t).inter (hH₁ t))).isPreconnected).preimage_of_isOpenMap hf.injective hf.isOpenMap (by
        rintro ⟨_, w⟩ ⟨rfl, hw⟩
        exact image_subset_range _ _ (hVD ⟨ht, hεD hw.1⟩))
    refine IsInducing.subtypeVal.isPreconnected_image.1 ((congrArg IsPreconnected ?_).mp
      (hC.image _ continuous_subtype_val.continuousOn))
    ext q
    constructor
    · rintro ⟨q', ⟨rfl, hw, hH⟩, rfl⟩
      exact ⟨⟨q'.1, (hgood q' ⟨ht, hw⟩).2.2 hH⟩, ⟨⟨q', ⟨ht, hw⟩, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨q, hq⟩, ⟨⟨q', hq', rfl⟩, rfl⟩, rfl⟩
      exact ⟨q', ⟨rfl, hq'.2, (hgood q' hq').2.1 hq⟩, rfl⟩

/-- Near each parameter the components of the fibres of the core are those of finitely many open
parts of the core. -/
theorem exists_components (s : S.space) : ∃ V : Opens S.space, s ∈ V ∧ ∃ (n : ℕ)
    (κ : LocallyConstant ((fun x : B.core => B.family.proj x) ⁻¹' V) (Fin n)),
      ∀ t ∈ V, ∀ k, IsConnected {x | B.family.proj x.1 = t ∧ κ x = k} :=
  B.isFibrewiseConnected.exists_locallyConstant B.isProperMap_core s

end Supermanifold.LineBordism

end
