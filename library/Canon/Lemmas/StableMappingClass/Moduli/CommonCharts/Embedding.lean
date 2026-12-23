/-
Maps that tend to the inclusion are almost conformal embeddings.
-/
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer

/-!
# Embeddings near the inclusion

Maps of a surface that tend to the inclusion near a compact set are eventually almost conformal
embeddings of a neighbourhood of this set.

## Main results

* `StableMappingClass.Moduli.TendsToInclusion.exists_nhds_image`: the maps are locally onto.
* `StableMappingClass.Moduli.exists_isOpen_injOn`: the maps are embeddings.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {E : Type*}
  [TopologicalSpace E] {i : X → E} {j : ∀ a, Y a → E} {h : ∀ a, X → Y a}

namespace TendsToInclusion

variable {x : X}

/-- The maps are injective near the point. -/
theorem eventually_eq_of_apply_eq (H : TendsToInclusion l i j h x) :
    ∀ᶠ p in l ×ˢ 𝓝 (x, x), h p.1 p.2.1 = h p.1 p.2.2 → p.2.1 = p.2.2 := by
  obtain ⟨O, u, z, φ, -, hx, hT⟩ := H.exists_chart
  have h1 : Tendsto (fun p : α × X × X => (p.1, z p.2.1, z p.2.2)) (l ×ˢ 𝓝 (x, x))
      (l ×ˢ 𝓝 (z x, z x)) := by
    have h2 := (z.continuousAt hx).tendsto
    rw [nhds_prod_eq, nhds_prod_eq]
    exact tendsto_fst.prodMk ((h2.prodMap h2).comp tendsto_snd)
  filter_upwards [h1.eventually hT.eventually_eq_of_apply_eq, tendsto_snd.eventually
    (prod_mem_nhds (z.open_source.mem_nhds hx) (z.open_source.mem_nhds hx))] with p hp hz he
  simp only [z.left_inv hz.1, z.left_inv hz.2] at hp
  exact z.injOn hz.1 hz.2 (hp (congrArg (φ p.1) he))

/-- **The maps are onto** the points near the given one. -/
theorem exists_nhds_image (H : TendsToInclusion l i j h x) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ O ∈ 𝓝 (i x), ∀ᶠ a in l, ∀ y, j a y ∈ O → y ∈ h a '' N := by
  obtain ⟨O, u, z, φ, hc, hx, hT⟩ := H.exists_chart
  have hz : Tendsto z.symm (𝓝 (z x)) (𝓝 x) := by
    simpa [z.left_inv hx] using (z.continuousAt_symm (z.map_source hx)).tendsto
  have hO : O ∈ 𝓝 (i x) := hc.isOpen.mem_nhds (hc.mem_of_mem x hx)
  obtain ⟨pa, ha, W, hW, h1⟩ := eventually_prod_iff.1 ((H.tendsto.comp
    (tendsto_fst.prodMk (hz.comp tendsto_snd))).eventually hO)
  obtain ⟨qa, hb, V, hV, h2⟩ :=
    eventually_prod_iff.1 (hT.eventually_exists_apply_eq (inter_mem hW (hz hN)))
  have hu : ContinuousAt u (i x) := hc.continuousOn.continuousAt hO
  refine ⟨O ∩ u ⁻¹' V, inter_mem hO (hu.preimage_mem_nhds (hc.apply_eq x hx ▸ hV)), ?_⟩
  filter_upwards [ha, hb, hc.eventually_chart] with a ha hb ⟨_, hs, hφ⟩ y hy
  have hys : y ∈ (φ a).source := hs ▸ hy.1
  obtain ⟨w, ⟨hw, hwN⟩, he⟩ := h2 hb (y := φ a y) (by rw [hφ y hys]; exact hy.2)
  exact ⟨_, hwN, (φ a).injOn (hs ▸ h1 ha hw) hys he⟩

variable [RiemannSurface X] [∀ a, RiemannSurface (Y a)]

/-- **The maps are continuously differentiable and almost conformal** near the point. -/
theorem eventually_contMDiffAt (H : TendsToInclusion l i j h x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in l ×ˢ 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h p.1) p.2 ∧
      HasDilatationLE (h p.1) {p.2} ε := by
  obtain ⟨O, u, z, φ, hc, hx, hT⟩ := H.exists_chart
  have hzx := (z.continuousAt hx).tendsto
  have h1 : Tendsto (fun p : α × X => (p.1, z p.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (z x)) :=
    tendsto_fst.prodMk (hzx.comp tendsto_snd)
  filter_upwards [h1.eventually (hT.contDiffAt.and (hT.eventually_hasDilatationLE hε)),
    eventually_prod_eventually_nhds (H.tendsto (hc.isOpen.mem_nhds (hc.mem_of_mem x hx))),
    tendsto_fst.eventually hc.eventually_chart,
    tendsto_snd.eventually (z.open_source.eventually_mem hx)] with ⟨a, x'⟩ ⟨hp1, hp2⟩ hO hφ hx'
  have hs : ∀ y, j a y ∈ O → y ∈ (φ a).source := fun y hy => hφ.2.1 ▸ hy
  have key := contMDiffAt_hasDilatationLE_of_coordinates (π := z.symm) (π' := (φ a).symm)
    (A := fun w => φ a (h a (z.symm w))) (h := h a) (x := z x') (ε := ε)
    ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).mdifferentiableOn (by simp))
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ.1).mdifferentiableOn (by simp))
    (z.map_source hx') ?_ hp1.contMDiffAt ?_ hp2
  · rwa [z.left_inv hx'] at key
  · simp only [z.left_inv hx']
    exact (φ a).map_source (hs _ hO.self_of_nhds)
  · have h2 : Tendsto z.symm (𝓝 (z x')) (𝓝 x') := by
      simpa [z.left_inv hx'] using (z.continuousAt_symm (z.map_source hx')).tendsto
    exact (h2.eventually hO).mono fun w hw => ((φ a).left_inv (hs _ hw)).symm

end TendsToInclusion

variable [RiemannSurface X] [∀ a, RiemannSurface (Y a)] [T2Space E]

/-- **Maps that tend to the inclusion are embeddings** of a neighbourhood of a compact set. -/
theorem exists_isOpen_injOn {K : Set X} (hK : IsCompact K)
    (hh : ∀ x ∈ K, TendsToInclusion l i j h x) (hi : InjOn i K) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ a in l, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h a) U ∧ InjOn (h a) U ∧
      HasDilatationLE (h a) U ε := by
  have h1 : ∀ᶠ p in l ×ˢ 𝓝ˢ K, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h p.1) p.2 ∧
      HasDilatationLE (h p.1) {p.2} ε := by
    simp only [hK.prod_nhdsSet_eq_biSup, eventually_iSup]
    exact fun x hx => (hh x hx).eventually_contMDiffAt hε
  have h2 : ∀ᶠ p in l ×ˢ 𝓝ˢ (K ×ˢ K), h p.1 p.2.1 = h p.1 p.2.2 → p.2.1 = p.2.2 := by
    simp only [(hK.prod hK).prod_nhdsSet_eq_biSup, eventually_iSup]
    rintro ⟨x, x'⟩ ⟨hx, hx'⟩
    by_cases he : i x = i x'
    · obtain rfl : x = x' := hi hx hx' he
      exact (hh x hx).eventually_eq_of_apply_eq
    obtain ⟨N, N', hN, hN', hxN, hxN', hd⟩ := t2_separation he
    have h3 := (hh x hx).tendsto.comp
      ((tendsto_fst (f := l)).prodMk (tendsto_snd (g := 𝓝 (x, x'))).fst_nhds)
    have h4 := (hh x' hx').tendsto.comp
      ((tendsto_fst (f := l)).prodMk (tendsto_snd (g := 𝓝 (x, x'))).snd_nhds)
    filter_upwards [h3 (hN.mem_nhds hxN), h4 (hN'.mem_nhds hxN')] with p hp hp' heq
    exact (disjoint_left.1 hd hp (by rw [Function.comp_apply, heq]; exact hp')).elim
  obtain ⟨pa, ha, V, hV, h1⟩ := eventually_prod_iff.1 h1
  obtain ⟨qa, hb, V', hV', h2⟩ := eventually_prod_iff.1 h2
  rw [hK.nhdsSet_prod_eq hK] at hV'
  obtain ⟨V'', hV'', h3⟩ := eventually_prod_self_iff'.1 hV'
  obtain ⟨U, hU, hKU, hUV⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hV hV'')
  refine ⟨U, hU, hKU, ?_⟩
  filter_upwards [ha, hb] with a ha hb
  exact ⟨fun x hx => (h1 ha (hUV hx).1).1.contMDiffWithinAt,
    fun x hx x' hx' => h2 (x := a) hb (y := (x, x')) (h3 _ (hUV hx).2 _ (hUV hx').2),
    fun x hx => (h1 ha (hUV hx).1).2 x rfl⟩

end StableMappingClass.Moduli
