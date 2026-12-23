/-
Bounded cocycles on Seifert fibred spaces vanish on relative cycles.
-/
import Canon.Lemmas.Manifold3.SeifertVolume.Tubes
import Canon.Lemmas.SingularHomology.Bounded.Descent
import Canon.Lemmas.SingularHomology.Bounded.Duality
import Canon.Lemmas.SingularHomology.Bounded.SmallCycles
import Canon.Lemmas.Topology.PlanarOrderCover
import Mathlib.Topology.UniformSpace.Compact

/-!
# Seifert fibred spaces have simplicial volume zero

In a compact Seifert fibred space the preimages of a cover of the space of fibres without four
common points, with standard neighbourhoods at two further scales, satisfy the hypotheses of the
descent.  So a bounded 3-cocycle vanishing on the boundary kills every relative cycle, and the
simplicial volume is zero.

Route: Gromov's vanishing theorem for amenable covers of small multiplicity, in the elementary
form of a double complex of bounded cochains with nested tubes.

## Main results

* `Manifold3.SeifertFibration.linearCombination_eq_zero`: bounded cocycles kill relative cycles.
* `Manifold3.SeifertFibration.simplicialVolume_eq_zero`: the volume is zero.
-/

noncomputable section

open Set Topology Uniformity SingularSubdivision
open scoped SetRel

universe u

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [CompactSpace M]

omit [CompactSpace M] in
/-- One scale: at a given entourage every point has a standard neighbourhood inside a ball, and a
finer symmetric entourage puts every small ball into one of them. -/
theorem SeifertFibration.exists_scale (S : SeifertFibration M) [CompactSpace (Quotient S.fibres)]
    [T2Space (Quotient S.fibres)] {V : SetRel (Quotient S.fibres) (Quotient S.fibres)}
    (hV : V ∈ @uniformity (Quotient S.fibres) uniformSpaceOfCompactR1) :
    ∃ (T : Quotient S.fibres → Set (Quotient S.fibres))
      (V' : SetRel (Quotient S.fibres) (Quotient S.fibres)),
      V' ∈ @uniformity (Quotient S.fibres) uniformSpaceOfCompactR1 ∧ V'.IsSymm ∧
      (∀ x, HasBoundedPrimitives (S.fibreMk ⁻¹' T x) (TopManifold.boundary 3 M) ∧
        T x ×ˢ T x ⊆ V) ∧
      ∀ b, ∃ x, UniformSpace.ball b V' ⊆ T x := by
  let : UniformSpace (Quotient S.fibres) := uniformSpaceOfCompactR1
  obtain ⟨W, hW, hWs, hWV⟩ := comp_symm_of_uniformity hV
  have h : ∀ b : Quotient S.fibres, ∃ T ∈ 𝓝 b,
      HasBoundedPrimitives (S.fibreMk ⁻¹' T) (TopManifold.boundary 3 M) ∧ T ×ˢ T ⊆ V := by
    intro b
    obtain ⟨T, hT, hTW, hp⟩ := S.exists_hasBoundedPrimitives_preimage (b := b)
      (UniformSpace.ball_mem_nhds b hW)
    exact ⟨T, hT, hp, fun ⟨x, y⟩ ⟨hx, hy⟩ =>
      hWV (SetRel.prodMk_mem_comp (hWs (hTW hx)) (hTW hy))⟩
  choose T hT hp hTV using h
  obtain ⟨V₀, hV₀, hsub⟩ := lebesgue_number_lemma (isCompact_univ (X := Quotient S.fibres))
    (U := fun b => interior (T b)) (fun b => isOpen_interior)
    fun b _ => mem_iUnion.2 ⟨b, mem_interior_iff_mem_nhds.2 (hT b)⟩
  refine ⟨T, SetRel.symmetrize V₀, symmetrize_mem_uniformity hV₀, inferInstance,
    fun x => ⟨hp x, hTV x⟩, fun b => ?_⟩
  obtain ⟨x, hx⟩ := hsub b (mem_univ b)
  exact ⟨x, fun y hy => interior_subset (hx (SetRel.symmetrize_subset_self hy))⟩

/-- A bounded 3-cocycle of a compact Seifert fibred space that vanishes on the boundary kills
every relative cycle. -/
theorem SeifertFibration.linearCombination_eq_zero (S : SeifertFibration M)
    (f : C(Splx 3, M) → ℝ) (hf : IsBoundedRel (TopManifold.boundary 3 M) f)
    (hcyc : ∀ σ, cobdry M 3 f σ = 0) (c : SChain M 3)
    (hc : ∀ τ ∈ (sbdry M 2 c).support, range τ ⊆ TopManifold.boundary 3 M) :
    Finsupp.linearCombination ℤ f c = 0 := by
  classical
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) := ⟨by
    rw [← S.fibreMk_surjective.range_eq]
    exact isCompact_range S.continuous_fibreMk⟩
  let : UniformSpace (Quotient S.fibres) := uniformSpaceOfCompactR1
  -- three scales
  obtain ⟨T₁, V₁, hV₁, hV₁s, hT₁, hball₁⟩ := S.exists_scale Filter.univ_mem
  obtain ⟨W₁, hW₁, hW₁s, hW₁V⟩ := comp_symm_of_uniformity hV₁
  obtain ⟨T₂, V₂, hV₂, hV₂s, hT₂, hball₂⟩ := S.exists_scale hW₁
  obtain ⟨W₂, hW₂, hW₂s, hW₂V⟩ := comp_symm_of_uniformity hV₂
  obtain ⟨T₃, V₃, hV₃, hV₃s, hT₃, hball₃⟩ := S.exists_scale hW₂
  obtain ⟨W₀, hW₀, hW₀s, hW₀V⟩ := comp_symm_of_uniformity
    (Filter.inter_mem hV₃ (Filter.inter_mem hW₂ hW₁))
  -- the cover
  obtain ⟨m, U, hU, hUcover, hU4⟩ := exists_open_refinement_no_four_of_planar
    (fun b => S.exists_isCompact_planar b) (fun b => UniformSpace.ball b W₀)
    fun b => UniformSpace.ball_mem_nhds b hW₀
  have hsmall : ∀ a, ∀ x ∈ U a, ∀ y ∈ U a, (x, y) ∈ V₃ ∧ (x, y) ∈ W₂ ∧ (x, y) ∈ W₁ := by
    intro a x hx y hy
    obtain ⟨b, hb⟩ := (hU a).2
    exact hW₀V (SetRel.prodMk_mem_comp (hW₀s (hb hx)) (hb hy))
  choose t₃ ht₃ using hball₃
  choose t₂ ht₂ using hball₂
  choose t₁ ht₁ using hball₁
  rcases isEmpty_or_nonempty M with hM | hM
  · have : c = 0 := Finsupp.ext fun σ => (hM.false (σ (stdSimplex.vertex 0))).elim
    rw [this, map_zero]
  have hB : Nonempty (Quotient S.fibres) := hM.map S.fibreMk
  let pt : Set (Quotient S.fibres) → Quotient S.fibres := fun s => Classical.epsilon (· ∈ s)
  have hpt : ∀ {s : Set (Quotient S.fibres)}, s.Nonempty → pt s ∈ s := fun h =>
    Classical.epsilon_spec h
  let U' : Fin m → Set M := fun a => S.fibreMk ⁻¹' U a
  let A₃ : Fin m → Fin m → Fin m → Set (Quotient S.fibres) := fun a b d =>
    T₃ (t₃ (pt (U a ∩ U b ∩ U d)))
  let A₂ : Fin m → Fin m → Set (Quotient S.fibres) := fun a b => T₂ (t₂ (pt (U a ∩ U b)))
  let A₁ : Fin m → Set (Quotient S.fibres) := fun a => T₁ (t₁ (pt (U a)))
  -- the sets of the middle scale are near the intersections
  have h₃ : ∀ a b d, (U a ∩ U b ∩ U d).Nonempty → U a ∩ U b ∩ U d ⊆ A₃ a b d ∧
      ∀ z ∈ A₃ a b d, (pt (U a ∩ U b ∩ U d), z) ∈ W₂ := by
    intro a b d hne
    have hp := hpt hne
    refine ⟨fun y hy => ht₃ _ (hsmall a _ hp.1.1 y hy.1.1).1, fun z hz => ?_⟩
    exact (hT₃ _).2 ⟨ht₃ _ (hsmall a _ hp.1.1 _ hp.1.1).1, hz⟩
  have h₂ : ∀ a b, (U a ∩ U b).Nonempty → U a ∩ U b ⊆ A₂ a b ∧
      ∀ z ∈ A₂ a b, (pt (U a ∩ U b), z) ∈ W₁ := by
    intro a b hne
    have hp := hpt hne
    have hmem : ∀ y ∈ U a, y ∈ A₂ a b := fun y hy => ht₂ _ (hW₂V
      (SetRel.prodMk_mem_comp (hsmall a _ hp.1 _ hp.1).2.1 (hsmall a _ hp.1 y hy).2.1))
    exact ⟨fun y hy => hmem y hy.1, fun z hz => (hT₂ _).2 ⟨hmem _ hp.1, hz⟩⟩
  have hA₃A₂ : ∀ a b d i j, (U a ∩ U b ∩ U d).Nonempty → U a ∩ U b ∩ U d ⊆ U i ∩ U j →
      A₃ a b d ⊆ A₂ i j := by
    intro a b d i j hne hsub z hz
    have hp := hsub (hpt hne)
    exact ht₂ _ (hW₂V (SetRel.prodMk_mem_comp
      (hsmall i _ (hpt ⟨_, hp⟩).1 _ hp.1).2.1 ((h₃ a b d hne).2 z hz)))
  have hA₂A₁ : ∀ a b i, (U a ∩ U b).Nonempty → U a ∩ U b ⊆ U i → A₂ a b ⊆ A₁ i := by
    intro a b i hne hsub z hz
    have hp := hsub (hpt hne)
    exact ht₁ _ (hW₁V (SetRel.prodMk_mem_comp
      (hsmall i _ (hpt ⟨_, hp⟩) _ hp).2.2 ((h₂ a b hne).2 z hz)))
  have hlift : ∀ {s : Set (Quotient S.fibres)} {t : Set M}, t ⊆ S.fibreMk ⁻¹' s → t.Nonempty →
      s.Nonempty := fun h ⟨x, hx⟩ => ⟨_, h hx⟩
  obtain ⟨G, hG, hGf⟩ := exists_cobdry_eq_of_isSmall (A := TopManifold.boundary 3 M) U'
    (fun a => S.fibreMk ⁻¹' A₁ a) (fun a b => S.fibreMk ⁻¹' A₂ a b)
    (fun a b d => S.fibreMk ⁻¹' A₃ a b d)
    (fun a => ⟨(hT₁ _).1, fun x hx => by
      have hp := hpt (s := U a) ⟨_, hx⟩
      exact ht₁ _ (hW₁V (SetRel.prodMk_mem_comp (hsmall a _ hp _ hp).2.2
        (hsmall a _ hp _ hx).2.2))⟩)
    (fun a b _ hne => ⟨(hT₂ _).1,
      fun x hx => (h₂ a b (hlift (fun _ => id) hne)).1 hx,
      fun x hx => ⟨hA₂A₁ a b a (hlift (fun _ => id) hne) inter_subset_left hx,
        hA₂A₁ a b b (hlift (fun _ => id) hne) inter_subset_right hx⟩⟩)
    (fun a b d _ _ hne => ⟨(hT₃ _).1,
      fun x hx => (h₃ a b d (hlift (fun _ => id) hne)).1 hx,
      fun x hx => ⟨⟨hA₃A₂ a b d a b (hlift (fun _ => id) hne) inter_subset_left hx,
        hA₃A₂ a b d a d (hlift (fun _ => id) hne) (fun _ h => ⟨h.1.1, h.2⟩) hx⟩,
        hA₃A₂ a b d b d (hlift (fun _ => id) hne) (fun _ h => ⟨h.1.2, h.2⟩) hx⟩⟩)
    (fun a b d i hba hdb hid => by
      change S.fibreMk ⁻¹' (U a ∩ U b ∩ U d ∩ U i) = ∅
      rw [hU4 a b d i hba hdb hid, preimage_empty])
    f hf hcyc
  refine linearCombination_eq_zero_of_isSmall (𝒰 := range U') ?_ hf.eq_zero hcyc hG ?_ c hc
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hUcover.symm.subset (mem_univ (S.fibreMk x)))
    refine mem_biUnion (mem_range_self a) ?_
    rw [((hU a).1.preimage S.continuous_fibreMk).interior_eq]
    exact ha
  · rintro σ ⟨_, ⟨a, rfl⟩, hσ⟩
    exact hGf σ ⟨a, hσ⟩

/-- **A compact Seifert fibred space has simplicial volume zero.** -/
theorem SeifertFibration.simplicialVolume_eq_zero (S : SeifertFibration M)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.manifoldBoundary 3 M)ᶜ) :
    TopManifold.simplicialVolume μ = 0 := by
  unfold TopManifold.simplicialVolume
  refine le_antisymm (Real.sInf_nonpos ?_) (Real.sInf_nonneg ?_) <;>
    rintro r ⟨c₀, hc₀, -, rfl⟩
  · exact (gromovNorm_changeCoeff_eq_zero S.linearCombination_eq_zero c₀ hc₀).le
  · exact (gromovNorm_changeCoeff_eq_zero S.linearCombination_eq_zero c₀ hc₀).ge

end Manifold3
