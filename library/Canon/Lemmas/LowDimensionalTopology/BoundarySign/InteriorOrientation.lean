/-
Orientations of an open subspace given by a relative cycle.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.CycleOrientation

/-!
# Orientations given by relative cycles

A chain whose boundary avoids a connected open subspace of manifold points, and which generates
the local homology at one of its points, orients that subspace: at each point the orientation is
the class of the chain.

## Main results

* `LowDimensionalTopology.BoundarySign.exists_isOrientation_of_relativeCycle`.
-/

open AlgebraicTopology Set Topology

namespace LowDimensionalTopology.BoundarySign

/-- **A relative cycle that generates at one point orients the open subspace.** -/
theorem exists_isOrientation_of_relativeCycle {M I : Type} [TopologicalSpace M]
    [TopologicalSpace I] [T2Space M] [PreconnectedSpace I] {n : ℕ} (hn : n ≠ 0) {ι : C(I, M)}
    (hι : IsOpenEmbedding ι)
    (hchart : ∀ y : I, ∃ e : OpenPartialHomeomorph I (EuclideanSpace ℝ (Fin n)), y ∈ e.source)
    {z : singularChain M n}
    (hz : ∀ y, singularChainBoundary M n z ∈ singularChainsIn M {ι y}ᶜ (n - 1)) {p : I}
    (hp : ∀ c : singularChain M n, singularChainBoundary M n c ∈
      singularChainsIn M {ι p}ᶜ (n - 1) → ∃ m : ℤ, HomologousRel {ι p}ᶜ c (m • z)) :
    ∃ O : singularChain I n → I → Prop, IsOrientation O ∧
      MapsOrientation ι O fun c x => HomologousRel {x}ᶜ c z := by
  have := hι.isEmbedding.t2Space
  let S : I → Prop := fun y => ∀ c : singularChain M n, singularChainBoundary M n c ∈
    singularChainsIn M {ι y}ᶜ (n - 1) → ∃ m : ℤ, HomologousRel {ι y}ᶜ c (m • z)
  have himg : ∀ y, ι '' {y} = {ι y} := fun y => image_singleton
  have hclosed : ∀ y, IsClosed (ι '' {y}) := fun y => by rw [himg]; exact isClosed_singleton
  have hpush : ∀ {y} {c c' : singularChain I n}, HomologousRel {y}ᶜ c c' →
      HomologousRel {ι y}ᶜ (singularChainPush n ι c) (singularChainPush n ι c') :=
    fun {y} _ _ h => by simpa only [himg] using h.singularChainPush_compl hι.injective
  have hbd : ∀ {y} {c : singularChain I n}, singularChainBoundary I n c ∈
      singularChainsIn I {y}ᶜ (n - 1) →
      singularChainBoundary M n (singularChainPush n ι c) ∈
        singularChainsIn M {ι y}ᶜ (n - 1) := fun {y c} h => by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn (n - 1) ι (T := {ι y}ᶜ)
      (fun x (hx : x ∈ ({y}ᶜ : Set I)) hx' => hx (hι.injective hx')) h
  -- near every point the relative cycle is one multiple of the class of a chart
  have key : ∀ x, ∃ (e : OpenPartialHomeomorph I (EuclideanSpace ℝ (Fin n))) (a : ℤ),
      x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ (S y ↔ (a = 1 ∨ a = -1)) ∧
        ∃ z₀, IsOrientationCycleAt (⇑e) z₀ y ∧
          HomologousRel {ι y}ᶜ z (a • singularChainPush n ι z₀) := by
    intro x
    obtain ⟨e, hx⟩ := hchart x
    obtain ⟨U, hU, hUe, z₀, hz₀, h₀⟩ :=
      exists_nhds_isOrientationCycleAt_of_eqOn (π := ⇑e) hx fun _ _ => rfl
    obtain ⟨c₀, hc₀, hzc₀⟩ := exists_homologousRel_singularChainPush hι (hclosed x) z
      (by rw [himg]; exact hz x)
    rw [himg] at hzc₀
    obtain ⟨a, ha⟩ := (h₀ x (mem_of_mem_nhds hU)).1.exists_homologousRel_zsmul hn c₀ hc₀
    have hax : HomologousRel {ι x}ᶜ z (a • singularChainPush n ι z₀) :=
      hzc₀.trans (by simpa only [map_smul] using hpush ha)
    refine ⟨e, a, hx, ?_⟩
    filter_upwards [hU, ι.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_setOf_homologousRel_compl_singleton z (a • singularChainPush n ι z₀)).mem_nhds
        hax)] with y hy hya
    refine ⟨hUe hy, ⟨fun hS => ?_, fun h c hc => ?_⟩, z₀, (h₀ y hy).1, hya⟩
    · obtain ⟨b, hb⟩ := hS (singularChainPush n ι z₀) (hbd (singularChainsIn_mono
        (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ hz₀))
      have h1 : HomologousRel {ι y}ᶜ (singularChainPush n ι z₀)
          (singularChainPush n ι ((b * a) • z₀)) := by
        rw [map_smul, mul_smul]
        exact hb.trans (hya.zsmul b)
      have h2 : HomologousRel {y}ᶜ ((1 - b * a) • z₀) 0 := by
        refine homologousRel_compl_of_singularChainPush hι (hclosed y) ?_
        rw [himg, sub_smul, one_smul, map_sub]
        exact h1.symm.sub_zero
      have h3 := (h₀ y hy).1.eq_zero_of_homologousRel_zsmul hn h2
      exact Int.eq_one_or_neg_one_of_mul_eq_one (v := b) (by linarith)
    · obtain ⟨c', hc', hcc'⟩ := exists_homologousRel_singularChainPush hι (hclosed y) c
        (by rw [himg]; exact hc)
      rw [himg] at hcc'
      obtain ⟨k, hk⟩ := (h₀ y hy).1.exists_homologousRel_zsmul hn c' hc'
      refine ⟨k * a, hcc'.trans ((show HomologousRel {ι y}ᶜ (singularChainPush n ι c')
        (k • singularChainPush n ι z₀) by simpa only [map_smul] using hpush hk).trans ?_)⟩
      have h2 := (hya.zsmul (k * a)).symm
      rwa [smul_smul, mul_assoc, (Int.isUnit_mul_self (Int.isUnit_iff.2 h)), mul_one] at h2
  -- so it generates everywhere
  have hall : ∀ x, S x := by
    have hloc : IsLocallyConstant S := (IsLocallyConstant.iff_eventually_eq S).2 fun x => by
      obtain ⟨e, a, hx, h⟩ := key x
      have hxiff := h.self_of_nhds.2.1
      filter_upwards [h] with y hy
      exact propext (hy.2.1.trans hxiff.symm)
    exact fun x => (hloc.apply_eq_of_preconnectedSpace x p).mpr hp
  refine ⟨fun c y => HomologousRel {ι y}ᶜ (singularChainPush n ι c) z, fun x => ?_,
    fun c y h => h⟩
  obtain ⟨e, a, hx, h⟩ := key x
  have ha : a = 1 ∨ a = -1 := (h.self_of_nhds.2.1).1 (hall x)
  -- a chart in which the relative cycle is the positive class
  obtain ⟨e', hxe', he', hrep⟩ : ∃ e' : OpenPartialHomeomorph I (EuclideanSpace ℝ (Fin n)),
      x ∈ e'.source ∧ e'.source = e.source ∧ ∀ y ∈ e.source, ∀ z₀,
        IsOrientationCycleAt (⇑e) z₀ y → IsOrientationCycleAt (⇑e') (a • z₀) y := by
    rcases ha with rfl | rfl
    · exact ⟨e, hx, rfl, fun y _ z₀ h0 => by rwa [one_smul]⟩
    · obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg hn
      exact ⟨e.transHomeomorph R.toHomeomorph, hx, rfl, fun y hy z₀ h0 =>
        (isOrientationCycleAt_transHomeomorph_iff_neg hRR hdet hy _).2 (by simpa using h0)⟩
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 h
  refine ⟨e'.restr V, ⟨hxe', by rwa [hVo.interior_eq]⟩, fun y hy c => ?_⟩
  obtain ⟨hye, -, z₀, h0, h1⟩ := hV y (interior_subset hy.2)
  have hzy := hrep y hye z₀ h0
  rw [← map_smul] at h1
  refine ⟨fun hc => hzy.of_homologousRel (HomologousRel.of_sub ?_), fun hc => ?_⟩
  · refine homologousRel_compl_of_singularChainPush hι (hclosed y) ?_
    rw [himg, map_sub]
    exact (hc.trans h1).symm.sub_zero
  · exact (hpush (hc.homologousRel hzy)).trans h1.symm

end LowDimensionalTopology.BoundarySign
