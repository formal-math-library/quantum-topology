/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Surface.EdgeGluingWall

/-!
# The two sections of an edge gluing

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of a punctured bordered surface `S₀`
(`Surface.IsEdgeGluing`).  Every point of `S` off the seam `pr '' a` has one preimage, and a
point of the seam has two, one on `a` and one on `b`.  So `pr` has two sections: `sa` takes its
values off `b` and `sb` takes its values off `a`; they agree off the seam.  Here it is shown
that they are smooth off the seam and that at the seam each of them is smooth on its side, up to
the seam: near a point of the seam there is a smooth function `g` with zero set the seam and
nonzero differential such that `sa` is smooth within `{g ≥ 0}` and `sb` within `{g ≤ 0}`.

This is the normal form of the gluing at the seam: a tangle of `S × ℝ` that crosses the seam is
cut there into pieces, and the pieces are carried to `S₀ × ℝ` by `sa` on one side of the seam and
by `sb` on the other side, smoothly up to their new ends.

## Main results

* `Surface.IsEdgeGluing.exists_notMem_right`, `Surface.IsEdgeGluing.eq_of_notMem_right`: a point
  of `S` has exactly one preimage off the edge `b`.
* `Surface.IsEdgeGluing.isPreconnected_image`: the seam is connected.
* `Surface.IsEdgeGluing.contMDiffOn_section_compl`: a section is smooth off the seam.
* `Surface.IsEdgeGluing.exists_contMDiffOn_sections_seam`: the two sections at a point of the
  seam.
* `Surface.IsEdgeGluing.exists_sections`: the two sections.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Surface.IsEdgeGluing

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace H₀ S₀] [IsManifold I₀ ∞ S₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {o₀ : Manifold.Orientation I₀ S₀} {o : Manifold.Orientation I S} {a b : Set S₀} {pr : S₀ → S}

/-- Every point of the glued surface is the image of a point off the second edge. -/
theorem exists_notMem_right (h : IsEdgeGluing o₀ o a b pr) (z : S) : ∃ w, pr w = z ∧ w ∉ b := by
  obtain ⟨w, rfl⟩ := h.isQuotientMap.surjective z
  by_cases hw : w ∈ b
  · obtain ⟨w', hw', hw'w⟩ : pr w ∈ pr '' a := h.image_eq ▸ mem_image_of_mem pr hw
    exact ⟨w', hw'w, fun hb => Set.disjoint_left.1 h.disjoint hw' hb⟩
  · exact ⟨w, rfl, hw⟩

/-- Two points off the second edge with the same image are equal. -/
theorem eq_of_notMem_right (h : IsEdgeGluing o₀ o a b pr) {w w' : S₀} (hw : w ∉ b)
    (hw' : w' ∉ b) (e : pr w = pr w') : w = w' := by
  rcases h.eq_or_mem_of_eq e with h1 | h1 | h1
  · exact h1
  · exact absurd h1.2 hw'
  · exact absurd h1.1 hw

/-- The seam of an edge gluing is connected. -/
theorem isPreconnected_image (h : IsEdgeGluing o₀ o a b pr) : IsPreconnected (pr '' a) := by
  have hc := h.isQuotientMap.continuous
  obtain ⟨⟨x, -, rfl⟩, -⟩ := h
  exact isPreconnected_connectedComponentIn.image pr hc.continuousOn

end General

variable {n : ℕ} [NeZero n] {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace n) S₀] [IsManifold (𝓡∂ n) ∞ S₀] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {o₀ : Manifold.Orientation (𝓡∂ n) S₀} {o : Manifold.Orientation (𝓡∂ n) S} {a b : Set S₀}
  {pr : S₀ → S}

/-- The boundary points near a point of an edge lie on the edge. -/
theorem eventually_mem_left_of_isBoundaryPoint (h : IsEdgeGluing o₀ o a b pr) {x : S₀}
    (hx : x ∈ a) : ∀ᶠ w in 𝓝 x, (𝓡∂ n).IsBoundaryPoint w → w ∈ a := by
  have ha : a = connectedComponentIn ((𝓡∂ n).boundary S₀) x := by
    obtain ⟨⟨x₀, hx₀, rfl⟩, -⟩ := h
    exact connectedComponentIn_eq hx
  rw [ha]
  exact Manifold.HalfSpace.eventually_mem_connectedComponentIn_boundary
    (h.subset_boundary_left hx)

/-- **A section of an edge gluing is smooth off the seam.**  A map `s` that sends every point of
the glued surface to its preimage off the edge `b` is smooth on the complement of the seam. -/
theorem contMDiffOn_section_compl (h : IsEdgeGluing o₀ o a b pr) {s : S → S₀}
    (hs : ∀ z, pr (s z) = z ∧ s z ∉ b) : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ s (pr '' a)ᶜ := by
  intro z₀ hz₀
  have hw₀ : s z₀ ∉ a ∪ b := by
    intro hw
    apply hz₀
    rw [← h.preimage_image_left] at hw
    have h1 : pr (s z₀) ∈ pr '' a := hw
    rwa [(hs z₀).1] at h1
  have hopen : IsOpen (a ∪ b)ᶜ := (h.isClosed_left.union h.symm.isClosed_left).isOpen_compl
  obtain ⟨U, g, hUo, hw₀U, hUsub, hleft, hsm⟩ :=
    Manifold.HalfSpace.exists_contMDiffOn_leftInverse h.contMDiff (h.bijective_mfderiv (s z₀))
      (hopen.mem_nhds hw₀)
  have hsat : pr ⁻¹' (pr '' U) = U := by
    ext w
    constructor
    · rintro ⟨w', hw', e⟩
      rcases h.eq_or_mem_of_eq e with h1 | h1 | h1
      · exact h1 ▸ hw'
      · exact absurd (Or.inl h1.1) (hUsub hw')
      · exact absurd (Or.inr h1.1) (hUsub hw')
    · exact fun hw => ⟨w, hw, rfl⟩
  have hVo : IsOpen (pr '' U) := by
    rw [← h.isQuotientMap.isOpen_preimage, hsat]
    exact hUo
  have hcongr : ∀ z ∈ pr '' U, s z = g z := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hleft w hw]
    exact h.eq_of_notMem_right (hs _).2 (fun hb => hUsub hw (Or.inr hb)) (hs _).1
  have hsU : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ s (pr '' U) := hsm.congr hcongr
  exact (hsU.contMDiffAt (hVo.mem_nhds ⟨s z₀, hw₀U, (hs z₀).1⟩)).contMDiffWithinAt

/-- **The two sections at a point of the seam.**  Let `sa` send every point of the glued surface
to its preimage off the edge `b`, and `sb` to its preimage off the edge `a`.  Near a point of the
seam there is a smooth function `g` with zero set the seam and nonzero differential on it such
that `sa` is smooth within the side `g ≥ 0` of the seam and `sb` within the side `g ≤ 0`. -/
theorem exists_contMDiffOn_sections_seam (h : IsEdgeGluing o₀ o a b pr) {sa sb : S → S₀}
    (hsa : ∀ z, pr (sa z) = z ∧ sa z ∉ b) (hsb : ∀ z, pr (sb z) = z ∧ sb z ∉ a) {p : S}
    (hp : p ∈ pr '' a) :
    ∃ (V : Set S) (g : S → ℝ), IsOpen V ∧ p ∈ V ∧ ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞ g V ∧
      pr '' a ∩ V = {z ∈ V | g z = 0} ∧ (∀ z ∈ pr '' a ∩ V, mfderiv (𝓡∂ n) 𝓘(ℝ) g z ≠ 0) ∧
      ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sa {z ∈ V | 0 ≤ g z} ∧
      ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sb {z ∈ V | g z ≤ 0} := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, hyx⟩ : pr x ∈ pr '' b := h.image_eq ▸ mem_image_of_mem pr hx
  have hdis := h.disjoint
  have hxb : x ∉ b := fun hb => Set.disjoint_left.1 hdis hx hb
  have hya : y ∉ a := fun ha => Set.disjoint_left.1 hdis ha hy
  have hsurj := h.isQuotientMap.surjective
  have hprc := h.isQuotientMap.continuous
  -- a function defining the seam near the point
  obtain ⟨-, -, hloc⟩ := h.isWallCurve
  obtain ⟨U, hU, g, hgU, hzero, hdg⟩ := hloc (pr x) ⟨x, hx, rfl⟩
  set V₀ : Set S := interior U with hV₀
  have hV₀o : IsOpen V₀ := isOpen_interior
  have hpV₀ : pr x ∈ V₀ := mem_interior_iff_mem_nhds.2 hU
  have hgV₀ : ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞ g V₀ := hgU.mono interior_subset
  have hzero₀ : ∀ z ∈ V₀, (z ∈ pr '' a ↔ g z = 0) := by
    intro z hz
    have hzU : z ∈ U := interior_subset hz
    constructor
    · intro hza
      have h1 : z ∈ {z ∈ U | g z = 0} := hzero ▸ (⟨hza, hzU⟩ : z ∈ pr '' a ∩ U)
      exact h1.2
    · intro hgz
      have h1 : z ∈ pr '' a ∩ U := hzero ▸ (⟨hzU, hgz⟩ : z ∈ {z ∈ U | g z = 0})
      exact h1.1
  -- local inverses of the projection at the two points over the point of the seam
  have hprV : pr ⁻¹' V₀ ∈ 𝓝 x := hprc.continuousAt.preimage_mem_nhds (hV₀o.mem_nhds hpV₀)
  have hprV' : pr ⁻¹' V₀ ∈ 𝓝 y :=
    hprc.continuousAt.preimage_mem_nhds (hV₀o.mem_nhds (hyx ▸ hpV₀))
  obtain ⟨Ux, lx, hUxo, hxUx, hUxsub, hlx, hlxsm⟩ :=
    Manifold.HalfSpace.exists_contMDiffOn_leftInverse h.contMDiff (h.bijective_mfderiv x)
      (Filter.inter_mem (Filter.inter_mem (h.symm.isClosed_left.isOpen_compl.mem_nhds hxb) hprV)
        (h.eventually_mem_left_of_isBoundaryPoint hx))
  obtain ⟨Uy, ly, hUyo, hyUy, hUysub, hly, hlysm⟩ :=
    Manifold.HalfSpace.exists_contMDiffOn_leftInverse h.contMDiff (h.bijective_mfderiv y)
      (Filter.inter_mem (Filter.inter_mem (h.isClosed_left.isOpen_compl.mem_nhds hya) hprV')
        (h.symm.eventually_mem_left_of_isBoundaryPoint hy))
  -- half-balls around the two points
  obtain ⟨Bx, hBxo, hxBx, hBxsub, hBxc⟩ :=
    Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := n) x
      (hUxo.mem_nhds hxUx)
  obtain ⟨By, hByo, hyBy, hBysub, hByc⟩ :=
    Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := n) y
      (hUyo.mem_nhds hyUy)
  have hBx : ∀ w ∈ Bx, w ∉ b ∧ pr w ∈ V₀ ∧ ((𝓡∂ n).IsBoundaryPoint w → w ∈ a) := by
    intro w hw
    obtain ⟨⟨h2, h3⟩, h4⟩ := hUxsub (hBxsub hw)
    exact ⟨h2, h3, h4⟩
  have hBy : ∀ w ∈ By, w ∉ a ∧ pr w ∈ V₀ ∧ ((𝓡∂ n).IsBoundaryPoint w → w ∈ b) := by
    intro w hw
    obtain ⟨⟨h2, h3⟩, h4⟩ := hUysub (hBysub hw)
    exact ⟨h2, h3, h4⟩
  -- the function does not vanish at the images of interior points
  have hnz : ∀ w, pr w ∈ V₀ → (𝓡∂ n).IsInteriorPoint w → g (pr w) ≠ 0 := by
    intro w hwV hwi hg0
    have hseam : pr w ∈ pr '' a := (hzero₀ _ hwV).2 hg0
    have hw : w ∈ a ∪ b := by
      rw [← h.preimage_image_left]
      exact hseam
    have hwb : (𝓡∂ n).IsBoundaryPoint w :=
      hw.elim (fun h1 => h.subset_boundary_left h1) fun h1 => h.symm.subset_boundary_left h1
    exact ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint w).1 hwi hwb
  have hsign : ∀ B : Set S₀, (∀ w ∈ B, pr w ∈ V₀) →
      IsPreconnected (B ∩ (𝓡∂ n).interior S₀) →
      (∀ w ∈ B ∩ (𝓡∂ n).interior S₀, 0 < g (pr w)) ∨
        ∀ w ∈ B ∩ (𝓡∂ n).interior S₀, g (pr w) < 0 := by
    intro B hBV hBc
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push Not at h1 h2
    obtain ⟨w₁, hw₁, hle⟩ := h1
    obtain ⟨w₂, hw₂, hge⟩ := h2
    have hcont : ContinuousOn (fun w => g (pr w)) (B ∩ (𝓡∂ n).interior S₀) :=
      hgV₀.continuousOn.comp hprc.continuousOn fun w hw => hBV w hw.1
    have h0 : (0 : ℝ) ∈ (fun w => g (pr w)) '' (B ∩ (𝓡∂ n).interior S₀) :=
      (hBc.image _ hcont).Icc_subset (mem_image_of_mem _ hw₁) (mem_image_of_mem _ hw₂)
        ⟨hle, hge⟩
    obtain ⟨w, hw, hw0⟩ := h0
    exact hnz w (hBV w hw.1) hw.2 hw0
  -- a neighbourhood of the point whose preimage lies in the two half-balls
  have hcl : IsClosed (pr '' (Bx ∪ By)ᶜ) := h.isClosedMap _ (hBxo.union hByo).isClosed_compl
  set V₁ : Set S := V₀ ∩ (pr '' (Bx ∪ By)ᶜ)ᶜ with hV₁
  have hV₁o : IsOpen V₁ := hV₀o.inter hcl.isOpen_compl
  have hV₁pre : ∀ w, pr w ∈ V₁ → w ∈ Bx ∪ By := by
    intro w hw
    by_contra hcon
    exact hw.2 ⟨w, hcon, rfl⟩
  have hpV₁ : pr x ∈ V₁ := by
    refine ⟨hpV₀, ?_⟩
    rintro ⟨w, hw, hwx⟩
    apply hw
    rcases h.eq_or_mem_of_eq hwx with e | e | e
    · exact Or.inl (e ▸ hxBx)
    · exact absurd e.2 hxb
    · exact Or.inr (h.symm.injOn_left e.1 hy (hwx.trans hyx.symm) ▸ hyBy)
  have hzero₁ : ∀ z ∈ V₁, (z ∈ pr '' a ↔ g z = 0) := fun z hz => hzero₀ z hz.1
  -- the sections are smooth on the images of the half-balls
  have hsaB : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sa (pr '' Bx) := by
    refine (hlxsm.mono (image_mono hBxsub)).congr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [hlx w (hBxsub hw)]
    exact h.eq_of_notMem_right (hsa _).2 (hBx w hw).1 (hsa _).1
  have hsbB : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sb (pr '' By) := by
    refine (hlysm.mono (image_mono hBysub)).congr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [hly w (hBysub hw)]
    exact h.symm.eq_of_notMem_right (hsb _).2 (hBy w hw).1 (hsb _).1
  have key : ∀ g' : S → ℝ, (∀ w ∈ Bx ∩ (𝓡∂ n).interior S₀, 0 < g' (pr w)) →
      (∀ w ∈ By ∩ (𝓡∂ n).interior S₀, g' (pr w) < 0) →
      ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sa {z ∈ V₁ | 0 ≤ g' z} ∧
        ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sb {z ∈ V₁ | g' z ≤ 0} := by
    intro g' hpos hneg
    refine ⟨hsaB.mono ?_, hsbB.mono ?_⟩
    · rintro z ⟨hzV, hz0⟩
      obtain ⟨w, rfl⟩ := hsurj z
      rcases hV₁pre w hzV with hw | hw
      · exact ⟨w, hw, rfl⟩
      · rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint w with hi | hb
        · exact absurd (hneg w ⟨hw, hi⟩) (not_lt.2 hz0)
        · have hwb : w ∈ b := (hBy w hw).2.2 hb
          obtain ⟨w', hw', hw'w⟩ : pr w ∈ pr '' a := h.image_eq ▸ mem_image_of_mem pr hwb
          rcases hV₁pre w' (hw'w ▸ hzV) with h1 | h1
          · exact ⟨w', h1, hw'w⟩
          · exact absurd hw' (hBy w' h1).1
    · rintro z ⟨hzV, hz0⟩
      obtain ⟨w, rfl⟩ := hsurj z
      rcases hV₁pre w hzV with hw | hw
      · rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint w with hi | hb
        · exact absurd (hpos w ⟨hw, hi⟩) (not_lt.2 hz0)
        · have hwa : w ∈ a := (hBx w hw).2.2 hb
          obtain ⟨w', hw', hw'w⟩ : pr w ∈ pr '' b := h.image_eq ▸ mem_image_of_mem pr hwa
          rcases hV₁pre w' (hw'w ▸ hzV) with h1 | h1
          · exact absurd hw' (hBx w' h1).1
          · exact ⟨w', h1, hw'w⟩
      · exact ⟨w, hw, rfl⟩
  -- the function has different signs on the two sides
  have hg0 : ∀ w ∈ Bx ∪ By, (𝓡∂ n).IsBoundaryPoint w → g (pr w) = 0 := by
    intro w hw hb
    rcases hw with hw | hw
    · exact (hzero₀ _ (hBx w hw).2.1).1 ⟨w, (hBx w hw).2.2 hb, rfl⟩
    · exact (hzero₀ _ (hBy w hw).2.1).1 (h.image_eq ▸ ⟨w, (hBy w hw).2.2 hb, rfl⟩)
  have hgp : g (pr x) = 0 := (hzero₀ _ hpV₀).1 ⟨x, hx, rfl⟩
  have hdiff : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ) g (pr x) :=
    ((hgU (pr x) (mem_of_mem_nhds hU)).contMDiffAt hU).mdifferentiableAt (by simp)
  have hdne : mfderiv (𝓡∂ n) 𝓘(ℝ) g (pr x) ≠ 0 :=
    hdg (pr x) ⟨⟨x, hx, rfl⟩, mem_of_mem_nhds hU⟩
  have hpint : (𝓡∂ n).IsInteriorPoint (pr x) := h.image_subset_interior ⟨x, hx, rfl⟩
  have hnotsame : ¬ ((∀ z ∈ V₁, 0 ≤ g z) ∨ ∀ z ∈ V₁, g z ≤ 0) := by
    rintro (hall | hall)
    · refine hdne (Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr hpint hdiff (Or.inl ?_))
      filter_upwards [hV₁o.mem_nhds hpV₁] with z hz
      rw [hgp]
      exact hall z hz
    · refine hdne (Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr hpint hdiff (Or.inr ?_))
      filter_upwards [hV₁o.mem_nhds hpV₁] with z hz
      rw [hgp]
      exact hall z hz
  have hseamV : ∀ g' : S → ℝ, (∀ z, g' z = 0 ↔ g z = 0) →
      pr '' a ∩ V₁ = {z ∈ V₁ | g' z = 0} := by
    intro g' hg'
    ext z
    constructor
    · rintro ⟨hza, hzV⟩
      exact ⟨hzV, (hg' z).2 ((hzero₁ z hzV).1 hza)⟩
    · rintro ⟨hzV, hgz⟩
      exact ⟨(hzero₁ z hzV).2 ((hg' z).1 hgz), hzV⟩
  have hdgV : ∀ z ∈ pr '' a ∩ V₁, mfderiv (𝓡∂ n) 𝓘(ℝ) g z ≠ 0 := fun z hz =>
    hdg z ⟨hz.1, interior_subset hz.2.1⟩
  rcases hsign Bx (fun w hw => (hBx w hw).2.1) hBxc with hxs | hxs <;>
    rcases hsign By (fun w hw => (hBy w hw).2.1) hByc with hys | hys
  · exfalso
    refine hnotsame (Or.inl fun z hz => ?_)
    obtain ⟨w, rfl⟩ := hsurj z
    rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint w with hi | hb
    · rcases hV₁pre w hz with hw | hw
      · exact (hxs w ⟨hw, hi⟩).le
      · exact (hys w ⟨hw, hi⟩).le
    · exact (hg0 w (hV₁pre w hz) hb).ge
  · obtain ⟨k1, k2⟩ := key g hxs hys
    exact ⟨V₁, g, hV₁o, hpV₁, hgV₀.mono inter_subset_left, hseamV g fun z => Iff.rfl, hdgV,
      k1, k2⟩
  · obtain ⟨k1, k2⟩ := key (fun z => -g z) (fun w hw => neg_pos.2 (hxs w hw))
      fun w hw => neg_neg_of_pos (hys w hw)
    have hneg : ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞ (fun z => -g z) V₁ :=
      ContMDiff.comp_contMDiffOn (g := fun t : ℝ => -t) contDiff_neg.contMDiff
        (hgV₀.mono inter_subset_left)
    refine ⟨V₁, fun z => -g z, hV₁o, hpV₁, hneg, hseamV _ fun z => neg_eq_zero,
      fun z hz h0 => hdgV z hz ?_, k1, k2⟩
    have h1 : mfderiv (𝓡∂ n) 𝓘(ℝ) (fun z => -g z) z = -mfderiv (𝓡∂ n) 𝓘(ℝ) g z :=
      mfderiv_neg
    exact neg_eq_zero.1 (h1.symm.trans h0)
  · exfalso
    refine hnotsame (Or.inr fun z hz => ?_)
    obtain ⟨w, rfl⟩ := hsurj z
    rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint w with hi | hb
    · rcases hV₁pre w hz with hw | hw
      · exact (hxs w ⟨hw, hi⟩).le
      · exact (hys w ⟨hw, hi⟩).le
    · exact (hg0 w (hV₁pre w hz) hb).le

/-- **The two sections of an edge gluing.**  The projection of an edge gluing has two sections:
`sa` takes its values off the edge `b` and `sb` takes its values off the edge `a`.  They are
smooth off the seam, and near every point of the seam there is a smooth function `g` with zero
set the seam and nonzero differential on it such that `sa` is smooth within the side `g ≥ 0` of
the seam and `sb` within the side `g ≤ 0`. -/
theorem exists_sections (h : IsEdgeGluing o₀ o a b pr) :
    ∃ sa sb : S → S₀, (∀ z, pr (sa z) = z ∧ sa z ∉ b) ∧ (∀ z, pr (sb z) = z ∧ sb z ∉ a) ∧
      ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sa (pr '' a)ᶜ ∧ ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sb (pr '' a)ᶜ ∧
      ∀ p ∈ pr '' a, ∃ (V : Set S) (g : S → ℝ), IsOpen V ∧ p ∈ V ∧
        ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞ g V ∧ pr '' a ∩ V = {z ∈ V | g z = 0} ∧
        (∀ z ∈ pr '' a ∩ V, mfderiv (𝓡∂ n) 𝓘(ℝ) g z ≠ 0) ∧
        ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sa {z ∈ V | 0 ≤ g z} ∧
        ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ sb {z ∈ V | g z ≤ 0} := by
  choose sa hsa using h.exists_notMem_right
  choose sb hsb using h.symm.exists_notMem_right
  refine ⟨sa, sb, hsa, hsb, h.contMDiffOn_section_compl hsa, ?_,
    fun p hp => h.exists_contMDiffOn_sections_seam hsa hsb hp⟩
  have h1 := h.symm.contMDiffOn_section_compl hsb
  rwa [← h.image_eq] at h1

end Surface.IsEdgeGluing
