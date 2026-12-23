/-
Charts at a marked point in which two diagrams in general position are stars.
-/
import Canon.Lemmas.MarkedSurface.Moves.Local
import Canon.Lemmas.MarkedSurface.OpenArcCover
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedPlanar
import Mathlib.Analysis.Complex.Convex

/-!
# Cone charts

At a marked point of the union of two diagrams `K`, `L` in general position the union is a star
in a planar or in a half-planar chart.  This file normalises such a chart (its image becomes the
open disc of radius `2`, its domain lies in a given neighbourhood), shows that `K` and `L` are
themselves stars on disjoint sets of directions in it, and gives the criterion by which the
effect on `L`, in the unit disc of the chart, of a homeomorphism of the surface is a cone move.

The planar and the half-planar case are treated together: a chart takes its values in a space
`Y` with a closed embedding `ι : Y → ℂ` onto a convex cone (`MarkedSurface.IsConeModel`), which
is the plane itself or the closed upper half-plane.

## Main definitions

* `MarkedSurface.IsConeModel ι`: the map `ι` is a closed embedding onto a convex cone of the
  plane.

## Main results

* `MarkedSurface.IsConeModel.exists_chart`: the normalised chart in which `K` and `L` are stars.
* `MarkedSurface.IsConeModel.exists_arcs`: the arcs of a cone move.
* `MarkedSurface.InGeneralPosition.exists_coneMove_disc`: the disc at a marked point in which a
  homeomorphism of the surface acts on the second diagram by a cone move.
-/

open Topology Set Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Models -/

/-- The map `ι : Y → ℂ` is a *cone model*: a closed embedding whose image is a convex cone of
the plane with apex `0`.  The two models in use are the plane itself and the closed upper
half-plane. -/
structure IsConeModel {Y : Type*} [TopologicalSpace Y] (ι : Y → ℂ) : Prop where
  /-- The map is a closed embedding. -/
  isClosedEmbedding : IsClosedEmbedding ι
  /-- The apex lies in the image. -/
  zero_mem : (0 : ℂ) ∈ range ι
  /-- The image is convex. -/
  convex : Convex ℝ (range ι)
  /-- The image is invariant under the multiplication by positive numbers. -/
  smul_mem : ∀ c : ℝ, 0 < c → ∀ z ∈ range ι, c • z ∈ range ι

/-- The plane is a cone model. -/
theorem isConeModel_id : IsConeModel (id : ℂ → ℂ) where
  isClosedEmbedding := IsClosedEmbedding.id
  zero_mem := ⟨0, rfl⟩
  convex := by
    rw [range_id]
    exact convex_univ
  smul_mem := fun c _ z _ => ⟨c • z, rfl⟩

/-- The closed upper half-plane is a cone model. -/
theorem isConeModel_val : IsConeModel (fun z : halfPlane => (z : ℂ)) where
  isClosedEmbedding :=
    (isClosed_le continuous_const Complex.continuous_im).isClosedEmbedding_subtypeVal
  zero_mem := ⟨⟨0, le_of_eq Complex.zero_im.symm⟩, rfl⟩
  convex := by
    rw [Subtype.range_coe]
    exact convex_halfSpace_im_ge 0
  smul_mem := fun c hc z hz => by
    rw [Subtype.range_coe] at hz ⊢
    change 0 ≤ (c • z).im
    rw [Complex.smul_im, smul_eq_mul]
    exact mul_nonneg hc.le hz

section Model

variable {Y : Type*} [TopologicalSpace Y] {ι : Y → ℂ}

/-- The multiplication by a positive number acts on a cone model. -/
theorem IsConeModel.exists_homeomorph_smul (hι : IsConeModel ι) {c : ℝ} (hc : 0 < c) :
    ∃ σ : Y ≃ₜ Y, ∀ y, ι (σ y) = c • ι y := by
  have hiff : ∀ z : ℂ, z ∈ range ι ↔ Homeomorph.smulOfNeZero c hc.ne' z ∈ range ι := by
    intro z
    refine ⟨fun h => hι.smul_mem c hc z h, fun h => ?_⟩
    have h1 := hι.smul_mem c⁻¹ (inv_pos.2 hc) _ h
    have h2 : c⁻¹ • Homeomorph.smulOfNeZero c hc.ne' z = z := inv_smul_smul₀ hc.ne' z
    rwa [h2] at h1
  set φ : Y ≃ₜ range ι := hι.isClosedEmbedding.isEmbedding.toHomeomorph with hφ
  set ψ : range ι ≃ₜ range ι := (Homeomorph.smulOfNeZero c hc.ne').subtype hiff with hψ
  have hφι : ∀ w : range ι, ι (φ.symm w) = w := fun w => by
    have h1 : (φ (φ.symm w) : ℂ) = ι (φ.symm w) := rfl
    rw [← h1, φ.apply_symm_apply]
  refine ⟨φ.trans (ψ.trans φ.symm), fun y => ?_⟩
  change ι (φ.symm (ψ (φ y))) = c • ι y
  rw [hφι]
  rfl

/-- The part of a cone model over a convex set of the plane is preconnected. -/
theorem IsConeModel.isPreconnected_preimage (hι : IsConeModel ι) {s : Set ℂ}
    (hs : Convex ℝ s) : IsPreconnected (ι ⁻¹' s) := by
  rw [← hι.isClosedEmbedding.isInducing.isPreconnected_image, image_preimage_eq_inter_range]
  exact (hs.inter hι.convex).isPreconnected

/-- A neighbourhood of the apex of a cone model contains the part of the model over a small
round disc. -/
theorem IsConeModel.exists_preimage_ball_subset (hι : IsConeModel ι) {O : Set Y} {y₀ : Y}
    (hO : O ∈ 𝓝 y₀) (hy₀ : ι y₀ = 0) : ∃ ρ : ℝ, 0 < ρ ∧ ι ⁻¹' ball 0 ρ ⊆ O := by
  rw [hι.isClosedEmbedding.isInducing.nhds_eq_comap, hy₀, Filter.mem_comap] at hO
  obtain ⟨t, ht, htO⟩ := hO
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 ht
  exact ⟨ρ, hρ, (preimage_mono hρt).trans htO⟩

end Model

/-! ### Stars in a round chart -/

section Chart

variable {Y : Type*} [TopologicalSpace Y] {ι : Y → ℂ}

/-- **The two diagrams are stars.**  Let the union of the closed sets `K` and `L` be a star, on
the directions `dirs`, in a chart at `m` with values in a cone model whose image is the part of
the model over the open disc of radius `2`, and let `K` and `L` have no common point other than
`m` in the domain of the chart.  If `m` is not an isolated point of `K`, then `K` is, in this
chart, the star on a part of the directions. -/
theorem IsConeModel.exists_subset_image_eq_star (hι : IsConeModel ι)
    (f : OpenPartialHomeomorph S Y) {m : S} (hm : m ∈ f.source) (hm0 : ι (f m) = 0)
    (hft : f.target = ι ⁻¹' ball 0 2) {K L : Set S} (hK : IsClosed K) (hL : IsClosed L)
    {dirs : Finset ℂ} (hd : ∀ u ∈ dirs, ‖u‖ = 1) (hdr : ∀ u ∈ dirs, u ∈ range ι)
    (hKL : f '' ((K ∪ L) ∩ f.source) = ι ⁻¹' star dirs ∩ f.target)
    (hinter : K ∩ L ∩ f.source ⊆ {m}) (hacc : m ∈ K → m ∈ closure (K \ {m})) :
    ∃ dK ⊆ dirs, f '' (K ∩ f.source) = ι ⁻¹' star dK ∩ f.target := by
  classical
  rw [image_inter_source_eq_iff] at hKL
  have hinj := hι.isClosedEmbedding.injective
  -- the open rays of the star and their pictures on the surface
  set R : ℂ → Set ℂ := fun u => (fun t : ℝ => t • u) '' Ioo 0 2 with hR
  set P : ℂ → Set S := fun u => f.symm '' (ι ⁻¹' R u) with hP
  have hcont : ∀ u : ℂ, Continuous fun t : ℝ => t • u := fun u => by fun_prop
  have hRr : ∀ u ∈ dirs, R u ⊆ range ι := by
    rintro u hu _ ⟨t, ht, rfl⟩
    exact hι.smul_mem t ht.1 u (hdr u hu)
  have hRt : ∀ u ∈ dirs, ι ⁻¹' R u ⊆ f.target := by
    rintro u hu y ⟨t, ht, hty⟩
    have hty' : t • u = ι y := hty
    rw [hft, mem_preimage, mem_ball_zero_iff, ← hty', norm_smul, hd u hu, mul_one,
      Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hPsub : ∀ u ∈ dirs, P u ⊆ (K ∪ L) ∩ f.source := by
    rintro u hu _ ⟨y, hy, rfl⟩
    have hyt := hRt u hu hy
    refine ⟨?_, f.map_target hyt⟩
    rw [hKL _ (f.map_target hyt), f.right_inv hyt]
    obtain ⟨t, ht, hty⟩ := hy
    have hty' : t • u = ι y := hty
    exact ⟨u, hu, t, ht.1.le, by rw [← hty', Complex.real_smul]⟩
  have hmP : ∀ u ∈ dirs, m ∉ P u := by
    rintro u hu ⟨y, hy, hym⟩
    have hyt := hRt u hu hy
    have h1 : y = f m := by rw [← hym, f.right_inv hyt]
    obtain ⟨t, ht, hty⟩ := hy
    have hty' : t • u = ι y := hty
    rw [h1, hm0] at hty'
    have hu0 : u ≠ 0 := fun h => by simpa [h] using hd u hu
    exact (smul_ne_zero ht.1.ne' hu0) hty'
  have hPpre : ∀ u ∈ dirs, IsPreconnected (P u) := by
    intro u hu
    have h1 : IsPreconnected (ι ⁻¹' R u) := by
      rw [← hι.isClosedEmbedding.isInducing.isPreconnected_image, image_preimage_eq_inter_range,
        inter_eq_left.2 (hRr u hu)]
      exact isPreconnected_Ioo.image _ (hcont u).continuousOn
    exact h1.image _ (f.continuousOn_symm.mono (hRt u hu))
  -- a ray which meets `K` lies in `K`
  have hdich : ∀ u ∈ dirs, (P u ∩ K).Nonempty → P u ⊆ K := by
    intro u hu hne x hx
    rcases (hPsub u hu hx).1 with h | h
    · exact h
    · exfalso
      obtain ⟨z, hzP, hzK, hzL⟩ := isPreconnected_closed_iff.1 (hPpre u hu) K L hK hL
        (fun y hy => (hPsub u hu hy).1) hne ⟨x, hx, h⟩
      have hzm : z = m := hinter ⟨⟨hzK, hzL⟩, (hPsub u hu hzP).2⟩
      exact hmP u hu (hzm ▸ hzP)
  -- the points of the chart over the open rays
  have hray : ∀ x ∈ f.source, ∀ u ∈ dirs, ∀ t : ℝ, 0 < t → ι (f x) = t * u → x ∈ P u := by
    intro x hx u hu t ht hxt
    refine ⟨f x, ⟨t, ⟨ht, ?_⟩, ?_⟩, f.left_inv hx⟩
    · have h1 : f x ∈ f.target := f.map_source hx
      rw [hft, mem_preimage, mem_ball_zero_iff, hxt, norm_mul, hd u hu, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ht.le] at h1
      exact h1
    · change t • u = ι (f x)
      rw [hxt, Complex.real_smul]
  -- the centre is a limit point of every ray
  have hclos : ∀ u ∈ dirs, m ∈ closure (P u) := by
    intro u hu
    have h0 : f m ∈ closure (ι ⁻¹' R u) := by
      rw [hι.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
        image_preimage_eq_inter_range, inter_eq_left.2 (hRr u hu), mem_preimage, hm0]
      have h1 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 2) := by
        rw [closure_Ioo (by norm_num)]
        exact ⟨le_rfl, by norm_num⟩
      have h2 : (0 : ℝ) • u ∈ closure (R u) :=
        (hcont u).continuousWithinAt.mem_closure_image h1
      rwa [zero_smul] at h2
    have h1 := (f.continuousAt_symm (f.map_source hm)).continuousWithinAt.mem_closure_image h0
    rwa [f.left_inv hm] at h1
  have hcentre : ∀ x ∈ f.source, ι (f x) = 0 → x = m := fun x hx h =>
    f.injOn hx hm (hinj (h.trans hm0.symm))
  refine ⟨dirs.filter fun u => (P u ∩ K).Nonempty, Finset.filter_subset _ _, ?_⟩
  rw [image_inter_source_eq_iff]
  intro x hx
  constructor
  · intro hxK
    obtain ⟨u, hu, t, ht, hxt⟩ := (hKL x hx).1 (Or.inl hxK)
    rcases ht.eq_or_lt with rfl | ht
    · have hxm : x = m := hcentre x hx (by rw [hxt]; simp)
      subst hxm
      obtain ⟨x', hx's, hx'K, hx'ne⟩ :=
        mem_closure_iff_nhds.1 (hacc hxK) _ (f.open_source.mem_nhds hx)
      obtain ⟨u', hu', t', ht', hxt'⟩ := (hKL x' hx's).1 (Or.inl hx'K)
      have ht'0 : 0 < t' := by
        rcases ht'.eq_or_lt with rfl | h
        · exact absurd (hcentre x' hx's (by rw [hxt']; simp)) hx'ne
        · exact h
      exact ⟨u', Finset.mem_filter.2 ⟨hu', ⟨x', hray x' hx's u' hu' t' ht'0 hxt', hx'K⟩⟩, 0,
        le_rfl, by rw [hxt]; simp⟩
    · exact ⟨u, Finset.mem_filter.2 ⟨hu, ⟨x, hray x hx u hu t ht hxt, hxK⟩⟩, t, ht.le, hxt⟩
  · rintro ⟨u, hu, t, ht, hxt⟩
    obtain ⟨hu, hne⟩ := Finset.mem_filter.1 hu
    rcases ht.eq_or_lt with rfl | ht
    · have hxm : x = m := hcentre x hx (by rw [hxt]; simp)
      rw [hxm]
      exact hK.closure_subset_iff.2 (hdich u hu hne) (hclos u hu)
    · exact hdich u hu hne (hray x hx u hu t ht hxt)

/-- **The normalised chart.**  Let the union of the closed sets `K` and `L` be a star at `m` in a
chart with values in a cone model, let `m` be their only common point in the neighbourhood `N`
of `m`, and let `m` be an isolated point of neither.  Then there is a chart at `m`, with domain
inside `N` and with image the part of the model over the open disc of radius `2`, in which `K`
and `L` are stars on disjoint sets of directions. -/
theorem IsConeModel.exists_chart (hι : IsConeModel ι) {K L : Set S} (hK : IsClosed K)
    (hL : IsClosed L) {m : S} {dirs : Finset ℂ} (hd : ∀ u ∈ dirs, ‖u‖ = 1)
    (hdr : ∀ u ∈ dirs, u ∈ range ι) (f₀ : OpenPartialHomeomorph S Y) (hm : m ∈ f₀.source)
    (hm0 : ι (f₀ m) = 0) (hKL : f₀ '' ((K ∪ L) ∩ f₀.source) = ι ⁻¹' star dirs ∩ f₀.target)
    {N : Set S} (hN : N ∈ 𝓝 m) (hinter : K ∩ L ∩ N ⊆ {m})
    (haccK : m ∈ K → m ∈ closure (K \ {m})) (haccL : m ∈ L → m ∈ closure (L \ {m})) :
    ∃ (f : OpenPartialHomeomorph S Y) (dK dL : Finset ℂ), m ∈ f.source ∧ ι (f m) = 0 ∧
      f.target = ι ⁻¹' ball 0 2 ∧ f.source ⊆ N ∧ Disjoint dK dL ∧ dK ⊆ dirs ∧ dL ⊆ dirs ∧
      f '' (K ∩ f.source) = ι ⁻¹' star dK ∩ f.target ∧
      f '' (L ∩ f.source) = ι ⁻¹' star dL ∩ f.target := by
  rw [image_inter_source_eq_iff] at hKL
  -- a round disc of the model inside the picture of `N`
  have hO : IsOpen (f₀ '' (f₀.source ∩ interior N)) :=
    f₀.isOpen_image_of_subset_source (f₀.open_source.inter isOpen_interior) inter_subset_left
  have hmO : f₀ m ∈ f₀ '' (f₀.source ∩ interior N) :=
    ⟨m, ⟨hm, mem_interior_iff_mem_nhds.2 hN⟩, rfl⟩
  obtain ⟨ρ, hρ, hρO⟩ := hι.exists_preimage_ball_subset (hO.mem_nhds hmO) hm0
  -- the chart over this disc
  have hs : IsOpen (f₀.source ∩ f₀ ⁻¹' (ι ⁻¹' ball 0 ρ)) :=
    f₀.isOpen_inter_preimage (isOpen_ball.preimage hι.isClosedEmbedding.continuous)
  set f₁ : OpenPartialHomeomorph S Y := f₀.restrOpen _ hs with hf₁
  have hf₁s : ∀ x, x ∈ f₁.source ↔ x ∈ f₀.source ∧ ι (f₀ x) ∈ ball (0 : ℂ) ρ := fun x =>
    ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hf₁N : f₁.source ⊆ f₀.source ∩ interior N := by
    intro x hx
    obtain ⟨x', hx', hxx'⟩ := hρO ((hf₁s x).1 hx).2
    rwa [← f₀.injOn hx'.1 ((hf₁s x).1 hx).1 hxx']
  have hf₁t : f₁.target = ι ⁻¹' ball 0 ρ := by
    ext y
    constructor
    · rintro ⟨hyt, hys⟩
      have h1 := hys.2
      rwa [mem_preimage, f₀.right_inv hyt] at h1
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hρO hy
      refine ⟨f₀.map_source hx.1, ?_⟩
      change f₀.symm (f₀ x) ∈ f₀.source ∩ f₀ ⁻¹' (ι ⁻¹' ball 0 ρ)
      rw [f₀.left_inv hx.1]
      exact ⟨hx.1, hy⟩
  -- rescaled
  have hc : 0 < 2 / ρ := div_pos two_pos hρ
  obtain ⟨σ, hσ⟩ := hι.exists_homeomorph_smul hc
  set f : OpenPartialHomeomorph S Y := f₁.transHomeomorph σ with hf
  have hfs : f.source = f₁.source := rfl
  have hfx : ∀ x, ι (f x) = (2 / ρ) • ι (f₀ x) := fun x => hσ (f₀ x)
  have hft : f.target = ι ⁻¹' ball 0 2 := by
    ext z
    have h1 : z ∈ f.target ↔ σ.symm z ∈ f₁.target := Iff.rfl
    have h2 : ι z = (2 / ρ) • ι (σ.symm z) := by rw [← hσ, σ.apply_symm_apply]
    rw [h1, hf₁t, mem_preimage, mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, h2, norm_smul,
      Real.norm_of_nonneg hc.le, div_mul_eq_mul_div, div_lt_iff₀ hρ]
    constructor <;> intro h <;> linarith
  have hmf : m ∈ f.source := (hf₁s m).2 ⟨hm, by rw [hm0]; exact mem_ball_self hρ⟩
  have hmf0 : ι (f m) = 0 := by rw [hfx, hm0, smul_zero]
  have hfN : f.source ⊆ N := fun x hx => interior_subset (hf₁N hx).2
  have hKLf : f '' ((K ∪ L) ∩ f.source) = ι ⁻¹' star dirs ∩ f.target := by
    rw [image_inter_source_eq_iff]
    intro x hx
    rw [hKL x (hf₁N hx).1, mem_preimage, mem_preimage, hfx, smul_mem_star_iff hc]
  have hinterf : K ∩ L ∩ f.source ⊆ {m} := fun x hx => hinter ⟨hx.1, hfN hx.2⟩
  obtain ⟨dK, hdK, hKf⟩ := hι.exists_subset_image_eq_star f hmf hmf0 hft hK hL hd hdr hKLf
    hinterf haccK
  obtain ⟨dL, hdL, hLf⟩ := hι.exists_subset_image_eq_star f hmf hmf0 hft hL hK hd hdr
    (by rwa [union_comm]) (by rwa [inter_comm L K]) haccL
  refine ⟨f, dK, dL, hmf, hmf0, hft, hfN, ?_, hdK, hdL, hKf, hLf⟩
  rw [Finset.disjoint_left]
  intro u huK huL
  obtain ⟨y, rfl⟩ := hdr u (hdK huK)
  have hyt : y ∈ f.target := by
    rw [hft, mem_preimage, mem_ball_zero_iff, hd _ (hdK huK)]
    norm_num
  rw [image_inter_source_eq_iff] at hKf hLf
  have hx := f.map_target hyt
  have h1 : ι y ∈ star dK := ⟨ι y, huK, 1, zero_le_one, by simp⟩
  have h2 : ι y ∈ star dL := ⟨ι y, huL, 1, zero_le_one, by simp⟩
  have hxK : f.symm y ∈ K := (hKf _ hx).2 (by rwa [mem_preimage, f.right_inv hyt])
  have hxL : f.symm y ∈ L := (hLf _ hx).2 (by rwa [mem_preimage, f.right_inv hyt])
  have hxm : f.symm y = m := hinterf ⟨⟨hxK, hxL⟩, hx⟩
  have h3 : ι y = 0 := by rw [← f.right_inv hyt, hxm, hmf0]
  have h4 := hd _ (hdK huK)
  rw [h3, norm_zero] at h4
  exact zero_ne_one h4

end Chart

/-! ### The arcs of a cone move -/

section Arcs

variable {Y : Type*} [TopologicalSpace Y] {ι : Y → ℂ}

/-- **The arcs of a cone move.**  Let `L₀` be a star, on the directions `dL`, in a chart at `m`
with values in a cone model whose image is the part of the model over the open disc of radius
`2`, and let `u` be a homeomorphism of the surface which fixes `m`, fixes every point outside a
compact set `A` that meets the closed unit disc of the chart inside the open unit disc, and maps
the open unit disc of the chart onto itself.  If `L₁` agrees with `L₀` outside the open unit disc
and with the image of `L₀` under `u` inside, then `L₁` agrees with `L₀` outside a compact subset
of the open unit disc, and in the closed unit disc `L₁` consists of arcs from `m` to the end
points of the rays of `L₀`, one for each ray, any two of which meet in `m` only. -/
theorem IsConeModel.exists_arcs [T2Space S] (hι : IsConeModel ι) (f : OpenPartialHomeomorph S Y)
    {m : S} (hm : m ∈ f.source) (hm0 : ι (f m) = 0) (hft : f.target = ι ⁻¹' ball 0 2)
    {dL : Finset ℂ} (hd : ∀ v ∈ dL, ‖v‖ = 1) (hdr : ∀ v ∈ dL, v ∈ range ι) {L₀ L₁ : Set S}
    (hL₀ : f '' (L₀ ∩ f.source) = ι ⁻¹' star dL ∩ f.target) (u : S ≃ₜ S) {A : Set S}
    (hA : IsCompact A) (hu : ∀ x, x ∉ A → u x = x) (hum : u m = m)
    (hAD : A ∩ f.symm '' (ι ⁻¹' closedBall 0 1) ⊆ f.symm '' (ι ⁻¹' ball 0 1))
    (h₁ : L₁ \ f.symm '' (ι ⁻¹' ball 0 1) = L₀ \ f.symm '' (ι ⁻¹' ball 0 1))
    (h₂ : L₁ ∩ f.symm '' (ι ⁻¹' ball 0 1) = u '' (L₀ ∩ f.symm '' (ι ⁻¹' ball 0 1))) :
    (∃ A₀ : Set Y, IsCompact A₀ ∧ A₀ ⊆ ι ⁻¹' ball 0 1 ∧
        L₁ \ f.symm '' A₀ = L₀ \ f.symm '' A₀) ∧
      ∃ arc : ℂ → Set S, (∀ v ∈ dL, ∃ y : Y, ι y = v ∧ Jordan.IsArc (arc v) m (f.symm y)) ∧
        (∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m}) ∧
        L₁ ∩ f.symm '' (ι ⁻¹' closedBall 0 1) = ⋃ v ∈ dL, arc v := by
  classical
  rw [image_inter_source_eq_iff] at hL₀
  have hinj := hι.isClosedEmbedding.injective
  have hBo : ι ⁻¹' ball 0 1 ⊆ f.target := by
    rw [hft]
    exact preimage_mono (ball_subset_ball one_le_two)
  have hBc : ι ⁻¹' closedBall 0 1 ⊆ f.target := by
    rw [hft]
    exact preimage_mono (closedBall_subset_ball one_lt_two)
  have hmemₒ : ∀ x, x ∈ f.symm '' (ι ⁻¹' ball 0 1) ↔ x ∈ f.source ∧ ‖ι (f x)‖ < 1 := fun x => by
    rw [f.symm_image_eq_source_inter_preimage hBo, mem_inter_iff, mem_preimage, mem_preimage,
      mem_ball_zero_iff]
  have hmem : ∀ x, x ∈ f.symm '' (ι ⁻¹' closedBall 0 1) ↔ x ∈ f.source ∧ ‖ι (f x)‖ ≤ 1 :=
    fun x => by
      rw [f.symm_image_eq_source_inter_preimage hBc, mem_inter_iff, mem_preimage, mem_preimage,
        mem_closedBall_zero_iff]
  set Dₒ : Set S := f.symm '' (ι ⁻¹' ball 0 1) with hDₒ
  set D : Set S := f.symm '' (ι ⁻¹' closedBall 0 1) with hD
  have hDₒD : Dₒ ⊆ D := image_mono (preimage_mono ball_subset_closedBall)
  have hDc : IsCompact D :=
    (hι.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 1)).image_of_continuousOn
      (f.continuousOn_symm.mono hBc)
  have hAfix : ∀ x ∈ D, x ∉ Dₒ → u x = x := fun x hxD hxDₒ =>
    hu x fun hxA => hxDₒ (hAD ⟨hxA, hxD⟩)
  refine ⟨⟨f '' (A ∩ D), ?_, ?_, ?_⟩, ?_⟩
  · exact (hA.inter_right hDc.isClosed).image_of_continuousOn
      (f.continuousOn.mono fun x hx => ((hmem x).1 hx.2).1)
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_ball_zero_iff]
    exact ((hmemₒ x).1 (hAD hx)).2
  · have hAD' : f.symm '' (f '' (A ∩ D)) = A ∩ D :=
      f.toPartialEquiv.symm_image_image_of_subset_source fun x hx => ((hmem x).1 hx.2).1
    rw [hAD']
    ext x
    simp only [mem_sdiff]
    refine and_congr_left fun hx => ?_
    by_cases hxD : x ∈ Dₒ
    · have hxA : x ∉ A := fun h => hx ⟨h, hDₒD hxD⟩
      have e1 : x ∈ L₁ ↔ x ∈ L₁ ∩ Dₒ := ⟨fun h => ⟨h, hxD⟩, fun h => h.1⟩
      rw [e1, h₂, mem_image_iff_of_forall_notMem hu _ hxA]
      exact ⟨fun h => h.1, fun h => ⟨h, hxD⟩⟩
    · have e1 : x ∈ L₁ ↔ x ∈ L₁ \ Dₒ := ⟨fun h => ⟨h, hxD⟩, fun h => h.1⟩
      rw [e1, h₁]
      exact ⟨fun h => h.1, fun h => ⟨h, hxD⟩⟩
  · -- the rays of the chart
    obtain ⟨y₀, -⟩ := hι.zero_mem
    have : Nonempty Y := ⟨y₀⟩
    set g : ℂ → Y := Function.invFun ι with hg
    have hgι : ∀ y, g (ι y) = y := Function.leftInverse_invFun hinj
    have hιg : ∀ z ∈ range ι, ι (g z) = z := fun z hz => Function.invFun_eq hz
    have hray : ∀ v ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ range ι := by
      intro v hv t ht
      rcases ht.1.eq_or_lt with rfl | h
      · rw [zero_smul]
        exact hι.zero_mem
      · exact hι.smul_mem t h v (hdr v hv)
    set ρ : ℂ → ℝ → S := fun v t => f.symm (g (t • v)) with hρ
    have hnorm : ∀ v ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1, ‖t • v‖ = t := fun v hv t ht => by
      rw [norm_smul, hd v hv, mul_one, Real.norm_of_nonneg ht.1]
    have hgt : ∀ v ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1, g (t • v) ∈ ι ⁻¹' closedBall 0 1 := by
      intro v hv t ht
      rw [mem_preimage, mem_closedBall_zero_iff, hιg _ (hray v hv t ht), hnorm v hv t ht]
      exact ht.2
    have hρs : ∀ v ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1, ρ v t ∈ f.source := fun v hv t ht =>
      f.map_target (hBc (hgt v hv t ht))
    have hfρ : ∀ v ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1, ι (f (ρ v t)) = t • v := fun v hv t ht => by
      change ι (f (f.symm (g (t • v)))) = t • v
      rw [f.right_inv (hBc (hgt v hv t ht)), hιg _ (hray v hv t ht)]
    have hρ0 : ∀ v, ρ v 0 = m := fun v => by
      have h1 : g ((0 : ℝ) • v) = f m := by rw [zero_smul, ← hm0, hgι]
      change f.symm (g ((0 : ℝ) • v)) = m
      rw [h1, f.left_inv hm]
    have hρD : ∀ v ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1, ρ v t ∈ D := fun v hv t ht =>
      ⟨_, hgt v hv t ht, rfl⟩
    have hρc : ∀ v ∈ dL, ContinuousOn (ρ v) (Icc 0 1) := by
      intro v hv
      have h1 : ContinuousOn (fun t : ℝ => g (t • v)) (Icc 0 1) := by
        rw [hι.isClosedEmbedding.isInducing.continuousOn_iff]
        have h2 : ContinuousOn (fun t : ℝ => t • v) (Icc 0 1) := by fun_prop
        exact h2.congr fun t ht => hιg _ (hray v hv t ht)
      exact f.continuousOn_symm.comp h1 fun t ht => hBc (hgt v hv t ht)
    have hρi : ∀ v ∈ dL, ∀ w ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ρ v t = ρ w s →
        t = s ∧ (t ≠ 0 → v = w) := by
      intro v hv w hw t ht s hs h
      have h1 : t • v = s • w := by rw [← hfρ v hv t ht, ← hfρ w hw s hs, h]
      have h2 : t = s := by rw [← hnorm v hv t ht, ← hnorm w hw s hs, h1]
      refine ⟨h2, fun ht0 => ?_⟩
      rw [← h2] at h1
      exact smul_right_injective ℂ ht0 h1
    -- the end points of the rays are fixed
    have hend : ∀ v ∈ dL, u (ρ v 1) = ρ v 1 := by
      intro v hv
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      refine hAfix _ (hρD v hv 1 h1) fun h => ?_
      have h2 := ((hmemₒ _).1 h).2
      rw [hfρ v hv 1 h1, hnorm v hv 1 h1] at h2
      exact lt_irrefl _ h2
    -- the part of `L₀` in the closed disc
    have hL₀D : L₀ ∩ D = ⋃ v ∈ dL, ρ v '' Icc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxL, hxD⟩
        obtain ⟨hxs, hxn⟩ := (hmem x).1 hxD
        obtain ⟨v, hv, t, ht, hxt⟩ := (hL₀ x hxs).1 hxL
        have hxt' : ι (f x) = t • v := by rw [Complex.real_smul]; exact hxt
        have ht1 : t ≤ 1 := by
          rw [hxt', norm_smul, hd v hv, mul_one, Real.norm_of_nonneg ht] at hxn
          exact hxn
        refine ⟨v, hv, t, ⟨ht, ht1⟩, ?_⟩
        change f.symm (g (t • v)) = x
        rw [← hxt', hgι, f.left_inv hxs]
      · rintro ⟨v, hv, t, ht, rfl⟩
        refine ⟨(hL₀ _ (hρs v hv t ht)).2 ?_, hρD v hv t ht⟩
        rw [mem_preimage, hfρ v hv t ht]
        exact ⟨v, hv, t, ht.1, Complex.real_smul⟩
    -- the part of `L₁` in the closed disc
    have hL₁D : L₁ ∩ D = u '' (L₀ ∩ D) := by
      ext x
      constructor
      · rintro ⟨hxL, hxD⟩
        by_cases hxDₒ : x ∈ Dₒ
        · have h1 : x ∈ L₁ ∩ Dₒ := ⟨hxL, hxDₒ⟩
          rw [h₂] at h1
          exact image_mono (inter_subset_inter_right _ hDₒD) h1
        · have h1 : x ∈ L₁ \ Dₒ := ⟨hxL, hxDₒ⟩
          rw [h₁] at h1
          exact ⟨x, ⟨h1.1, hxD⟩, hAfix x hxD hxDₒ⟩
      · rintro ⟨y, ⟨hyL, hyD⟩, rfl⟩
        by_cases hyDₒ : y ∈ Dₒ
        · have h1 : u y ∈ u '' (L₀ ∩ Dₒ) := ⟨y, ⟨hyL, hyDₒ⟩, rfl⟩
          rw [← h₂] at h1
          exact ⟨h1.1, hDₒD h1.2⟩
        · rw [hAfix y hyD hyDₒ]
          have h1 : y ∈ L₀ \ Dₒ := ⟨hyL, hyDₒ⟩
          rw [← h₁] at h1
          exact ⟨h1.1, hyD⟩
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨fun v => (fun t => u (ρ v t)) '' Icc 0 1, fun v hv => ?_, fun v hv w hw hvw => ?_, ?_⟩
    · refine ⟨g v, hιg v (hdr v hv), fun t => u (ρ v t), ?_, ?_, rfl, ?_, ?_⟩
      · exact u.continuous.comp_continuousOn (hρc v hv)
      · intro t ht s hs hts
        exact (hρi v hv v hv t ht s hs (u.injective hts)).1
      · change u (ρ v 0) = m
        rw [hρ0, hum]
      · have h1 : ρ v 1 = f.symm (g v) := by
          change f.symm (g ((1 : ℝ) • v)) = _
          rw [one_smul]
        rw [← h1]
        exact hend v hv
    · apply Subset.antisymm
      · rintro x ⟨⟨t, ht, rfl⟩, s, hs, hx⟩
        obtain ⟨hst, hwv⟩ := hρi w hw v hv s hs t ht (u.injective hx)
        by_cases hs0 : s = 0
        · have ht0 : t = 0 := by rw [← hst, hs0]
          change u (ρ v t) = m
          rw [ht0, hρ0, hum]
        · exact absurd (hwv hs0).symm hvw
      · rintro x rfl
        have h0 : ∀ v' : ℂ, u (ρ v' 0) = x := fun v' => by rw [hρ0, hum]
        exact ⟨⟨0, h01, h0 v⟩, 0, h01, h0 w⟩
    · rw [hL₁D, hL₀D, image_iUnion₂]
      simp only [image_image]

end Arcs

/-! ### The cone disc at a marked point -/

section Disc

variable {Y : Type*} [TopologicalSpace Y] {ι : Y → ℂ}

/-- The open unit disc of a chart with values in a cone model is open. -/
theorem IsConeModel.isOpen_symm_image_ball (hι : IsConeModel ι) (f : OpenPartialHomeomorph S Y)
    (hft : f.target = ι ⁻¹' ball 0 2) : IsOpen (f.symm '' (ι ⁻¹' ball 0 1)) :=
  f.isOpen_image_symm_of_subset_target (isOpen_ball.preimage hι.isClosedEmbedding.continuous)
    (by rw [hft]; exact preimage_mono (ball_subset_ball one_le_two))

/-- The open unit disc of a chart with values in a cone model is preconnected. -/
theorem IsConeModel.isPreconnected_symm_image_ball (hι : IsConeModel ι)
    (f : OpenPartialHomeomorph S Y) (hft : f.target = ι ⁻¹' ball 0 2) :
    IsPreconnected (f.symm '' (ι ⁻¹' ball 0 1)) :=
  (hι.isPreconnected_preimage (convex_ball 0 1)).image _ (f.continuousOn_symm.mono
    (by rw [hft]; exact preimage_mono (ball_subset_ball one_le_two)))

/-- The closed unit disc of a chart with values in a cone model is compact. -/
theorem IsConeModel.isCompact_symm_image_closedBall (hι : IsConeModel ι)
    (f : OpenPartialHomeomorph S Y) (hft : f.target = ι ⁻¹' ball 0 2) :
    IsCompact (f.symm '' (ι ⁻¹' closedBall 0 1)) :=
  (hι.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 1)).image_of_continuousOn
    (f.continuousOn_symm.mono
      (by rw [hft]; exact preimage_mono (closedBall_subset_ball one_lt_two)))

end Disc

/-- **The cone disc.**  Let `K` and `L` be curve diagrams in general position and `m` a marked
point of `L` with an open neighbourhood `V` that contains no other marked point.  Then there are
an open preconnected set `Dₒ` containing `m` and a compact set `D ⊇ Dₒ` inside `V` (the open and
the closed unit disc of a chart in which `K` and `L` are stars) with the following property.
Let the homeomorphism `u` fix `m` and every point outside a compact set `A` that meets `D` inside
`Dₒ`, let `L₀` agree with `L` on `V`, and let `L₁` agree with `L₀` outside `Dₒ` and with the image
of `L₀` under `u` inside `Dₒ`.  Then `L₁` comes from `L₀` by a cone move at `m` relative to
`K`. -/
theorem InGeneralPosition.exists_coneMove_disc [T2Space S] {K L : Set S}
    (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L) (hKL : InGeneralPosition M K L) {m : S}
    (hmM : m ∈ M) (hmL : m ∈ L) {V : Set S} (hV : IsOpen V) (hmV : m ∈ V) (hVM : V ∩ M = {m}) :
    ∃ Dₒ D : Set S, IsOpen Dₒ ∧ IsPreconnected Dₒ ∧ m ∈ Dₒ ∧ Dₒ ⊆ D ∧ IsCompact D ∧ D ⊆ V ∧
      ∀ (u : S ≃ₜ S) (A L₀ L₁ : Set S), IsCompact A → (∀ x, x ∉ A → u x = x) → u m = m →
        A ∩ D ⊆ Dₒ → L₀ ∩ V = L ∩ V → L₁ \ Dₒ = L₀ \ Dₒ → L₁ ∩ Dₒ = u '' (L₀ ∩ Dₒ) →
        IsConeMove M K L₀ L₁ m := by
  have hKc : IsClosed K := hK.isCompact.isClosed
  have hLc : IsClosed L := hL.isCompact.isClosed
  -- a neighbourhood of `m` in which `m` is the only common point
  obtain ⟨N, hN, hNV, hinter⟩ : ∃ N ∈ 𝓝 m, N ⊆ V ∧ K ∩ L ∩ N ⊆ {m} := by
    by_cases hmK : m ∈ K
    · obtain ⟨U, hU, hKLU⟩ := hKL.1.2 m ⟨hmK, hmL⟩ hmM
      refine ⟨U ∩ V, Filter.inter_mem hU (hV.mem_nhds hmV), inter_subset_right, fun x hx => ?_⟩
      rw [← hKLU]
      exact ⟨hx.1, hx.2.1⟩
    · exact ⟨V ∩ Kᶜ, (hV.inter hKc.isOpen_compl).mem_nhds (show m ∈ V ∩ Kᶜ from ⟨hmV, hmK⟩),
        inter_subset_left, fun x hx => absurd hx.1.1 hx.2.2⟩
  have hacc : ∀ {T : Set S}, IsCurveDiagram M T → m ∈ T → m ∈ closure (T \ {m}) := by
    intro T hT h
    have hsub : T \ M ⊆ T \ {m} := fun x hx =>
      ⟨hx.1, fun hxm => hx.2 (by rw [mem_singleton_iff.1 hxm]; exact hmM)⟩
    exact closure_mono hsub (hT.mem_closure_diff ⟨h, hmM⟩)
  obtain ⟨dirs, -, hnorm, hstar⟩ := hKL.2.marked m (Or.inr hmL) hmM
  -- what does not depend on the kind of the chart
  have hsrc : ∀ {s : Set S}, m ∈ s → s ⊆ N → s ∩ M = {m} := by
    intro s hms hsN
    apply Subset.antisymm
    · intro x hx
      rw [← hVM]
      exact ⟨hNV (hsN hx.1), hx.2⟩
    · rintro x rfl
      exact ⟨hms, hmM⟩
  have hagree : ∀ {s L₀ : Set S}, s ⊆ N → L₀ ∩ V = L ∩ V → L₀ ∩ s = L ∩ s := by
    intro s L₀ hsN h
    ext x
    exact ⟨fun hx => ⟨mem_of_inter_eq h (hNV (hsN hx.2)) hx.1, hx.2⟩,
      fun hx => ⟨mem_of_inter_eq h.symm (hNV (hsN hx.2)) hx.1, hx.2⟩⟩
  rcases hstar with ⟨e, hme, hem, heKL⟩ | ⟨hpos, e, hme, hem, heKL⟩
  · -- a planar chart
    obtain ⟨f, dK, dL, hmf, hmf0, hft, hfN, hdisj, hdK, hdL, hKf, hLf⟩ :=
      isConeModel_id.exists_chart hKc hLc hnorm (fun u _ => ⟨u, rfl⟩) e hme hem heKL hN hinter
        (hacc hK) (hacc hL)
    have hBc : closedBall (0 : ℂ) 1 ⊆ f.target := by
      rw [hft]
      exact closedBall_subset_ball one_lt_two
    refine ⟨f.symm '' (id ⁻¹' ball 0 1), f.symm '' (id ⁻¹' closedBall 0 1),
      isConeModel_id.isOpen_symm_image_ball f hft,
      isConeModel_id.isPreconnected_symm_image_ball f hft,
      ⟨f m, by rw [mem_preimage, hmf0]; exact mem_ball_self one_pos, f.left_inv hmf⟩,
      image_mono ball_subset_closedBall, isConeModel_id.isCompact_symm_image_closedBall f hft,
      ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hNV (hfN (f.map_target (hBc hy)))
    · intro u A L₀ L₁ hA hu hum hAD hL₀ h₁ h₂
      have hL₀f : f '' (L₀ ∩ f.source) = id ⁻¹' star dL ∩ f.target := by
        rw [hagree hfN hL₀, hLf]
      obtain ⟨hA₀, arc, harc, hpair, hunion⟩ := isConeModel_id.exists_arcs f hmf hmf0 hft
        (fun v hv => hnorm v (hdL hv)) (fun v _ => ⟨v, rfl⟩) hL₀f u hA hu hum hAD h₁ h₂
      refine ⟨hmM, dK, dL, hdisj, fun v hv => ?_, Or.inl ⟨f, hmf, hmf0, hBc, hsrc hmf hfN, hKf,
        hL₀f, hA₀, arc, fun v hv => ?_, hpair, hunion⟩⟩
      · rcases Finset.mem_union.1 hv with h | h
        · exact hnorm v (hdK h)
        · exact hnorm v (hdL h)
      · obtain ⟨y, rfl, hy⟩ := harc v hv
        exact hy
  · -- a half-planar chart
    have hdr : ∀ u ∈ dirs, u ∈ range fun z : halfPlane => (z : ℂ) := fun u hu =>
      ⟨⟨u, (hpos u hu).le⟩, rfl⟩
    obtain ⟨f, dK, dL, hmf, hmf0, hft, hfN, hdisj, hdK, hdL, hKf, hLf⟩ :=
      isConeModel_val.exists_chart hKc hLc hnorm hdr e hme hem heKL hN hinter (hacc hK) (hacc hL)
    have hball : (fun z : halfPlane => (z : ℂ)) ⁻¹' ball 0 1 =
        {z : halfPlane | ‖(z : ℂ)‖ < 1} := by
      ext z
      exact mem_ball_zero_iff
    have hcball : (fun z : halfPlane => (z : ℂ)) ⁻¹' closedBall 0 1 =
        {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} := by
      ext z
      exact mem_closedBall_zero_iff
    have hBc : {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} ⊆ f.target := by
      rw [hft, ← hcball]
      exact preimage_mono (closedBall_subset_ball one_lt_two)
    refine ⟨f.symm '' ((fun z : halfPlane => (z : ℂ)) ⁻¹' ball 0 1),
      f.symm '' ((fun z : halfPlane => (z : ℂ)) ⁻¹' closedBall 0 1),
      isConeModel_val.isOpen_symm_image_ball f hft,
      isConeModel_val.isPreconnected_symm_image_ball f hft,
      ⟨f m, by rw [mem_preimage, hmf0]; exact mem_ball_self one_pos, f.left_inv hmf⟩,
      image_mono (preimage_mono ball_subset_closedBall),
      isConeModel_val.isCompact_symm_image_closedBall f hft, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hNV (hfN (f.map_target (hBc (hcball ▸ hy))))
    · intro u A L₀ L₁ hA hu hum hAD hL₀ h₁ h₂
      have hL₀f : f '' (L₀ ∩ f.source) =
          (fun z : halfPlane => (z : ℂ)) ⁻¹' star dL ∩ f.target := by
        rw [hagree hfN hL₀, hLf]
      obtain ⟨hA₀, arc, harc, hpair, hunion⟩ := isConeModel_val.exists_arcs f hmf hmf0 hft
        (fun v hv => hnorm v (hdL hv)) (fun v hv => hdr v (hdL hv)) hL₀f u hA hu hum hAD h₁ h₂
      rw [hball] at hA₀
      rw [hcball] at hunion
      refine ⟨hmM, dK, dL, hdisj, fun v hv => ?_, Or.inr ⟨f, hmf, hmf0, hBc, hsrc hmf hfN,
        fun v hv => ?_, hKf, hL₀f, hA₀, arc, harc, hpair, hunion⟩⟩
      · rcases Finset.mem_union.1 hv with h | h
        · exact hnorm v (hdK h)
        · exact hnorm v (hdL h)
      · rcases Finset.mem_union.1 hv with h | h
        · exact hpos v (hdK h)
        · exact hpos v (hdL h)

end MarkedSurface
