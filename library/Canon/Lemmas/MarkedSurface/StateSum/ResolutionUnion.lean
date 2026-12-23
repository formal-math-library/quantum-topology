/-
A resolution of one of two transverse diagrams, carried out away from the other diagram.
-/
import Canon.MarkedSurface.Lamination
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.ResolutionChartChange
import Canon.Lemmas.MarkedSurface.StarRigidity

/-!
# Resolving a crossing of one of two transverse diagrams

Let `K` and `L` be subsets of a Hausdorff space with a closed set `M` of marked points, where
`K` is closed and transverse to `L`.  A crossing `p` of `L` does not lie on `K`, so it can be
resolved in a chart whose domain misses `K`.  The two resolutions of `L` obtained in such a
chart are ambient isotopic to the members of any given pair of resolutions of `L` at `p`, they
are transverse to `K`, and their unions with `K` are the two resolutions of `K ∪ L` at `p`.

* `MarkedSurface.Transverse.notMem_of_planarAt_cross`: a crossing of one of two transverse
  subsets does not lie on the other.
* `MarkedSurface.IsResolution.exists_disjoint`: a crossing can be resolved in a chart whose
  domain misses a given closed set that does not contain the crossing.
* `MarkedSurface.IsResolution.exists_union_of_isClosed`: a resolution of one of two transverse
  diagrams is ambient isotopic to one carried out away from the other diagram, which resolves
  their union.
-/

open Set Topology
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- A crossing of one of two transverse subsets does not lie on the other: a point `p` that is
not marked and at which `L` is two crossing lines in a planar chart is not a point of a subset
`K` transverse to `L`, because at a common point `L` is a line in a planar chart. -/
theorem Transverse.notMem_of_planarAt_cross {M K L : Set S} {p : S} (h : Transverse M K L)
    (hpM : p ∉ M) (hp : PlanarAt L p cross) : p ∉ K := by
  intro hpK
  obtain ⟨e, hpe, hp0, hLe⟩ := hp
  have hpL : p ∈ L := by
    rw [(image_inter_source_eq_iff e).1 hLe p hpe, hp0]
    exact Or.inl rfl
  obtain ⟨e', hpe', hp0', -, hLe'⟩ := h.1 p ⟨hpK, hpL⟩ hpM
  refine not_line_and_cross (K := L) (p := p)
    (e'.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)) e hpe' ?_ ?_ hpe hp0
    hLe
  · change Complex.I * e' p = 0
    rw [hp0', mul_zero]
  · rw [image_inter_source_eq_iff]
    intro x hx
    change x ∈ L ↔ (Complex.I * e' x).im = 0
    rw [Complex.I_mul_im]
    exact (image_inter_source_eq_iff e').1 hLe' x hx

/-- The subset of `S` that agrees with `L` outside the domain of the chart `g` and is `A` in the
chart. -/
private theorem image_implant (g : OpenPartialHomeomorph S ℂ) (L : Set S) (A : Set ℂ) :
    g '' ((L \ g.source ∪ g.symm '' (A ∩ g.target)) ∩ g.source) = A ∩ g.target ∧
      (L \ g.source ∪ g.symm '' (A ∩ g.target)) \ g.source = L \ g.source := by
  constructor
  · rw [image_inter_source_eq_iff]
    intro x hx
    constructor
    · rintro (⟨-, hxs⟩ | ⟨z, ⟨hzA, hzt⟩, rfl⟩)
      · exact absurd hx hxs
      · rwa [g.right_inv hzt]
    · intro hxA
      exact Or.inr ⟨g x, ⟨hxA, g.map_source hx⟩, g.left_inv hx⟩
  · ext x
    constructor
    · rintro ⟨⟨hxL, -⟩ | ⟨z, ⟨-, hzt⟩, rfl⟩, hxs⟩
      · exact ⟨hxL, hxs⟩
      · exact absurd (g.map_target hzt) hxs
    · rintro ⟨hxL, hxs⟩
      exact ⟨Or.inl ⟨hxL, hxs⟩, hxs⟩

/-- **Resolving a crossing away from a closed set.**  If `L` has a resolution at the point `p`
and `F` is a closed set that does not contain `p`, then `L` is resolved at `p` in a planar chart
`g` whose domain does not meet `F`: the chart sends `p` to the origin, its image contains the
square `|re z| + |im z| ≤ 1`, no marked point lies over that square, `L` is the cross in the
chart, and `N₁`, `N₂` are the two smoothings of the cross in the chart and agree with `L` outside
it. -/
theorem IsResolution.exists_disjoint {M L L₁ L₂ F : Set S} {p : S} (hF : IsClosed F)
    (hpF : p ∉ F) (h : IsResolution M L p L₁ L₂) :
    ∃ (g : OpenPartialHomeomorph S ℂ) (N₁ N₂ : Set S), Disjoint g.source F ∧ p ∈ g.source ∧
      g p = 0 ∧ {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ g.target ∧
      (∀ x ∈ g.source ∩ M, 1 < |(g x).re| + |(g x).im|) ∧
      g '' (L ∩ g.source) = cross ∩ g.target ∧
      g '' (N₁ ∩ g.source) = smoothing 1 ∩ g.target ∧
      g '' (N₂ ∩ g.source) = smoothing (-1) ∩ g.target ∧
      N₁ \ g.source = L \ g.source ∧ N₂ \ g.source = L \ g.source := by
  obtain ⟨e, hp, hp0, -, hMe, hK, -⟩ := h
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Fᶜ) :=
    e.isOpen_inter_preimage_symm hF.isOpen_compl
  have h0 : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' Fᶜ := by
    rw [← hp0]
    exact ⟨e.map_source hp, by rwa [mem_preimage, e.left_inv hp]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  obtain ⟨r, hr0, hr1, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r < ε :=
    ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _,
      (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  have hc : 0 < r⁻¹ := inv_pos.2 hr0
  have hc1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 hr1
  set g : OpenPartialHomeomorph S ℂ :=
    (e.restrOpen Fᶜ hF.isOpen_compl).transHomeomorph (Homeomorph.smulOfNeZero r⁻¹ hc.ne')
    with hg
  have hgs : ∀ x, x ∈ g.source ↔ x ∈ e.source ∧ x ∉ F := fun x => Iff.rfl
  have hgx : ∀ x, g x = r⁻¹ • e x := fun x => rfl
  have hgt : ∀ z, z ∈ g.target ↔ r • z ∈ e.target ∩ e.symm ⁻¹' Fᶜ := fun z => by
    rw [hg, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      Homeomorph.smulOfNeZero_symm_apply, inv_inv]
    rfl
  have hKg : g '' (L ∩ g.source) = cross ∩ g.target := by
    rw [image_inter_source_eq_iff]
    intro x hx
    rw [hgx, smul_mem_cross_iff hc.ne']
    exact (image_inter_source_eq_iff e).1 hK x ((hgs x).1 hx).1
  refine ⟨g, _, _, disjoint_left.2 fun x hx => ((hgs x).1 hx).2, (hgs p).2 ⟨hp, hpF⟩, ?_, ?_, ?_,
    hKg, (image_implant g L (smoothing 1)).1, (image_implant g L (smoothing (-1))).1,
    (image_implant g L (smoothing 1)).2, (image_implant g L (smoothing (-1))).2⟩
  · rw [hgx, hp0, smul_zero]
  · intro z hz
    rw [hgt]
    refine hball ?_
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) hrε
    rw [abs_re_add_abs_im_smul hr0.le]
    exact mul_le_of_le_one_right hr0.le hz
  · rintro x ⟨hx, hxM⟩
    rw [hgx, abs_re_add_abs_im_smul hc.le]
    have h1 : 1 < |(e x).re| + |(e x).im| := hMe x ⟨((hgs x).1 hx).1, hxM⟩
    calc (1 : ℝ) ≤ r⁻¹ := hc1
      _ = r⁻¹ * 1 := (mul_one _).symm
      _ < r⁻¹ * (|(e x).re| + |(e x).im|) := mul_lt_mul_of_pos_left h1 hc

/-- The two resolutions of a crossing are not ordered: complex conjugation of the chart exchanges
the two smoothings of the cross. -/
private theorem isResolution_comm {M K K₁ K₂ : Set S} {p : S} (h : IsResolution M K p K₁ K₂) :
    IsResolution M K p K₂ K₁ := by
  obtain ⟨e, hp, hp0, hsq, hM, hK, hK₁, hK₂, h1, h2⟩ := h
  rw [image_inter_source_eq_iff] at hK hK₁ hK₂
  have hre : ∀ z : ℂ, (Complex.conjLIE z).re = z.re := fun z => Complex.conj_re z
  have him : ∀ z : ℂ, (Complex.conjLIE z).im = -z.im := fun z => Complex.conj_im z
  refine ⟨e.transHomeomorph Complex.conjLIE.toHomeomorph, hp, ?_, ?_, ?_, ?_, ?_, ?_, h2, h1⟩
  · change Complex.conjLIE (e p) = 0
    rw [hp0, map_zero]
  · intro z hz
    change Complex.conjLIE.toHomeomorph.symm z ∈ e.target
    refine hsq ?_
    have hz' : |z.re| + |z.im| ≤ 1 := hz
    change |(Complex.conjLIE.symm z).re| + |(Complex.conjLIE.symm z).im| ≤ 1
    rwa [Complex.conjLIE_symm, hre, him, abs_neg]
  · intro x hx
    change 1 < |(Complex.conjLIE (e x)).re| + |(Complex.conjLIE (e x)).im|
    rw [hre, him, abs_neg]
    exact hM x hx
  · rw [image_inter_source_eq_iff]
    intro x hx
    change x ∈ K ↔ (Complex.conjLIE (e x)).re = 0 ∨ (Complex.conjLIE (e x)).im = 0
    rw [hre, him, neg_eq_zero]
    exact hK x hx
  · rw [image_inter_source_eq_iff]
    intro x hx
    change x ∈ K₂ ↔ starRingEnd ℂ (e x) ∈ smoothing 1
    rw [conj_mem_smoothing_iff]
    exact hK₂ x hx
  · rw [image_inter_source_eq_iff]
    intro x hx
    change x ∈ K₁ ↔ starRingEnd ℂ (e x) ∈ smoothing (-1)
    rw [conj_mem_smoothing_iff, neg_neg]
    exact hK₁ x hx

variable [T2Space S]

/-- Let `K` be a closed set and let `N` be a smoothing of the cross `L` in a chart `g` whose
domain misses `K`, equal to `L` outside the chart.  If `K` is transverse to `L`, then `K` is
transverse to `N`. -/
private theorem Transverse.of_resolution {M K L N : Set S} {ε : ℝ}
    (g : OpenPartialHomeomorph S ℂ) (hgK : Disjoint g.source K)
    (hD : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ g.target)
    (hL : g '' (L ∩ g.source) = cross ∩ g.target)
    (hN : g '' (N ∩ g.source) = smoothing ε ∩ g.target)
    (hout : N \ g.source = L \ g.source) (h : Transverse M K L) : Transverse M K N := by
  have hclosed : IsClosed (g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}) :=
    (isCompact_square.image_of_continuousOn (g.continuousOn_symm.mono hD)).isClosed
  have hiff : ∀ x ∉ g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}, (x ∈ N ↔ x ∈ L) := fun x hx =>
    mem_resolution_iff_of_notMem g hL hN hout hx
  have hKB : ∀ x ∈ K, x ∉ g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} := by
    rintro x hxK ⟨z, hz, rfl⟩
    exact disjoint_left.1 hgK (g.map_target (hD hz)) hxK
  refine ⟨fun q hq hqM => ?_, fun q hq hqM => ?_⟩
  · obtain ⟨e, hqe, hq0, hKe, hLe⟩ := h.1 q ⟨hq.1, (hiff q (hKB q hq.1)).1 hq.2⟩ hqM
    refine ⟨e.restrOpen _ hclosed.isOpen_compl, ⟨hqe, hKB q hq.1⟩, hq0, ?_, ?_⟩
    · rw [image_inter_source_eq_iff]
      rintro x ⟨hx, -⟩
      exact (image_inter_source_eq_iff e).1 hKe x hx
    · rw [image_inter_source_eq_iff]
      rintro x ⟨hx, hxB⟩
      exact (hiff x hxB).trans ((image_inter_source_eq_iff e).1 hLe x hx)
  · obtain ⟨U, hU, hKLU⟩ := h.2 q ⟨hq.1, (hiff q (hKB q hq.1)).1 hq.2⟩ hqM
    refine ⟨U, hU, ?_⟩
    rw [← hKLU]
    ext x
    constructor
    · rintro ⟨⟨hxK, hxN⟩, hxU⟩
      exact ⟨⟨hxK, (hiff x (hKB x hxK)).1 hxN⟩, hxU⟩
    · rintro ⟨⟨hxK, hxL⟩, hxU⟩
      exact ⟨⟨hxK, (hiff x (hKB x hxK)).2 hxL⟩, hxU⟩

/-- **A resolution of one of two transverse diagrams.**  On a Hausdorff space with a closed set
`M` of marked points, let `K` and `L` be curve diagrams in transverse position whose union is a
curve diagram, and let `L₁`, `L₂` be the two resolutions of `L` at a crossing `p`.  Then `L₁`
and `L₂` are ambient isotopic to curve diagrams `L₁'` and `L₂'`, both transverse to `K`, such
that `K ∪ L₁'` and `K ∪ L₂'` are curve diagrams and are the two resolutions of `K ∪ L` at
`p`. -/
theorem IsResolution.exists_union_of_isClosed {M K L L₁ L₂ : Set S} {p : S} (hM : IsClosed M)
    (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L) (hKL : Transverse M K L)
    (hu : IsCurveDiagram M (K ∪ L)) (h : IsResolution M L p L₁ L₂) :
    ∃ L₁' L₂' : Set S, AmbientIsotopic M L₁ L₁' ∧ AmbientIsotopic M L₂ L₂' ∧
      IsCurveDiagram M L₁' ∧ IsCurveDiagram M L₂' ∧
      Transverse M K L₁' ∧ Transverse M K L₂' ∧
      IsCurveDiagram M (K ∪ L₁') ∧ IsCurveDiagram M (K ∪ L₂') ∧
      IsResolution M (K ∪ L) p (K ∪ L₁') (K ∪ L₂') := by
  have hpK : p ∉ K := by
    obtain ⟨e, hp, hp0, -, hMe, hLe, -⟩ := h
    refine hKL.notMem_of_planarAt_cross (fun hpM => ?_) ⟨e, hp, hp0, hLe⟩
    have := hMe p ⟨hp, hpM⟩
    rw [hp0] at this
    norm_num at this
  obtain ⟨g, N₁, N₂, hgK, hp, hp0, hD, hMg, hLg, hN₁, hN₂, hout₁, hout₂⟩ :=
    h.exists_disjoint hK.isCompact.isClosed hpK
  have hN : IsResolution M L p N₁ N₂ := ⟨g, hp, hp0, hD, hMg, hLg, hN₁, hN₂, hout₁, hout₂⟩
  have hunion : ∀ {A B : Set S} {X : Set ℂ}, g '' (A ∩ g.source) = X ∩ g.target →
      g '' ((K ∪ A) ∩ g.source) = X ∩ g.target := by
    intro A B X hA
    rw [image_inter_source_eq_iff] at hA ⊢
    intro x hx
    rw [← hA x hx]
    exact ⟨fun hxu => hxu.resolve_left (disjoint_left.1 hgK hx), Or.inr⟩
  have hNu : IsResolution M (K ∪ L) p (K ∪ N₁) (K ∪ N₂) :=
    ⟨g, hp, hp0, hD, hMg, hunion (B := L) hLg, hunion (B := L) hN₁, hunion (B := L) hN₂,
      by rw [union_sdiff_distrib, union_sdiff_distrib, hout₁],
      by rw [union_sdiff_distrib, union_sdiff_distrib, hout₂]⟩
  have ht₁ : Transverse M K N₁ := Transverse.of_resolution g hgK hD hLg hN₁ hout₁ hKL
  have ht₂ : Transverse M K N₂ := Transverse.of_resolution g hgK hD hLg hN₂ hout₂ hKL
  rcases h.ambientIsotopic_or hM hN with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩
  · exact ⟨N₁, N₂, a₁, a₂, hN.isCurveDiagram_left hL, hN.isCurveDiagram_right hL, ht₁, ht₂,
      hNu.isCurveDiagram_left hu, hNu.isCurveDiagram_right hu, hNu⟩
  · exact ⟨N₂, N₁, a₁, a₂, hN.isCurveDiagram_right hL, hN.isCurveDiagram_left hL, ht₂, ht₁,
      hNu.isCurveDiagram_right hu, hNu.isCurveDiagram_left hu, isResolution_comm hNu⟩

end MarkedSurface
