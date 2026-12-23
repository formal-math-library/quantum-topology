/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.CocoreSlide.Turn
import Canon.Lemmas.Skein.Relative.OffCocores
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# General position of a relative framed link over a segment of the disc

Let `D` be a smooth embedding of the plane in a surface `F`, and let a parametrised relative
framed link of the dented thickened surface have centre lines which pass over the segment from
`w` to `w'` finitely often and with shadows not parallel to the segment.  A shear of the
thickened surface along the segment, by an amount proportional to the height, moves the link to
one in general position over the segment (`Skein.Dent.IsWallGeneric`): points of centre lines
over one point of the segment lie at different heights, so the shear separates their shadows,
and it tilts the bands which are vertical over the segment.  The shear preserves the distance of
a shadow to the line of the segment, so the centre lines pass over the segment for the same
parameters as before, and their shadows are still not parallel to it.

## Main results

* `Skein.IsRelLinkParam.isCompact_relCoreSet`: the centre lines of a parametrised relative framed
  link form a compact set.
* `Skein.Dent.fderiv_invFun_ne_zero_or`: the shadow and the height of an immersed band cannot
  both be stationary in one direction.
* `Skein.Dent.fderiv_invFun_planeLift_shift`: the differential of the shadow of a sheared band.
* `Skein.Dent.subsingleton_setOf_not_injective_fderiv_invFun_planeLift_shift`: all shears but
  one tilt a band off the vertical.
* `Skein.Dent.add_smul_mem_segment_iff`: a small shear along a segment keeps the points over it.
* `Skein.Dent.exists_isWallGeneric`: general position over a segment.
-/

open Set Function
open scoped Manifold ContDiff Topology NNReal RealInnerProductSpace

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The centre lines of the bands of a parametrised relative framed link form a compact set. -/
theorem IsRelLinkParam.isCompact_relCoreSet [T2Space W] [IsManifold I ∞ W] {N : Set W}
    {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) : IsCompact (relCoreSet b a) := by
  have heq : relCoreSet b a = (⋃ i, (fun s : ℝ => b i (s, 0)) '' Icc (0 : ℝ) 1) ∪
      ⋃ j, (fun s : ℝ => a j (s, 0)) '' Icc (0 : ℝ) 1 := by
    ext x
    simp only [relCoreSet, mem_ofPred_eq, mem_union, mem_iUnion, mem_image, mem_Icc]
    constructor
    · rintro (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
      · refine Or.inl ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
        have h1 := h.1.apply_add_int i (Int.fract s) 0 ⌊s⌋
        rw [Int.fract_add_floor] at h1
        exact h1.symm
      · exact Or.inr ⟨j, s, ⟨hs0, hs1⟩, rfl⟩
    · rintro (⟨i, s, -, rfl⟩ | ⟨j, s, hs, rfl⟩)
      · exact Or.inl ⟨i, s, rfl⟩
      · exact Or.inr ⟨j, s, hs.1, hs.2, rfl⟩
  rw [heq]
  exact (isCompact_iUnion fun i => isCompact_Icc.image (h.contMDiff_bandCore i).continuous).union
    (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (h.continuousOn_arcCore j))

namespace Dent

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- **The shadow and the height of an immersed band.**  Let `g` be a map of the plane into the
thickened surface which is smooth at `p₀` with injective differential, and let `g p₀` be an
interior point over the image of `D`.  Then the plane coordinate and the height of `g` are not
both stationary at `p₀` in a direction `q ≠ 0`. -/
theorem fderiv_invFun_ne_zero_or [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {g : ℝ × ℝ → F × unitInterval} {p₀ : ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) ∞ g p₀) (hr : (g p₀).1 ∈ range D)
    (hint : (J.prod (𝓡∂ 1)).IsInteriorPoint (g p₀))
    (himm : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) g p₀)) {q : ℝ × ℝ} (hq : q ≠ 0) :
    fderiv ℝ (fun p => invFun D (g p).1) p₀ q ≠ 0 ∨
      fderiv ℝ (fun p => ((g p).2 : ℝ)) p₀ q ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨hZ0, hT0⟩ := hcon
  have hinj : Injective D := hD.isEmbedding.injective
  have hopen : IsOpen (range D) := (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range
  have hZ : ContDiffAt ℝ ∞ (fun p => invFun D (g p).1) p₀ := contDiffAt_invFun_fst hJ hD hg hr
  have hT : ContDiffAt ℝ ∞ (fun p => ((g p).2 : ℝ)) p₀ :=
    contMDiffAt_iff_contDiffAt.1
      (contMDiff_subtypeVal_Icc.contMDiffAt.comp p₀ (contMDiffAt_snd.comp p₀ hg))
  have hTmem : ((g p₀).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    have h1 : g p₀ ∈ (J.prod (𝓡∂ 1)).interior (F × unitInterval) := hint
    rw [ModelWithCorners.interior_prod] at h1
    exact Fibred.isInteriorPoint_unitInterval_iff.1 h1.2
  -- the inverse of the coordinates `(plane coordinate, height)`
  set G : EuclideanSpace ℝ (Fin 2) × ℝ → F × unitInterval :=
    fun y => (D y.1, projIcc 0 1 zero_le_one y.2) with hGdef
  have hG : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (J.prod (𝓡∂ 1)) ∞ G
      (invFun D (g p₀).1, ((g p₀).2 : ℝ)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
        (invFun D (g p₀).1, ((g p₀).2 : ℝ)) := contDiff_fst.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) ∞
        (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
        (invFun D (g p₀).1, ((g p₀).2 : ℝ)) := contDiff_snd.contMDiff.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one)
        ((Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (invFun D (g p₀).1, ((g p₀).2 : ℝ))) :=
      contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds hTmem.1 hTmem.2)
    exact ContMDiffAt.prodMk (hD.isImmersion.contMDiff.contMDiffAt.comp _ h1) (h3.comp _ h2)
  have heq : g =ᶠ[𝓝 p₀] G ∘ fun p => (invFun D (g p).1, ((g p).2 : ℝ)) := by
    have h1 : ∀ᶠ p in 𝓝 p₀, (g p).1 ∈ range D :=
      (continuous_fst.continuousAt.comp hg.continuousAt).preimage_mem_nhds (hopen.mem_nhds hr)
    filter_upwards [h1] with p hp
    obtain ⟨z, hz⟩ := hp
    refine Prod.ext ?_ ?_
    · simp only [hGdef, comp_apply]
      rw [← hz, leftInverse_invFun hinj z]
    · simp only [hGdef, comp_apply]
      rw [projIcc_val]
  have hZT : HasFDerivAt (fun p => (invFun D (g p).1, ((g p).2 : ℝ)))
      ((fderiv ℝ (fun p => invFun D (g p).1) p₀).prod (fderiv ℝ (fun p => ((g p).2 : ℝ)) p₀))
      p₀ :=
    (hZ.differentiableAt (by simp)).hasFDerivAt.prodMk (hT.differentiableAt (by simp)).hasFDerivAt
  have hmd : mfderiv 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) g p₀ =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (J.prod (𝓡∂ 1)) G
        (invFun D (g p₀).1, ((g p₀).2 : ℝ))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
          (fun p => (invFun D (g p).1, ((g p).2 : ℝ))) p₀) := by
    rw [heq.mfderiv_eq]
    exact mfderiv_comp p₀ (hG.mdifferentiableAt (by simp))
      hZT.differentiableAt.mdifferentiableAt
  have h0 : mfderiv 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) g p₀ q = 0 := by
    rw [hmd, mfderiv_eq_fderiv, hZT.fderiv]
    have h2 : ((fderiv ℝ (fun p => invFun D (g p).1) p₀).prod
        (fderiv ℝ (fun p => ((g p).2 : ℝ)) p₀)) q = 0 := by
      rw [ContinuousLinearMap.prod_apply, hZ0, hT0]
      rfl
    change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (J.prod (𝓡∂ 1)) G
        (invFun D (g p₀).1, ((g p₀).2 : ℝ))) (((fderiv ℝ (fun p => invFun D (g p).1) p₀).prod
        (fderiv ℝ (fun p => ((g p).2 : ℝ)) p₀)) q) = 0
    rw [h2]
    exact map_zero _
  exact hq (himm (h0.trans (map_zero _).symm))

/-- **The shadow of a sheared band.**  Let `g` be a map of the plane into the thickened surface,
smooth at `p₀`, with `g p₀` over the image of `D`, and let the cut-off `β` be the height, up to
the height `1`, near the plane coordinate and the height of `g p₀`.  Then the lift of the
cut-off translation by `β v` adds to the differential of the plane coordinate of `g` at `p₀` the
differential of the height times `v`. -/
theorem fderiv_invFun_planeLift_shift [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (v : EuclideanSpace ℝ (Fin 2))
    {g : ℝ × ℝ → F × unitInterval} {p₀ : ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) ∞ g p₀) (hr : (g p₀).1 ∈ range D)
    (hβ : ∀ᶠ q in 𝓝 (invFun D (g p₀).1, ((g p₀).2 : ℝ)), q.2 ≤ 1 → β q = q.2) :
    fderiv ℝ (fun p => invFun D (planeLift D (shift β v 1) (g p)).1) p₀ =
      fderiv ℝ (fun p => invFun D (g p).1) p₀ +
        (fderiv ℝ (fun p => ((g p).2 : ℝ)) p₀).smulRight v := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hopen : IsOpen (range D) := (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range
  have hZ : ContDiffAt ℝ ∞ (fun p => invFun D (g p).1) p₀ := contDiffAt_invFun_fst hJ hD hg hr
  have hT : ContDiffAt ℝ ∞ (fun p => ((g p).2 : ℝ)) p₀ :=
    contMDiffAt_iff_contDiffAt.1
      (contMDiff_subtypeVal_Icc.contMDiffAt.comp p₀ (contMDiffAt_snd.comp p₀ hg))
  have h1 : ∀ᶠ p in 𝓝 p₀, (g p).1 ∈ range D :=
    (continuous_fst.continuousAt.comp hg.continuousAt).preimage_mem_nhds (hopen.mem_nhds hr)
  have hcont : ContinuousAt (fun p => (invFun D (g p).1, ((g p).2 : ℝ))) p₀ :=
    hZ.continuousAt.prodMk hT.continuousAt
  have heq : (fun p => invFun D (planeLift D (shift β v 1) (g p)).1) =ᶠ[𝓝 p₀]
      fun p => invFun D (g p).1 + ((g p).2 : ℝ) • v := by
    filter_upwards [h1, hcont.eventually hβ] with p hp hβp
    simp only [planeLift]
    rw [if_pos hp, leftInverse_invFun hinj]
    simp only [shift, one_mul]
    rw [hβp (g p).2.2.2]
  rw [heq.fderiv_eq]
  exact ((hZ.differentiableAt (by simp)).hasFDerivAt.add
    ((hT.differentiableAt (by simp)).hasFDerivAt.smul_const v)).fderiv

/-- **All shears but one tilt a band off the vertical.**  Let `A` be the differential of the
shadow of a band in the plane and `c` the differential of its height, at a point at which the
shadow of the centre line is not parallel to the vector `e ≠ 0` and the band is immersed.  Then
`A + ν c e` is injective for all `ν` but at most one. -/
theorem subsingleton_setOf_not_injective_add_smulRight {e : EuclideanSpace ℝ (Fin 2)}
    (he : e ≠ 0) {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} {c : ℝ × ℝ →L[ℝ] ℝ}
    (hA : ∀ x : ℝ, A (1, 0) ≠ x • e) (hker : ∀ q : ℝ × ℝ, q ≠ 0 → A q ≠ 0 ∨ c q ≠ 0) :
    {ν : ℝ | ¬ Injective (A + c.smulRight (ν • e))}.Subsingleton := by
  have hee : ⟪e, e⟫ ≠ 0 := fun h0 => he (inner_self_eq_zero.1 h0)
  have hα : ⟪A (1, 0), turn e⟫ ≠ 0 := fun h0 => by
    obtain ⟨x, hx⟩ := (exists_eq_smul_iff he).2 h0
    exact hA x hx
  -- the vector `q₀` spans the directions whose image under `A` is parallel to `e`
  set q₀ : ℝ × ℝ := (-⟪A (0, 1), turn e⟫, ⟪A (1, 0), turn e⟫) with hq₀
  have hq₀ne : q₀ ≠ 0 := fun h0 => hα (congrArg Prod.snd h0)
  have hdec : ∀ q : ℝ × ℝ, q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := fun q => by
    ext <;> simp
  have hAq : ∀ q : ℝ × ℝ,
      ⟪A q, turn e⟫ = q.1 * ⟪A (1, 0), turn e⟫ + q.2 * ⟪A (0, 1), turn e⟫ := fun q => by
    conv_lhs => rw [hdec q]
    rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hAq₀ : ⟪A q₀, turn e⟫ = 0 := by
    rw [hAq]
    simp only [hq₀]
    ring
  have hbad : ∀ ν : ℝ, ¬ Injective (A + c.smulRight (ν • e)) →
      ⟪A q₀, e⟫ + ν * c q₀ * ⟪e, e⟫ = 0 := by
    intro ν hν
    obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ × ℝ, (A + c.smulRight (ν • e)) q = 0 ∧ q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hν ((injective_iff_map_eq_zero _).2 hcon)
    have h1 : ⟪A q, turn e⟫ = 0 := by
      have h2 : A q = -((c q * ν) • e) := by
        rw [eq_neg_iff_add_eq_zero]
        simpa [smul_smul] using hq0
      rw [h2, inner_neg_left, real_inner_smul_left, inner_turn, mul_zero, neg_zero]
    rw [hAq] at h1
    have h3 : ⟪A (1, 0), turn e⟫ • q = q.2 • q₀ := by
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, hq₀]
        linarith
      · simp only [Prod.smul_snd, smul_eq_mul, hq₀]
        ring
    have hq2 : q.2 ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at h3
      exact hq ((smul_eq_zero.1 h3).resolve_left hα)
    have h4 : (A + c.smulRight (ν • e)) q₀ = 0 := by
      have h5 : q.2 • (A + c.smulRight (ν • e)) q₀ = 0 := by
        rw [← map_smul, ← h3, map_smul, hq0, smul_zero]
      exact (smul_eq_zero.1 h5).resolve_left hq2
    have h6 := congrArg (fun z => ⟪z, e⟫) h4
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      inner_add_left, real_inner_smul_left, inner_zero_left] at h6
    linarith
  intro ν hν ν' hν'
  have h1 := hbad ν hν
  have h2 := hbad ν' hν'
  by_contra hne
  have h3 : c q₀ = 0 := by
    have h4 : (ν - ν') * c q₀ * ⟪e, e⟫ = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rcases mul_eq_zero.1 h5 with h6 | h6
      · exact absurd (sub_eq_zero.1 h6) hne
      · exact h6
    · exact absurd h5 hee
  have h4 : ⟪A q₀, e⟫ = 0 := by
    rw [h3] at h1
    linarith
  rcases hker q₀ hq₀ne with h5 | h5
  · exact h5 (eq_zero_of_inner_eq_zero he h4 hAq₀)
  · exact h5 h3

/-- The velocity of the shadow of a centre line is the differential of the shadow of the band in
the direction of the centre line. -/
theorem deriv_invFun_eq_fderiv [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {g : ℝ × ℝ → F × unitInterval} {s : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) ∞ g (s, 0)) (hr : (g (s, 0)).1 ∈ range D) :
    deriv (fun s => invFun D (g (s, 0)).1) s =
      fderiv ℝ (fun p => invFun D (g p).1) (s, 0) (1, 0) := by
  have hZ : ContDiffAt ℝ ∞ (fun p => invFun D (g p).1) (s, 0) := contDiffAt_invFun_fst hJ hD hg hr
  have h1 : HasDerivAt (fun s' : ℝ => ((s', (0 : ℝ)) : ℝ × ℝ)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
  exact ((hZ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h1).deriv

/-- **A shear along `e` keeps the shadows of the centre lines off the direction `e`.**  In the
situation of `Skein.Dent.fderiv_invFun_planeLift_shift`, for the translation by `ν β e`: if the
shadow of the centre line of `g` is not parallel to `e` at the parameter `s`, neither is the
shadow of the centre line of the sheared band. -/
theorem fderiv_invFun_planeLift_shift_ne_smul [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (e : EuclideanSpace ℝ (Fin 2)) (ν : ℝ)
    {g : ℝ × ℝ → F × unitInterval} {s : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) ∞ g (s, 0)) (hr : (g (s, 0)).1 ∈ range D)
    (hβ : ∀ᶠ q in 𝓝 (invFun D (g (s, 0)).1, ((g (s, 0)).2 : ℝ)), q.2 ≤ 1 → β q = q.2)
    (ht : ∀ x : ℝ, deriv (fun s => invFun D (g (s, 0)).1) s ≠ x • e) (x : ℝ) :
    fderiv ℝ (fun p => invFun D (planeLift D (shift β (ν • e) 1) (g p)).1) (s, 0) (1, 0) ≠
      x • e := by
  rw [fderiv_invFun_planeLift_shift hJ hD (ν • e) hg hr hβ]
  intro h0
  refine ht (x - fderiv ℝ (fun p => ((g p).2 : ℝ)) (s, 0) (1, 0) * ν) ?_
  rw [deriv_invFun_eq_fderiv hJ hD hg hr, sub_smul, ← h0]
  simp [smul_smul]

/-- **All shears along `e` but one tilt a band off the vertical.**  In the situation of
`Skein.Dent.fderiv_invFun_planeLift_shift`, let `g` be immersed at `(s, 0)`, with `g (s, 0)` an
interior point, and let the shadow of its centre line not be parallel to `e ≠ 0` at the
parameter `s`.  Then for all `ν` but at most one the shadow of the band sheared by `ν β e` is a
local diffeomorphism at `(s, 0)`. -/
theorem subsingleton_setOf_not_injective_fderiv_invFun_planeLift_shift [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {g : ℝ × ℝ → F × unitInterval} {s : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) ∞ g (s, 0)) (hr : (g (s, 0)).1 ∈ range D)
    (hβ : ∀ᶠ q in 𝓝 (invFun D (g (s, 0)).1, ((g (s, 0)).2 : ℝ)), q.2 ≤ 1 → β q = q.2)
    (hint : (J.prod (𝓡∂ 1)).IsInteriorPoint (g (s, 0)))
    (himm : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) g (s, 0)))
    (ht : ∀ x : ℝ, deriv (fun s => invFun D (g (s, 0)).1) s ≠ x • e) :
    {ν : ℝ | ¬ Injective (fderiv ℝ
      (fun p => invFun D (planeLift D (shift β (ν • e) 1) (g p)).1) (s, 0))}.Subsingleton := by
  have h1 : {ν : ℝ | ¬ Injective (fderiv ℝ
      (fun p => invFun D (planeLift D (shift β (ν • e) 1) (g p)).1) (s, 0))} =
      {ν : ℝ | ¬ Injective (fderiv ℝ (fun p => invFun D (g p).1) (s, 0) +
        (fderiv ℝ (fun p => ((g p).2 : ℝ)) (s, 0)).smulRight (ν • e))} := by
    ext ν
    simp only [mem_ofPred_eq]
    rw [fderiv_invFun_planeLift_shift hJ hD (ν • e) hg hr hβ]
  rw [h1]
  refine subsingleton_setOf_not_injective_add_smulRight he (fun x => ?_)
    fun q hq => fderiv_invFun_ne_zero_or hJ hD hg hr hint himm hq
  rw [← deriv_invFun_eq_fderiv hJ hD hg hr]
  exact ht x

/-- The differential of a map of the plane with period `1` in the first variable has the same
values at parameters whose first coordinates differ by an integer. -/
theorem fderiv_add_int_of_periodic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ × ℝ → X} (hper : ∀ s t, f (s + 1, t) = f (s, t)) (k : ℤ) (s t : ℝ) :
    fderiv ℝ f (s + k, t) = fderiv ℝ f (s, t) := by
  have h1 : f = fun p : ℝ × ℝ => f (p + ((k : ℝ), 0)) := by
    funext p
    have h2 : Function.Periodic (fun s : ℝ => f (s, p.2)) 1 := fun s => hper s p.2
    have h3 := (h2.int_mul k) p.1
    have h4 : p + ((k : ℝ), (0 : ℝ)) = (p.1 + k * 1, p.2) := by ext <;> simp
    rw [h4]
    exact h3.symm
  conv_rhs => rw [h1]
  rw [fderiv_comp_add_right]
  simp

/-- **A small shear along a segment keeps the points over it.**  Let the point `z` of the plane
keep the distance `η` from the two ends of the segment from `w` to `w'` if it lies on the line
through them, and let `c` be small against `η`.  Then `z + c (w' - w)` lies on the segment if
and only if `z` does, and it is then neither of its ends. -/
theorem add_smul_mem_segment_iff {w w' z : EuclideanSpace ℝ (Fin 2)} (hne : w ≠ w') {η c : ℝ}
    (hc : |c| * ⟪w' - w, w' - w⟫ < η)
    (hz : ⟪z - w, turn (w' - w)⟫ = 0 →
      η ≤ |⟪z - w, w' - w⟫| ∧ η ≤ |⟪z - w, w' - w⟫ - ⟪w' - w, w' - w⟫|) :
    (z + c • (w' - w) ∈ segment ℝ w w' ↔ z ∈ segment ℝ w w') ∧
      (z ∈ segment ℝ w w' → z + c • (w' - w) ≠ w ∧ z + c • (w' - w) ≠ w') := by
  have h1 : ⟪z + c • (w' - w) - w, turn (w' - w)⟫ = ⟪z - w, turn (w' - w)⟫ := by
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, inner_turn, mul_zero, add_zero]
  have h2 : ⟪z + c • (w' - w) - w, w' - w⟫ = ⟪z - w, w' - w⟫ + c * ⟪w' - w, w' - w⟫ := by
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left]
  have hee : 0 ≤ ⟪w' - w, w' - w⟫ := real_inner_self_nonneg
  have hc' : |c * ⟪w' - w, w' - w⟫| < η := by rwa [abs_mul, abs_of_nonneg hee]
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc'
  have key : z ∈ segment ℝ w w' →
      η ≤ ⟪z - w, w' - w⟫ ∧ ⟪z - w, w' - w⟫ ≤ ⟪w' - w, w' - w⟫ - η := by
    intro hzs
    obtain ⟨h3, h4, h5⟩ := (mem_segment_iff hne).1 hzs
    obtain ⟨h6, h7⟩ := hz h3
    rw [abs_of_nonneg h4] at h6
    rw [abs_of_nonpos (by linarith)] at h7
    exact ⟨h6, by linarith⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨h3, h4, h5⟩ := (mem_segment_iff hne).1 h
    rw [h1] at h3
    rw [h2] at h4 h5
    obtain ⟨h6, h7⟩ := hz h3
    refine (mem_segment_iff hne).2 ⟨h3, ?_, ?_⟩
    · by_contra hneg
      rw [abs_of_neg (not_le.1 hneg)] at h6
      linarith
    · by_contra hneg
      rw [abs_of_pos (by linarith [not_le.1 hneg])] at h7
      linarith
  · obtain ⟨h3, h4⟩ := key h
    refine (mem_segment_iff hne).2 ⟨?_, ?_, ?_⟩
    · rw [h1]
      exact ((mem_segment_iff hne).1 h).1
    · rw [h2]
      linarith
    · rw [h2]
      linarith
  · obtain ⟨h3, h4⟩ := key h
    have h5 : ⟪z + c • (w' - w) - w, w' - w⟫ = 0 := by rw [h0, sub_self, inner_zero_left]
    rw [h2] at h5
    linarith
  · obtain ⟨h3, h4⟩ := key h
    have h5 : ⟪z + c • (w' - w) - w, w' - w⟫ = ⟪w' - w, w' - w⟫ := by rw [h0]
    rw [h2] at h5
    linarith

/-- **The cut-off of the shear.**  For radii `0 < r₁ < r₂` and a margin `0 < δ ≤ 1/8` there is
a smooth Lipschitz function `β` of a point of the plane and a height which is the height over
the closed disc of radius `r₁` at the heights from `3/4 + δ` to `1`, is bounded by `1` at the
heights in `[0, 1]`, and vanishes up to the height `3/4` and outside the closed disc of radius
`r₂`. -/
theorem exists_shear_cutoff {r₁ r₂ δ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) :
    ∃ (β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (C : ℝ≥0), ContDiff ℝ ∞ β ∧ LipschitzWith C β ∧
      (∀ z t, t ∈ Icc (0 : ℝ) 1 → |β (z, t)| ≤ 1) ∧
      (∀ z t, ‖z‖ ≤ r₁ → 3 / 4 + δ ≤ t → t ≤ 1 → β (z, t) = t) ∧
      (∀ z t, t ≤ 3 / 4 → β (z, t) = 0) ∧
      ∀ z t, z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ → β (z, t) = 0 := by
  obtain ⟨β₀, -, hsm, -, h0, h1, hone, hlow, hK, hcs⟩ := exists_cutoff hr₁ hr hδ hδ'
  have hβsm : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 * β₀ p :=
    contDiff_snd.mul hsm
  obtain ⟨C, hC⟩ := hβsm.lipschitzWith_of_hasCompactSupport hcs.mul_left (by simp)
  refine ⟨fun p => p.2 * β₀ p, C, hβsm, hC, fun z t ht => ?_, fun z t hz ht ht' => ?_,
    fun z t ht => ?_, fun z t hz => ?_⟩
  · rw [abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (h0 _)]
    exact mul_le_one₀ ht.2 (h0 _) (h1 _)
  · simp [hone z t hz ht ht']
  · simp [hlow z t (by linarith)]
  · simp [hK z t hz]

/-- **Small shears keep a compact set off a closed set.**  Let the cut-off `β` vanish at the
points `(z, t)` with `z` outside a compact set.  If the compact set `L` of the thickened surface
misses the closed set `C₀`, so do its images under the lifts of the cut-off translations by
`c β e`, for all small `c`. -/
theorem exists_forall_planeLift_shift_notMem [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hβK : ∀ z t, z ∉ K → β (z, t) = 0)
    (e : EuclideanSpace ℝ (Fin 2)) {L C₀ : Set (F × unitInterval)} (hL : IsCompact L)
    (hC₀ : IsClosed C₀) (hd : Disjoint L C₀) :
    ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ x ∈ L, planeLift D (shift β e c) x ∉ C₀ := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞
      fun q : ℝ × F × unitInterval => planeLift D (shift β e q.1) q.2 :=
    contMDiff_planeLift hJ hD (G := fun q => shift β e q.1 q.2) (contDiff_shift hβ e) hK
      fun τ z t hz => shift_of_eq_zero e τ (hβK z t hz)
  have hopen : IsOpen
      ((fun q : ℝ × F × unitInterval => planeLift D (shift β e q.1) q.2) ⁻¹' C₀ᶜ) :=
    hC₀.isOpen_compl.preimage hsm.continuous
  have hsub : ({0} : Set ℝ) ×ˢ L ⊆
      (fun q : ℝ × F × unitInterval => planeLift D (shift β e q.1) q.2) ⁻¹' C₀ᶜ := by
    rintro ⟨c, x⟩ ⟨hc, hx⟩
    obtain rfl : c = 0 := hc
    simp only [mem_preimage, mem_compl_iff]
    rw [shift_zero, planeLift_fst hinj]
    exact Set.disjoint_left.1 hd hx
  obtain ⟨u, v, hu, -, h0u, hLv, huv⟩ := generalized_tube_lemma isCompact_singleton hL hopen hsub
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨η, hη, fun c hc x hx => ?_⟩
  exact huv (⟨hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]), hLv hx⟩ :
    ((c, x) : ℝ × F × unitInterval) ∈ u ×ˢ v)

/-- **The centre lines keep a distance from the ends of a segment.**  If no centre line of a
parametrised relative framed link passes over the ends `w`, `w'` of a segment of the plane, then
the points of the line through `w` and `w'`, in a disc, under the centre lines keep a distance
from `w` and `w'`, measured along the line. -/
theorem exists_segment_margin [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {N : Set (F × unitInterval)} {k n m : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) N ξ b a) {w w' : EuclideanSpace ℝ (Fin 2)}
    (hne : w ≠ w') (hw : ∀ x ∈ relCoreSet b a, x.1 ≠ D w ∧ x.1 ≠ D w') (r : ℝ) :
    ∃ η > 0, ∀ x ∈ relCoreSet b a, ∀ z, x.1 = D z → ‖z‖ ≤ r →
      ⟪z - w, turn (w' - w)⟫ = 0 →
        η ≤ |⟪z - w, w' - w⟫| ∧ η ≤ |⟪z - w, w' - w⟫ - ⟪w' - w, w' - w⟫| := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hDc : Continuous D := hD.isImmersion.contMDiff.continuous
  have he : w' - w ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set Lw : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | ⟪z - w, turn (w' - w)⟫ = 0} ∩ Metric.closedBall 0 r with hLw
  have hLwc : IsCompact Lw := (isCompact_closedBall 0 r).inter_left
    (isClosed_eq (by fun_prop) continuous_const)
  set P : Set (F × unitInterval) := relCoreSet b a ∩ Prod.fst ⁻¹' (D '' Lw) with hP
  have hPc : IsCompact P :=
    h.isCompact_relCoreSet.inter_right ((hLwc.image hDc).isClosed.preimage continuous_fst)
  set f : F × unitInterval → ℝ := fun x =>
    min |⟪invFun D x.1 - w, w' - w⟫| |⟪invFun D x.1 - w, w' - w⟫ - ⟪w' - w, w' - w⟫| with hf
  have hfc : ContinuousOn f P := by
    have h1 : ContinuousOn (fun x : F × unitInterval => invFun D x.1) P :=
      (contMDiffOn_invFun hJ hD).continuousOn.comp continuous_fst.continuousOn
        fun x hx => image_subset_range _ _ hx.2
    have h2 : ContinuousOn (fun x : F × unitInterval => ⟪invFun D x.1 - w, w' - w⟫) P :=
      (h1.sub continuousOn_const).inner continuousOn_const
    exact ContinuousOn.inf h2.abs (h2.sub continuousOn_const).abs
  have hfz : ∀ x : F × unitInterval, ∀ z, x.1 = D z →
      f x = min |⟪z - w, w' - w⟫| |⟪z - w, w' - w⟫ - ⟪w' - w, w' - w⟫| := fun x z hxz => by
    simp only [hf]
    rw [hxz, leftInverse_invFun hinj]
  have hfpos : ∀ x ∈ P, 0 < f x := by
    rintro x ⟨hx, z, ⟨hz, -⟩, hzx⟩
    rw [hfz x z hzx.symm]
    have hz' : ⟪z - w, turn (w' - w)⟫ = 0 := hz
    refine lt_min (abs_pos.2 fun h0 => ?_) (abs_pos.2 fun h0 => ?_)
    · have h1 : z - w = 0 := eq_zero_of_inner_eq_zero he h0 hz'
      exact (hw x hx).1 (by rw [← hzx, sub_eq_zero.1 h1])
    · have h1 : z - w' = (z - w) - (w' - w) := by abel
      have h2 : ⟪z - w', w' - w⟫ = 0 := by
        rw [h1, inner_sub_left]
        exact h0
      have h3 : ⟪z - w', turn (w' - w)⟫ = 0 := by
        rw [h1, inner_sub_left, hz', inner_turn, sub_zero]
      have h4 : z - w' = 0 := eq_zero_of_inner_eq_zero he h2 h3
      exact (hw x hx).2 (by rw [← hzx, sub_eq_zero.1 h4])
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · refine ⟨1, one_pos, fun x hx z hxz hzr hz => ?_⟩
    have h1 : x ∈ P := ⟨hx, z, ⟨hz, mem_closedBall_zero_iff.2 hzr⟩, hxz.symm⟩
    rw [hPe] at h1
    exact absurd h1 (notMem_empty x)
  · obtain ⟨x₀, hx₀, hmin⟩ := hPc.exists_isMinOn hPne hfc
    refine ⟨f x₀, hfpos x₀ hx₀, fun x hx z hxz hzr hz => ?_⟩
    have h1 : f x₀ ≤ f x := hmin ⟨hx, z, ⟨hz, mem_closedBall_zero_iff.2 hzr⟩, hxz.symm⟩
    rw [hfz x z hxz] at h1
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩

/-- **General position over a segment.**  A parametrised relative framed link of the dented
thickened surface whose centre lines do not pass over the ends `w`, `w'` of a segment of the
open unit disc, pass over the segment finitely often, not at the ends of the rectangles, and
with shadows not parallel to the segment, is joined by an isotopy of bands, in the complement of
any closed set which it misses, to one in general position over the segment. -/
theorem exists_isWallGeneric [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {C₀ : Set (F × unitInterval)} (hC₀ : IsClosed C₀) {k n m : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D \ C₀) ξ b a)
    {w w' : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw' : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hne : w ≠ w')
    (hbw : ∀ i s, (b i (s, 0)).1 ≠ D w ∧ (b i (s, 0)).1 ≠ D w')
    (haw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ≠ D w ∧ (a j (s, 0)).1 ≠ D w')
    (hfb : ∀ i, {s | s ∈ Icc (0 : ℝ) 1 ∧ (b i (s, 0)).1 ∈ D '' segment ℝ w w'}.Finite)
    (hfa : ∀ j, {s | s ∈ Icc (0 : ℝ) 1 ∧ (a j (s, 0)).1 ∈ D '' segment ℝ w w'}.Finite)
    (htb : ∀ i s, (b i (s, 0)).1 ∈ D '' segment ℝ w w' → ∀ x : ℝ,
      deriv (fun s => invFun D (b i (s, 0)).1) s ≠ x • (w' - w))
    (hta : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ∈ D '' segment ℝ w w' →
      s ∈ Ioo (0 : ℝ) 1 ∧ ∀ x : ℝ, deriv (fun s => invFun D (a j (s, 0)).1) s ≠ x • (w' - w)) :
    ∃ (b₁ : Fin n → ℝ × ℝ → F × unitInterval) (a₁ : Fin m → ℝ × ℝ → F × unitInterval),
      IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D \ C₀) ξ b₁ a₁ ∧
      Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ C₀) ξ (bandSet b ∪ arcSet a)
        (bandSet b₁ ∪ arcSet a₁) ∧
      (∀ i s, (b₁ i (s, 0)).1 ≠ D w ∧ (b₁ i (s, 0)).1 ≠ D w') ∧
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a₁ j (s, 0)).1 ≠ D w ∧ (a₁ j (s, 0)).1 ≠ D w') ∧
      IsWallGeneric D b₁ a₁ w w' := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hDc : Continuous D := hD.isImmersion.contMDiff.continuous
  obtain ⟨hpar, hdisj⟩ := (isRelLinkParam_diff_iff hC₀).1 h
  have hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4 := fun i t ht => by
    linarith [(hc i t ht).2]
  have he : w' - w ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hee : 0 < ⟪w' - w, w' - w⟫ := real_inner_self_pos.2 he
  have hen : 0 < ‖w' - w‖ := norm_pos_iff.2 he
  -- the radii
  set r₀ : ℝ := max ‖w‖ ‖w'‖ with hr₀
  have hr₀0 : 0 ≤ r₀ := (norm_nonneg w).trans (le_max_left _ _)
  have hr₀1 : r₀ < 1 := max_lt (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hw')
  have hsegr : ∀ z ∈ segment ℝ w w', ‖z‖ ≤ r₀ := fun z hz =>
    mem_closedBall_zero_iff.1
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀).segment_subset
        (mem_closedBall_zero_iff.2 (le_max_left _ _))
        (mem_closedBall_zero_iff.2 (le_max_right _ _)) hz)
  set r₁ : ℝ := (2 * r₀ + 1) / 3 with hr₁
  set r₂ : ℝ := (r₀ + 2) / 3 with hr₂
  have hr₁0 : 0 < r₁ := by rw [hr₁]; linarith
  have hr₀₁ : r₀ < r₁ := by rw [hr₁]; linarith
  have hr₁₂ : r₁ < r₂ := by rw [hr₁, hr₂]; linarith
  have hr₂1 : r₂ < 1 := by rw [hr₂]; linarith
  obtain ⟨δ, hδ0, hδ8, hδ⟩ := exists_height_gap hDc hpar hlow hr₂1
  obtain ⟨β, C, hβsm, hβL, hβ1, hβone, hβlow, hβK⟩ :=
    exists_shear_cutoff hr₁0 hr₁₂ (half_pos hδ0) (by linarith : δ / 2 ≤ 1 / 8)
  -- the centre lines
  have hcoreLk : relCoreSet b a ⊆ bandSet b ∪ arcSet a := by
    rintro x (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
    · exact Or.inl ⟨i, s, 0, by simp, rfl⟩
    · exact Or.inr ⟨j, s, 0, hs0, hs1, by simp, rfl⟩
  have hcw : ∀ x ∈ relCoreSet b a, x.1 ≠ D w ∧ x.1 ≠ D w' := by
    rintro x (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
    · exact hbw i s
    · exact haw j s ⟨hs0, hs1⟩
  have hbcore : ∀ i s, b i (s, 0) ∈ relCoreSet b a := fun i s => Or.inl ⟨i, s, rfl⟩
  have hacore : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ relCoreSet b a := fun j s hs =>
    Or.inr ⟨j, s, hs.1, hs.2, rfl⟩
  -- a point of a centre line over the segment: its plane coordinate and its height
  have hcross : ∀ x ∈ relCoreSet b a, x.1 ∈ D '' segment ℝ w w' →
      x.1 = D (invFun D x.1) ∧ invFun D x.1 ∈ segment ℝ w w' ∧ 3 / 4 + δ ≤ (x.2 : ℝ) := by
    rintro x hx ⟨z, hz, hzx⟩
    have h1 : invFun D x.1 = z := by rw [← hzx, leftInverse_invFun hinj]
    rw [h1]
    exact ⟨hzx.symm, hz, hδ x (hcoreLk hx) ⟨z, mem_closedBall_zero_iff.2
      ((hsegr z hz).trans (hr₀₁.le.trans hr₁₂.le)), hzx⟩⟩
  have hβev : ∀ x ∈ relCoreSet b a, x.1 ∈ D '' segment ℝ w w' →
      ∀ᶠ q in 𝓝 (invFun D x.1, (x.2 : ℝ)), q.2 ≤ 1 → β q = q.2 := by
    intro x hx hxs
    obtain ⟨-, h2, h3⟩ := hcross x hx hxs
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) × ℝ | ‖q.1‖ < r₁ ∧ 3 / 4 + δ / 2 < q.2} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)
    filter_upwards [hopen.mem_nhds ⟨(hsegr _ h2).trans_lt hr₀₁, by linarith⟩] with q hq hq1
    exact hβone q.1 q.2 hq.1.le hq.2.le hq1
  -- the rectangles at the interior points of their centre lines
  have harcint : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, (J.prod (𝓡∂ 1)).IsInteriorPoint (a j (s, 0)) := by
    intro j s hs
    have hp : ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hs.1.le, hs.2.le⟩, by norm_num, by norm_num⟩
    obtain ⟨h1, h2⟩ := hpar.2.2.2.2.2.2.1 j _ hp
    by_contra hni
    have h3 : a j (s, 0) ∈ regionBoundary (J.prod (𝓡∂ 1)) (dented D) :=
      Or.inr ⟨h1, (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_left hni⟩
    rcases h2.1 h3 with h4 | h4
    · exact hs.1.ne' h4
    · exact hs.2.ne h4
  have harcimm : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (J.prod (𝓡∂ 1)) (a j) (s, 0)) := by
    intro j s hs
    have hp : ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hs.1.le, hs.2.le⟩, by norm_num, by norm_num⟩
    have h1 := hpar.2.2.2.1 j _ hp
    rwa [mfderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2)
      (Icc_mem_nhds (by norm_num) (by norm_num)))] at h1
  -- the smallness conditions
  obtain ⟨η₁, hη₁, hη₁C⟩ := exists_forall_planeLift_shift_notMem hJ hD hβsm
    (isCompact_closedBall 0 r₂) hβK (w' - w) hpar.isCompact_union hC₀ hdisj
  obtain ⟨η₂, hη₂, hmargin⟩ := exists_segment_margin hJ hD hpar hne hcw r₂
  -- the points of the centre lines over the segment
  set Cr : Set (F × unitInterval) := {x | x ∈ relCoreSet b a ∧ x.1 ∈ D '' segment ℝ w w'}
    with hCr
  have hCrfin : Cr.Finite := by
    refine ((finite_iUnion fun i => (hfb i).image fun s : ℝ => b i (s, 0)).union
      (finite_iUnion fun j => (hfa j).image fun s : ℝ => a j (s, 0))).subset ?_
    rintro x ⟨⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩, hxs⟩
    · have h1 := hpar.1.apply_add_int i (Int.fract s) 0 ⌊s⌋
      rw [Int.fract_add_floor] at h1
      refine Or.inl (mem_iUnion.2 ⟨i, Int.fract s,
        ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩, h1.symm⟩)
      rw [← h1]
      exact hxs
    · exact Or.inr (mem_iUnion.2 ⟨j, s, ⟨⟨hs0, hs1⟩, hxs⟩, rfl⟩)
  -- the exceptional shears: two points over one point of the segment, or a vertical band
  set Bad₁ : Set ℝ := ⋃ x ∈ Cr, ⋃ x' ∈ Cr, {ν : ℝ | x ≠ x' ∧
    invFun D x.1 + ((x.2 : ℝ) * ν) • (w' - w) = invFun D x'.1 + ((x'.2 : ℝ) * ν) • (w' - w)}
    with hBad₁
  have hBad₁fin : Bad₁.Finite := by
    refine hCrfin.biUnion fun x hx => hCrfin.biUnion fun x' hx' => Set.Subsingleton.finite ?_
    rintro ν ⟨hxx', h1⟩ ν' ⟨-, h2⟩
    by_contra hνν'
    have h3 : (((x.2 : ℝ) - x'.2) * (ν - ν')) • (w' - w) = 0 := by
      have h4 : (((x.2 : ℝ) - x'.2) * (ν - ν')) • (w' - w) =
          (invFun D x.1 + ((x.2 : ℝ) * ν) • (w' - w)) -
            (invFun D x'.1 + ((x'.2 : ℝ) * ν) • (w' - w)) -
          ((invFun D x.1 + ((x.2 : ℝ) * ν') • (w' - w)) -
            (invFun D x'.1 + ((x'.2 : ℝ) * ν') • (w' - w))) := by
        module
      rw [h4, h1, h2, sub_self, sub_self, sub_zero]
    have h5 : (x.2 : ℝ) = x'.2 := by
      rcases smul_eq_zero.1 h3 with h6 | h6
      · rcases mul_eq_zero.1 h6 with h7 | h7
        · exact sub_eq_zero.1 h7
        · exact absurd (sub_eq_zero.1 h7) hνν'
      · exact absurd h6 he
    rw [h5] at h1
    have h6 : invFun D x.1 = invFun D x'.1 := add_right_cancel h1
    exact hxx' (Prod.ext ((hcross x hx.1 hx.2).1.trans
      ((congrArg D h6).trans (hcross x' hx'.1 hx'.2).1.symm)) (Subtype.ext h5))
  set Bad₂ : Set ℝ :=
    (⋃ i, ⋃ s ∈ {s | s ∈ Icc (0 : ℝ) 1 ∧ (b i (s, 0)).1 ∈ D '' segment ℝ w w'},
      {ν : ℝ | ¬ Injective (fderiv ℝ
        (fun p => invFun D (planeLift D (shift β (ν • (w' - w)) 1) (b i p)).1) (s, 0))}) ∪
    ⋃ j, ⋃ s ∈ {s | s ∈ Icc (0 : ℝ) 1 ∧ (a j (s, 0)).1 ∈ D '' segment ℝ w w'},
      {ν : ℝ | ¬ Injective (fderiv ℝ
        (fun p => invFun D (planeLift D (shift β (ν • (w' - w)) 1) (a j p)).1) (s, 0))}
    with hBad₂
  have hBad₂fin : Bad₂.Finite := by
    refine (finite_iUnion fun i => (hfb i).biUnion fun s hs => Set.Subsingleton.finite ?_).union
      (finite_iUnion fun j => (hfa j).biUnion fun s hs => Set.Subsingleton.finite ?_)
    · exact subsingleton_setOf_not_injective_fderiv_invFun_planeLift_shift hJ hD he
        (hpar.1.1 i).contMDiffAt (image_subset_range _ _ hs.2) (hβev _ (hbcore i s) hs.2)
        (hpar.1.2.2.2.2 i s 0 (by simp)) (hpar.1.2.2.1 i s 0 (by simp)) (htb i s hs.2)
    · obtain ⟨hsI, ht⟩ := hta j s hs.1 hs.2
      exact subsingleton_setOf_not_injective_fderiv_invFun_planeLift_shift hJ hD he
        (hpar.contMDiffAt_arc j hsI (t := 0) ⟨by norm_num, by norm_num⟩)
        (image_subset_range _ _ hs.2) (hβev _ (hacore j s hs.1) hs.2) (harcint j s hsI)
        (harcimm j s hsI) ht
  -- the size of the shear
  set η : ℝ := min (min η₁ (η₂ / ⟪w' - w, w' - w⟫))
    (min (1 / (((C : ℝ) + 1) * ‖w' - w‖)) ((r₁ - r₀) / ‖w' - w‖)) with hη
  have hη0 : 0 < η := lt_min (lt_min hη₁ (div_pos hη₂ hee))
    (lt_min (by positivity) (div_pos (by linarith) hen))
  obtain ⟨ν, hν, hνbad⟩ := (Ioo_infinite hη0).exists_notMem_finite (hBad₁fin.union hBad₂fin)
  have hν1 : |ν| < η₁ := by
    rw [abs_of_pos hν.1]
    exact hν.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hν2 : |ν| * ⟪w' - w, w' - w⟫ < η₂ := by
    rw [abs_of_pos hν.1, ← lt_div_iff₀ hee]
    exact hν.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hν3 : |ν| * ‖w' - w‖ < r₁ - r₀ := by
    rw [abs_of_pos hν.1, ← lt_div_iff₀ hen]
    exact hν.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hvC : C * ‖ν • (w' - w)‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν.1]
    have h1 : ν < 1 / (((C : ℝ) + 1) * ‖w' - w‖) :=
      hν.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hν.1.le hen.le, C.2]
  -- the shear
  set Θ : F × unitInterval → F × unitInterval := planeLift D (shift β (ν • (w' - w)) 1) with hΘ
  have hΘapp : ∀ (z : EuclideanSpace ℝ (Fin 2)) (t : unitInterval),
      Θ (D z, t) = (D (z + (β (z, (t : ℝ)) * ν) • (w' - w)), t) := fun z t => by
    rw [hΘ, planeLift_apply hinj]
    simp only [shift, one_mul, smul_smul]
  have hΘcore : ∀ x ∈ relCoreSet b a, ∀ z, x.1 = D z → ‖z‖ ≤ r₁ →
      Θ x = (D (z + ((x.2 : ℝ) * ν) • (w' - w)), x.2) := by
    rintro ⟨x1, t⟩ hx z hxz hzr
    obtain rfl : x1 = D z := hxz
    have h1 : 3 / 4 + δ ≤ (t : ℝ) :=
      hδ _ (hcoreLk hx) ⟨z, mem_closedBall_zero_iff.2 (hzr.trans hr₁₂.le), rfl⟩
    rw [hΘapp, hβone z t hzr (by linarith) t.2.2]
  have hΘfar : ∀ (z : EuclideanSpace ℝ (Fin 2)) (t : unitInterval), r₁ < ‖z‖ →
      (Θ (D z, t)).1 ∉ D '' segment ℝ w w' := by
    intro z t hzr hmem
    rw [hΘapp] at hmem
    obtain ⟨z', hz', hzz'⟩ := hmem
    have h1 : z' = z + (β (z, (t : ℝ)) * ν) • (w' - w) := hinj hzz'
    have h2 : ‖(β (z, (t : ℝ)) * ν) • (w' - w)‖ ≤ |ν| * ‖w' - w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg ν) (hβ1 z t t.2)) hen.le
    have h3 : ‖z‖ ≤ ‖z'‖ + ‖(β (z, (t : ℝ)) * ν) • (w' - w)‖ := by
      have h4 : z = z' - (β (z, (t : ℝ)) * ν) • (w' - w) := by rw [h1, add_sub_cancel_right]
      calc ‖z‖ = ‖z' - (β (z, (t : ℝ)) * ν) • (w' - w)‖ := by rw [← h4]
        _ ≤ ‖z'‖ + ‖(β (z, (t : ℝ)) * ν) • (w' - w)‖ := norm_sub_le _ _
    linarith [hsegr z' hz']
  have hcsmall : ∀ t : unitInterval, |(t : ℝ) * ν| * ⟪w' - w, w' - w⟫ < η₂ := fun t => by
    refine lt_of_le_of_lt ?_ hν2
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg ν) t.2.2) hee.le
  -- the shear keeps the points of the centre lines over the segment
  have hK1 : ∀ x ∈ relCoreSet b a,
      ((Θ x).1 ∈ D '' segment ℝ w w' ↔ x.1 ∈ D '' segment ℝ w w') := by
    intro x hx
    by_cases hr : x.1 ∈ range D
    · obtain ⟨z, hz⟩ := hr
      by_cases hzr : ‖z‖ ≤ r₁
      · rw [hΘcore x hx z hz.symm hzr, ← hz]
        change D (z + ((x.2 : ℝ) * ν) • (w' - w)) ∈ D '' segment ℝ w w' ↔
          D z ∈ D '' segment ℝ w w'
        rw [hinj.mem_set_image, hinj.mem_set_image]
        exact (add_smul_mem_segment_iff hne (hcsmall x.2)
          (hmargin x hx z hz.symm (hzr.trans hr₁₂.le))).1
      · have h1 : (Θ x).1 ∉ D '' segment ℝ w w' := by
          have h2 : x = (D z, x.2) := Prod.ext hz.symm rfl
          rw [h2]
          exact hΘfar z x.2 (not_le.1 hzr)
        have h2 : x.1 ∉ D '' segment ℝ w w' := by
          rintro ⟨z', hz', hzz'⟩
          have h3 : z' = z := hinj (hzz'.trans hz.symm)
          rw [h3] at hz'
          exact hzr ((hsegr z hz').trans hr₀₁.le)
        exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · rw [hΘ, planeLift_of_notMem _ hr]
  have hK2 : ∀ x ∈ relCoreSet b a, (Θ x).1 ≠ D w ∧ (Θ x).1 ≠ D w' := by
    intro x hx
    have key : ∀ u ∈ segment ℝ w w', (Θ x).1 = D u → u ≠ w ∧ u ≠ w' := by
      intro u hu hxu
      have h1 : x.1 ∈ D '' segment ℝ w w' := (hK1 x hx).1 ⟨u, hu, hxu.symm⟩
      obtain ⟨h2, h3, -⟩ := hcross x hx h1
      rw [hΘcore x hx _ h2 ((hsegr _ h3).trans hr₀₁.le)] at hxu
      have h5 : invFun D x.1 + ((x.2 : ℝ) * ν) • (w' - w) = u := hinj hxu
      rw [← h5]
      exact (add_smul_mem_segment_iff hne (hcsmall x.2)
        (hmargin x hx _ h2 ((hsegr _ h3).trans (hr₀₁.le.trans hr₁₂.le)))).2 h3
    exact ⟨fun h0 => (key w (left_mem_segment ℝ w w') h0).1 rfl,
      fun h0 => (key w' (right_mem_segment ℝ w w') h0).2 rfl⟩
  have hK3 : ∀ x ∈ relCoreSet b a, ∀ x' ∈ relCoreSet b a, x.1 ∈ D '' segment ℝ w w' →
      (Θ x).1 = (Θ x').1 → x = x' := by
    intro x hx x' hx' hxs hxx'
    have hxs' : x'.1 ∈ D '' segment ℝ w w' := (hK1 x' hx').1 (hxx' ▸ (hK1 x hx).2 hxs)
    by_contra hne'
    refine hνbad (Or.inl ?_)
    simp only [hBad₁, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨x, ⟨hx, hxs⟩, x', ⟨hx', hxs'⟩, hne', ?_⟩
    obtain ⟨h2, h3, -⟩ := hcross x hx hxs
    obtain ⟨h2', h3', -⟩ := hcross x' hx' hxs'
    rw [hΘcore x hx _ h2 ((hsegr _ h3).trans hr₀₁.le),
      hΘcore x' hx' _ h2' ((hsegr _ h3').trans hr₀₁.le)] at hxx'
    exact hinj hxx'
  -- the sheared link
  have hset : bandSet (fun i p => Θ (b i p)) ∪ arcSet (fun j p => Θ (a j p)) =
      Θ '' (bandSet b ∪ arcSet a) := by
    rw [image_union, bandSet_comp, arcSet_map]
  have hd : ∀ τ ∈ Icc (0 : ℝ) 1,
      Disjoint (planeLift D (shift β (ν • (w' - w)) τ) '' (bandSet b ∪ arcSet a)) C₀ := by
    intro τ hτ
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    have h1 : shift β (ν • (w' - w)) τ = shift β (w' - w) (τ * ν) := by
      funext p
      simp only [shift, smul_smul]
      congr 2
      ring
    rw [h1]
    refine hη₁C (τ * ν) ?_ x hx
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg ν) hτ.2) hν1
  have hpar₁ : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ (fun i p => Θ (b i p))
      (fun j p => Θ (a j p)) :=
    isRelLinkParam_planeLift_shift hJ hD hβsm hβL (isCompact_closedBall 0 r₂) hβK hβlow hvC
      ⟨zero_le_one, le_rfl⟩ hlow hpar
  have hiso := relBandIsotopic_planeLift_shift hJ hD hβsm hβL (isCompact_closedBall 0 r₂) hβK
    hβlow hvC hlow hpar hC₀ hd
  refine ⟨fun i p => Θ (b i p), fun j p => Θ (a j p),
    (isRelLinkParam_diff_iff hC₀).2 ⟨hpar₁, by rw [hset]; exact hd 1 ⟨zero_le_one, le_rfl⟩⟩,
    by rw [hset]; exact hiso, fun i s => hK2 _ (hbcore i s),
    fun j s hs => hK2 _ (hacore j s hs), ?_⟩
  refine ⟨fun i => ?_, fun j => ?_, fun j s hs hseg => ?_, fun i i' s s' hseg heq => ?_,
    fun i j s s' hs' hseg heq => ?_, fun j j' s hs s' hs' hseg heq => ?_,
    fun i s hseg x => ?_, fun j s hs hseg x => ?_, fun i s hseg => ?_, fun j s hs hseg => ?_⟩
  · exact (hfb i).subset fun s hs => ⟨hs.1, (hK1 _ (hbcore i s)).1 hs.2⟩
  · exact (hfa j).subset fun s hs => ⟨hs.1, (hK1 _ (hacore j s hs.1)).1 hs.2⟩
  · exact (hta j s hs ((hK1 _ (hacore j s hs)).1 hseg)).1
  · have h1 := hK3 _ (hbcore i s) _ (hbcore i' s') ((hK1 _ (hbcore i s)).1 hseg) heq
    obtain ⟨h2, -, h3⟩ := hpar.1.2.2.2.1 i i' s 0 s' 0 (by simp) (by simp) h1
    exact ⟨h2, h3⟩
  · exact hpar.2.2.2.2.2.1 i j s 0 (by simp) (s', 0) ⟨hs', by norm_num, by norm_num⟩
      (hK3 _ (hbcore i s) _ (hacore j s' hs') ((hK1 _ (hbcore i s)).1 hseg) heq)
  · have h1 := hK3 _ (hacore j s hs) _ (hacore j' s' hs') ((hK1 _ (hacore j s hs)).1 hseg) heq
    obtain ⟨h2, h3⟩ := hpar.2.2.2.2.1 j j' (s, 0) ⟨hs, by norm_num, by norm_num⟩ (s', 0)
      ⟨hs', by norm_num, by norm_num⟩ h1
    exact ⟨h2, congrArg Prod.fst h3⟩
  · have hs := (hK1 _ (hbcore i s)).1 hseg
    exact fderiv_invFun_planeLift_shift_ne_smul hJ hD (w' - w) ν (hpar.1.1 i).contMDiffAt
      (image_subset_range _ _ hs) (hβev _ (hbcore i s) hs) (htb i s hs) x
  · have hs' := (hK1 _ (hacore j s hs)).1 hseg
    obtain ⟨hsI, ht⟩ := hta j s hs hs'
    exact fderiv_invFun_planeLift_shift_ne_smul hJ hD (w' - w) ν
      (hpar.contMDiffAt_arc j hsI (t := 0) ⟨by norm_num, by norm_num⟩)
      (image_subset_range _ _ hs') (hβev _ (hacore j s hs) hs') ht x
  · have hs := (hK1 _ (hbcore i s)).1 hseg
    have hper : ∀ s t, (fun p : ℝ × ℝ => invFun D (Θ (b i p)).1) (s + 1, t) =
        (fun p : ℝ × ℝ => invFun D (Θ (b i p)).1) (s, t) := fun s t => by
      simp only
      rw [hpar.1.2.1 i s t]
    have h1 := fderiv_add_int_of_periodic (f := fun p : ℝ × ℝ => invFun D (Θ (b i p)).1) hper
      ⌊s⌋ (Int.fract s) 0
    rw [Int.fract_add_floor] at h1
    have h2 := hpar.1.apply_add_int i (Int.fract s) 0 ⌊s⌋
    rw [Int.fract_add_floor] at h2
    change Injective (fderiv ℝ (fun p : ℝ × ℝ => invFun D (Θ (b i p)).1) (s, 0))
    rw [h1]
    by_contra hni
    refine hνbad (Or.inr (Or.inl ?_))
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨i, Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, by rw [← h2]; exact hs⟩,
      hni⟩
  · have hs' := (hK1 _ (hacore j s hs)).1 hseg
    by_contra hni
    refine hνbad (Or.inr (Or.inr ?_))
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨j, s, ⟨hs, hs'⟩, hni⟩

end Dent

end Skein
