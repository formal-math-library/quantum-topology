/-
Smoothing embedded bands of circles in a closed surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood

/-!
# Smoothing embedded bands in a closed surface

An open embedding of `B × ℝ`, `B` a closed smooth curve, into a closed smooth surface is made a
local diffeomorphism on a band by a homeomorphism of the surface isotopic to the identity: the
smooth structure of the band extends to one of the surface, and a homeomorphism of smooth closed
surfaces is isotopic to a diffeomorphism.

## Main results

* `Manifold3.exists_isotopy_regular_band`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Manifold3

/-- A map with a two-sided local inverse, both smooth, is regular. -/
theorem isRegularAt_of_eventually_inverse {f g : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g (f x)) (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y)
    (hfg : ∀ᶠ z in 𝓝 (f x), f (g z) = z) : Canon.IsRegularAt f x := by
  have hgx : g (f x) = x := hgf.self_of_nhds
  have hfd := hf.differentiableAt (n := ∞) (by simp)
  have hgd := hg.differentiableAt (n := ∞) (by simp)
  have h1 : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp x hgd hfd]
    exact (EventuallyEq.fderiv_eq (𝕜 := ℝ) (f := id) hgf).trans fderiv_id
  have h2 : (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ ℂ := by
    have hfd' : DifferentiableAt ℝ f (g (f x)) := by rwa [hgx]
    have h := fderiv_comp (f x) hfd' hgd
    rw [hgx] at h
    rw [← h]
    exact (EventuallyEq.fderiv_eq (𝕜 := ℝ) (f := id) hfg).trans fderiv_id
  exact ⟨hf, fun v w hvw => by
    simpa using (DFunLike.congr_fun h1 v).symm.trans
      ((congrArg (fderiv ℝ g (f x)) hvw).trans (DFunLike.congr_fun h1 w)),
    fun v => ⟨fderiv ℝ g (f x) v, DFunLike.congr_fun h2 v⟩⟩

/-- A smooth family of plane charts covering a space gives it a smooth structure in which they
are smooth both ways. -/
theorem exists_chartedSpace_of_isSmoothFamily {X : Type*} [TopologicalSpace X]
    {𝒜 : Set (OpenPartialHomeomorph X ℂ)} (h𝒜 : Canon.IsSmoothFamily 𝒜)
    (hcov : ∀ x, ∃ χ ∈ 𝒜, x ∈ χ.source) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ X _ cs ∧
      ∀ χ ∈ 𝒜, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ χ χ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ.symm χ.target := by
  set r : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  choose χ hχ hxχ using hcov
  let to2 : OpenPartialHomeomorph X ℂ → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)) :=
    fun e => e.trans r.toHomeomorph.toOpenPartialHomeomorph
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X :=
    { atlas := to2 '' 𝒜
      chartAt := fun x => to2 (χ x)
      mem_chart_source := fun x => by simp [to2, hxχ x]
      chart_mem_atlas := fun x => mem_image_of_mem _ (hχ x) }
  have hm : @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ X _ cs := by
    refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡 2) ∞ X _ cs ?_
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    rintro z hz
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id_eq, id_eq] at hz
    obtain ⟨hz₁, hz₂⟩ := hz
    have hz₁' : r.symm z ∈ e.target := by simpa [to2] using hz₁
    have hz₂' : e.symm (r.symm z) ∈ e'.source := by simpa [to2] using hz₂
    have hreg := h𝒜 e' he' _ hz₂' e he (e.map_target hz₁')
    rw [e.right_inv hz₁'] at hreg
    exact ((r.contDiff.contDiffAt.comp z (hreg.contDiffAt.comp z r.symm.contDiff.contDiffAt)
      ).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [to2])).contDiffWithinAt
  refine ⟨cs, hm, fun e he => ?_⟩
  let := cs
  have := hm
  have hmem : to2 e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X :=
    IsManifold.subset_maximalAtlas (mem_image_of_mem _ he)
  constructor
  · refine ((r.symm.toContinuousLinearEquiv.contDiff.contMDiff).comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas hmem)).mono (fun x hx => ?_) |>.congr fun x _ => ?_
    · simpa [to2] using hx
    · simp [to2]
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas hmem).comp
      r.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn fun z hz => ?_).congr fun z _ => ?_
    · simpa [to2] using hz
    · simp [to2]

variable {B T : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] [IsManifold (𝓡 1) ∞ B]
  [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] [IsManifold (𝓡 2) ∞ T]

omit [T2Space B] [CompactSpace B] in
/-- The products of charts of the curve with the line, read in the plane of complex numbers. -/
theorem exists_planeCharts_prodLine :
    ∃ P : B → PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (B × ℝ) ℂ ∞,
      ∀ b t, ((b, t) : B × ℝ) ∈ (P b).source := by
  let L : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  refine ⟨fun b =>
    { toPartialEquiv := (((chartAt (EuclideanSpace ℝ (Fin 1)) b).prod
        (OpenPartialHomeomorph.refl ℝ)).trans
          L.toHomeomorph.toOpenPartialHomeomorph).toPartialEquiv
      open_source := OpenPartialHomeomorph.open_source _
      open_target := OpenPartialHomeomorph.open_target _
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }, fun b t => by simp⟩
  · have h1 : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) ∞
        (fun p : B × ℝ => (chartAt (EuclideanSpace ℝ (Fin 1)) b p.1, p.2))
        ((chartAt (EuclideanSpace ℝ (Fin 1)) b).source ×ˢ univ) :=
      (contMDiffOn_chart.comp contMDiff_fst.contMDiffOn fun p hp => hp.1).prodMk_space
        contMDiff_snd.contMDiffOn
    refine ((L.contDiff.contMDiff.comp_contMDiffOn h1).mono fun p hp => ?_)
    simpa using hp
  · have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : EuclideanSpace ℝ (Fin 1) × ℝ =>
          ((chartAt (EuclideanSpace ℝ (Fin 1)) b).symm z.1, z.2))
        ((chartAt (EuclideanSpace ℝ (Fin 1)) b).target ×ˢ univ) :=
      (contMDiffOn_chart_symm.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1).prodMk
        contDiff_snd.contMDiff.contMDiffOn
    refine (h1.comp L.symm.contDiff.contMDiff.contMDiffOn fun z hz => ?_).congr fun z _ => ?_
    · simpa using hz
    · simp

omit [T2Space B] in
/-- **Smoothing a band in a closed surface.**  An open embedding `e` of `B × ℝ` into a closed
smooth surface is made a local diffeomorphism on the band `B × [-R, R]` by an isotopy `H` of the
surface that starts at the identity and moves no point outside the image of `e`. -/
theorem exists_isotopy_regular_band {e : B × ℝ → T} (he : IsOpenEmbedding e) (R : ℝ) :
    ∃ H : I → T → T, Continuous (fun p : I × T => H p.1 p.2) ∧ (∀ s, Bijective (H s)) ∧
      (∀ y, H 0 y = y) ∧ (∀ s, ∀ y ∉ range e, H s y = y) ∧
      ∀ p ∈ (univ : Set B) ×ˢ Icc (-R) R,
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (H 1 ∘ e) p := by
  obtain ⟨P, hP⟩ := exists_planeCharts_prodLine (B := B)
  let u : ULift.{0} T ≃ₜ T := Homeomorph.ulift
  let e₀ : B × ℝ → ULift.{0} T := u.symm ∘ e
  have he₀ : IsOpenEmbedding e₀ := u.symm.isOpenEmbedding.comp he
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨fun _ y => y, continuous_snd, fun _ => bijective_id, fun _ => rfl, fun _ _ _ => rfl,
      fun p _ => isEmptyElim p.1⟩
  have hne : Nonempty (B × ℝ) := inferInstance
  let E := he₀.toOpenPartialHomeomorph e₀
  let C : B → OpenPartialHomeomorph (ULift.{0} T) ℂ :=
    fun b => E.symm.trans (P b).toOpenPartialHomeomorph
  have hCsrc : ∀ b x, x ∈ (C b).source ↔ ∃ q ∈ (P b).source, e₀ q = x := by
    intro b x
    constructor
    · intro hx
      exact ⟨E.symm x, hx.2, E.right_inv hx.1⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨E.map_source (mem_univ q), ?_⟩
      show E.symm (E q) ∈ (P b).source
      rw [E.left_inv (mem_univ q)]
      exact hq
  have hCapp : ∀ b q, C b (e₀ q) = P b q := fun b q => congrArg (P b) (E.left_inv (mem_univ q))
  have hCsymm : ∀ b z, (C b).symm z = e₀ ((P b).symm z) := fun b z => rfl
  have hfam : Canon.IsSmoothFamily (range C) := by
    rintro _ ⟨b, rfl⟩ x hx _ ⟨b', rfl⟩ hx'
    obtain ⟨q, hq, rfl⟩ := (hCsrc b x).1 hx
    obtain ⟨q', hq', hqq⟩ := (hCsrc b' _).1 hx'
    obtain rfl := he₀.injective hqq
    rw [hCapp]
    have hf : ∀ z, (C b ∘ (C b').symm) z = P b ((P b').symm z) := fun z => by
      rw [comp_apply, hCsymm, hCapp]
    have hcd : ∀ c c' : B, q' ∈ (P c).source → q' ∈ (P c').source →
        ContDiffAt ℝ ∞ (fun z => P c ((P c').symm z)) (P c' q') := fun c c' hc hc' => by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (P c').symm (P c' q') :=
        (P c').contMDiffOn_invFun.contMDiffAt
          ((P c').open_target.mem_nhds ((P c').map_source hc'))
      have h2 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (P c) ((P c').symm (P c' q')) :=
        (P c).contMDiffOn_toFun.contMDiffAt ((P c).open_source.mem_nhds
          ((congrArg (· ∈ (P c).source) ((P c').toPartialEquiv.left_inv hc')).mpr hc))
      exact (h2.comp _ h1).contDiffAt
    have hfix : P b ((P b').symm (P b' q')) = P b q' :=
      congrArg (P b) ((P b').toPartialEquiv.left_inv hq')
    have hev : ∀ c c' : B, q' ∈ (P c).source → q' ∈ (P c').source →
        ∀ᶠ z in 𝓝 (P c' q'), P c' ((P c).symm (P c ((P c').symm z))) = z := fun c c' hc hc' => by
      have ho : IsOpen ((P c').target ∩ (P c').symm ⁻¹' (P c).source) :=
        (P c').contMDiffOn_invFun.continuousOn.isOpen_inter_preimage (P c').open_target
          (P c).open_source
      filter_upwards [ho.mem_nhds ⟨(P c').map_source hc',
        (congrArg (· ∈ (P c).source) ((P c').toPartialEquiv.left_inv hc')).mpr hc⟩] with z hz
      exact (congrArg (P c') ((P c).toPartialEquiv.left_inv hz.2)).trans
        ((P c').toPartialEquiv.right_inv hz.1)
    refine (isRegularAt_of_eventually_inverse (f := fun z => P b ((P b').symm z))
      (g := fun z => P b' ((P b).symm z)) (hcd b b' hq hq') (hfix.symm ▸ hcd b' b hq' hq)
      (hev b b' hq hq') (hfix.symm ▸ hev b' b hq' hq)).congr_of_eventuallyEq
        (Eventually.of_forall hf)
  have hplane : Canon.HasPlaneCharts (ULift.{0} T) := fun x => by
    obtain ⟨c, hc⟩ := Canon.hasPlaneCharts_of_chartedSpace_euclidean (M := T) (u x)
    exact ⟨u.toOpenPartialHomeomorph.trans c, by simp [hc]⟩
  have : LocallyCompactSpace (ULift.{0} T) := u.isClosedEmbedding.locallyCompactSpace
  obtain ⟨𝒜, h𝒜, hcov, hkeep⟩ := Canon.exists_isSmoothFamily_extend hplane hfam
    (K₀ := e₀ '' (univ ×ˢ Icc (-R) R)) ((isCompact_univ.prod isCompact_Icc).image he₀.continuous)
    (by
      rintro _ ⟨q, -, rfl⟩
      exact ⟨C q.1, mem_range_self _, (hCsrc _ _).2 ⟨q, hP q.1 q.2, rfl⟩⟩)
    (K := univ) isCompact_univ
  obtain ⟨cs, hm, hsm⟩ := exists_chartedSpace_of_isSmoothFamily h𝒜 fun x => hcov x (.inr trivial)
  let := cs
  have := hm
  obtain ⟨F, hF, hFb, hF0, hFout, hFreg⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡 2) u
    (K := ∅) (C := e₀ '' (univ ×ˢ Icc (-R) R)) (U := range e₀) isClosed_empty
    (fun x hx => absurd hx (notMem_empty x))
    ((isCompact_univ.prod isCompact_Icc).image he₀.continuous)
    (fun x hx => by
      obtain ⟨c, hc⟩ := Canon.exists_complexChart (S := ULift.{0} T) x
      exact ⟨{ toPartialEquiv := c.toPartialEquiv.restr (range e₀)
               open_source :=
                 (c.toOpenPartialHomeomorph.restrOpen _ he₀.isOpen_range).open_source
               open_target :=
                 (c.toOpenPartialHomeomorph.restrOpen _ he₀.isOpen_range).open_target
               contMDiffOn_toFun := c.contMDiffOn_toFun.mono inter_subset_left
               contMDiffOn_invFun := c.contMDiffOn_invFun.mono inter_subset_left },
        ⟨hc, image_subset_range _ _ hx⟩, fun _ h => h.2⟩)
    (fun x _ => Canon.exists_complexChart (u x))
  refine ⟨fun s y => u (F s (u.symm y)),
    u.continuous.comp (hF.comp (continuous_fst.prodMk (u.symm.continuous.comp continuous_snd))),
    fun s => u.bijective.comp ((hFb s).comp u.symm.bijective), fun y => by simp [hF0],
    fun s y hy => by
      have h : u.symm y ∉ range e₀ := fun ⟨q, hq⟩ => hy ⟨q, u.symm.injective hq⟩
      simp [hFout s _ h], ?_⟩
  intro q hq
  have hfun : (fun y => u (F 1 (u.symm y))) ∘ e = (u ∘ F 1) ∘ e₀ := rfl
  show IsLocalDiffeomorphAt _ _ _ ((fun y => u (F 1 (u.symm y))) ∘ e) q
  rw [hfun]
  obtain ⟨χ', hχ', hx, hsub, heq⟩ := hkeep (e₀ q) ⟨q, hq, rfl⟩ (C q.1) (mem_range_self _)
    ((hCsrc _ _).2 ⟨q, hP q.1 q.2, rfl⟩)
  obtain ⟨hs1, hs2⟩ := hsm χ' hχ'
  let Q : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ (ULift.{0} T) ∞ :=
    { toPartialEquiv := χ'.symm.toPartialEquiv
      open_source := χ'.open_target
      open_target := χ'.open_source
      contMDiffOn_toFun := hs2
      contMDiffOn_invFun := hs1 }
  have hPq : (P q.1) q = χ' (e₀ q) := by rw [heq hx, hCapp]
  have h1 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (P q.1) q :=
    ⟨P q.1, hP q.1 q.2, fun _ _ => rfl⟩
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ Q (P q.1 q) :=
    ⟨Q, by rw [hPq]; exact χ'.map_source hx, fun _ _ => rfl⟩
  have h3 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ e₀ q := by
    refine (h1.comp (K := 𝓡 2) (P := ULift.{0} T) h2).congr_of_eventuallyEq ?_
    have hn : e₀ ⁻¹' χ'.source ∩ (P q.1).source ∈ 𝓝 q :=
      ((χ'.open_source.preimage he₀.continuous).inter (P q.1).open_source).mem_nhds
        ⟨hx, hP q.1 q.2⟩
    filter_upwards [hn] with z hz
    show e₀ z = χ'.symm (P q.1 z)
    rw [← hCapp, ← heq hz.1, χ'.left_inv hz.1]
  exact h3.comp (K := 𝓡 2) (P := T) (hFreg _ (.inr (mem_image_of_mem e₀ hq)))

end Manifold3
