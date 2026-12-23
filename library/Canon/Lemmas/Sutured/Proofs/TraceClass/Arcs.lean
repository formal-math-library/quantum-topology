/-
The arcs in which a surface meets the annuli of a sutured manifold.
-/
import Canon.Lemmas.Sutured.CollarLift
import Canon.Lemmas.Sutured.Proofs.TraceClass.Annuli
import Canon.Lemmas.Sutured.Proofs.TraceClass.StripArcs

/-!
# The arcs in the annuli

## Main results

* `Sutured.TraceClass.IsTube.not_eventually_mem_annulus`: the boundary curves of the surface cross
  the edges of the annuli.
* `Sutured.TraceClass.IsTube.isCrossingArc_iff`: the arcs from edge to edge that meet the suture
  once are the properly embedded non-separating arcs that meet the suture once.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.TraceClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {c : S × ℝ → M}
  {i : Fin γ.numAnnuli}

namespace IsTube

variable (hc : IsTube γ c)
include hc

/-- The surface crosses the edges of the annuli: near a point of an edge its boundary curve does not
stay in the annulus. -/
theorem not_eventually_mem_annulus {b : Circle → S} (hb : IsBoundaryLoop o c b) {θ : ℝ}
    (hθ : c (b (Circle.exp θ), 0) ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})
    (hR : c (b (Circle.exp θ), 0) ∈ γ.surfaceR) :
    ¬ ∀ᶠ θ' in 𝓝 θ, c (b (Circle.exp θ'), 0) ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  intro hnear
  have he := γ.collar_isEmbedding i
  have hcc := hc.contMDiff.continuous
  have hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (b ∘ Circle.exp) := hb.contMDiff.comp contMDiff_circleExp
  have hs := contMDiff_band hc.contMDiff hβ
  -- the band near the point lies in the collar
  have ho : IsOpen {p : ℝ × ℝ | c (b (Circle.exp p.1), p.2) ∈ range (γ.collar i)} := by
    have h1 := (γ.isOpenEmbedding_collarToBoundary i).isOpen_range.preimage
      (f := fun p : ℝ × ℝ => (⟨c (b (Circle.exp p.1), p.2), hc.mem_boundary (hb.mem_boundary _) _⟩ :
        (𝓡∂ 3).boundary M)) (hs.continuous.subtype_mk _)
    convert h1 using 1
    ext p
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, Subtype.ext hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, congrArg Subtype.val hq⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho (θ, 0) (image_subset_range _ _ hθ)
  set ε := min (δ / 2) 1
  have hε : 0 < ε := lt_min (half_pos hδ) one_pos
  let σ : ℝ → ℝ := fun u => ε * Real.sin (u / ε)
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ : ∀ u, |σ u| ≤ ε := fun u => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _))
  have hσd : HasDerivAt σ 1 0 := by
    have h1 := ((Real.hasDerivAt_sin (0 / ε)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const ε))
    have h2 := h1.const_mul ε
    simpa [hε.ne'] using h2
  let τ : ℝ × ℝ → ℝ × ℝ := fun u => (θ + σ u.1, σ u.2)
  have hτs : ContDiff ℝ ∞ τ :=
    (contDiff_const.add (hσs.comp contDiff_fst)).prodMk (hσs.comp contDiff_snd)
  have hτd : HasFDerivAt τ (.id ℝ (ℝ × ℝ)) 0 := by
    have h1 : HasFDerivAt (fun u : ℝ × ℝ => u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun u : ℝ × ℝ => u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      hasFDerivAt_snd
    have h3 := ((HasDerivAt.comp_hasFDerivAt (0 : ℝ × ℝ) hσd h1).const_add θ).prodMk
      (HasDerivAt.comp_hasFDerivAt (0 : ℝ × ℝ) hσd h2)
    rw [one_smul, one_smul] at h3
    exact h3
  have hG := hs.comp hτs.contMDiff
  have hmem : ∀ u, ∃ p, γ.collar i p = c (b (Circle.exp (τ u).1), (τ u).2) := fun u => by
    refine hball (Metric.mem_ball.2 ?_)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    simpa [τ] using And.intro ((hσ u.1).trans_lt hεδ) ((hσ u.2).trans_lt hεδ)
  choose K hK using hmem
  have hKc : Continuous K := he.continuous_iff.2 (by
    rw [show γ.collar i ∘ K = fun u => c (b (Circle.exp (τ u).1), (τ u).2) from funext hK]
    exact hG.continuous)
  obtain ⟨F, hF, hFe⟩ := exists_angle (continuous_fst.comp hKc)
  let k : ℝ × ℝ → ℂ := fun u => (F u : ℂ) + ((K u).2 : ℂ) * Complex.I
  have hre : ∀ u, (k u).re = F u := fun u => by simp [k]
  have hkim : ∀ u, (k u).im = (K u).2 := fun u => by simp [k]
  have hpk : ∀ u, (Circle.exp (k u).re, (k u).im) = K u := fun u =>
    Prod.ext (by rw [hre]; exact hFe u) (hkim u)
  obtain ⟨hks, hpos⟩ := (isPositivePlane_collar γ i).lift (k := k) hG (by fun_prop) fun u => by
    rw [hpk, hK]
    rfl
  have hbij : Bijective (fderiv ℝ k 0) := bijective_of_signedArea_pos (hpos 0 fun ν hν => by
    have h1 := hb.positive_band hc.contMDiff (fun p => (hc.bijective p).1)
      (fun x hx t => hc.mem_boundary hx t) (τ 0) ν hν
    have h2 := ((hs (τ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hτd.hasMFDerivAt
    rw [h2.mfderiv]
    exact h1)
  -- the height
  have hstrip : ∀ u, c (b (Circle.exp (τ u).1), (τ u).2) ∈
      γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} → |(k u).im| ≤ 1 := fun u ⟨p, hp, hpu⟩ => by
    rw [hkim, ← he.injective (hpu.trans (hK u).symm)]
    exact abs_le.2 hp
  have hτ0 : ∀ v, τ (0, v) = (θ, σ v) := fun v => Prod.ext (by simp [τ, hσ0]) rfl
  obtain ⟨s, hs1, hsv⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ v, (k (0, v)).im = s := by
    have hv : ∀ v, σ v ∈ Icc (-1 : ℝ) 1 := fun v => abs_le.1 ((hσ v).trans (min_le_right _ _))
    have hle : ∀ v, |(k (0, v)).im| ≤ 1 := fun v => hstrip _ (by
      rw [hτ0]
      exact hc.mem_annulus (hb.mem_boundary _) hθ (hv v))
    rcases hR with h | h
    · refine ⟨1, abs_one, fun v => le_antisymm (abs_le.1 (hle v)).2 ?_⟩
      rw [hkim, ← γ.mem_rPlus_iff i, hK, hτ0]
      exact (hc.mem_iff _ (hb.mem_boundary _) _ (hv v)).1.2 h
    · refine ⟨-1, by simp, fun v => le_antisymm ?_ (abs_le.1 (hle v)).1⟩
      rw [hkim, ← γ.mem_rMinus_iff i, hK, hτ0]
      exact (hc.mem_iff _ (hb.mem_boundary _) _ (hv v)).2.1.2 h
  have hext : IsLocalExtr (fun u : ℝ => (k (u, 0)).im) 0 := by
    have ht : Tendsto (fun u => θ + σ u) (𝓝 0) (𝓝 θ) := by
      have : Tendsto (fun u => θ + σ u) (𝓝 0) (𝓝 (θ + σ 0)) :=
        tendsto_const_nhds.add (hσs.continuous.tendsto 0)
      rwa [hσ0, add_zero] at this
    have hle : ∀ᶠ u : ℝ in 𝓝 0, |(k (u, 0)).im| ≤ 1 := (ht.eventually hnear).mono fun u hu =>
      hstrip _ (by
        show c (b (Circle.exp (θ + σ u)), σ 0) ∈ _
        rwa [hσ0])
    rcases eq_or_eq_neg_of_abs_eq hs1 with rfl | rfl
    · exact .inr (hle.mono fun u hu => (abs_le.1 hu).2.trans_eq (hsv 0).symm)
    · exact .inl (hle.mono fun u hu => (hsv 0).trans_le (abs_le.1 hu).1)
  have hd := Complex.imCLM.hasFDerivAt.comp 0 (hks.differentiable (by simp) 0).hasFDerivAt
  have hL1 : (fderiv ℝ k 0 (1, 0)).im = 0 := hext.hasDerivAt_eq_zero (HasFDerivAt.comp_hasDerivAt
    (f := fun u : ℝ => (u, (0 : ℝ))) 0 hd ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)))
  have hL2 : (fderiv ℝ k 0 (0, 1)).im = 0 := by
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => ((0 : ℝ), v)) 0 hd
      ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0))
    exact h1.unique ((hasDerivAt_const 0 s).congr_of_eventuallyEq (Eventually.of_forall hsv))
  obtain ⟨w, hw⟩ := hbij.2 Complex.I
  have hw' : w = w.1 • (1, 0) + w.2 • (0, 1) := by
    ext <;> simp
  rw [hw', map_add, map_smul, map_smul] at hw
  have := congrArg Complex.im hw
  simp [hL1, hL2] at this

variable [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]

/-- An arc of the surface in an annulus meets the edges at most in its end points. -/
theorem notMem_surfaceR {h : unitInterval → M} (hh : Continuous h) (hi : Injective h)
    (hr : ∀ t, h t ∈ c '' {p | p.2 = 0} ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})
    {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : h t ∉ γ.surfaceR := fun hR => by
  have := hc.isEmbedding_zero.t2Space
  -- the arc in the boundary of the surface
  have hx : ∀ t, ∃ x, c (x, 0) = h t := fun t => by
    obtain ⟨⟨x, s⟩, hs, hx⟩ := (hr t).1
    obtain rfl : s = 0 := hs
    exact ⟨x, hx⟩
  choose x hx using hx
  have hxc : Continuous x := hc.isEmbedding_zero.continuous_iff.2 (by
    rwa [show (fun x => c (x, 0)) ∘ x = h from funext hx])
  have hxb : ∀ t, x t ∈ (𝓡∂ 2).boundary S := fun t => (hc.mem_boundary_iff (x t, 0)).1 (by
    rw [hx]
    exact γ.collar_subset i (image_subset_range _ _ (hr t).2))
  obtain ⟨b, hb, hbr⟩ := exists_isBoundaryLoop hc.contMDiff hc.bijective
    (fun x hx t => hc.mem_boundary hx t) o (hxb t)
  have hsub : range x ⊆ range b := hbr ▸ (isPreconnected_range hxc).subset_connectedComponentIn
    (mem_range_self t) (range_subset_iff.2 hxb)
  -- its angle
  have hbe := (hb.contMDiff.continuous.isClosedEmbedding hb.injective).isEmbedding
  choose φ hφ using fun t => hsub (mem_range_self t)
  have hφc : Continuous φ := hbe.continuous_iff.2 (by rwa [show b ∘ φ = x from funext hφ])
  obtain ⟨F, hF, hFe⟩ := exists_angle (f := fun u : ℝ × ℝ => φ (projIcc 0 1 zero_le_one u.1))
    (hφc.comp (continuous_projIcc.comp continuous_fst))
  let ψ : ℝ → ℝ := fun s => F (s, 0)
  have hψ : ∀ s, c (b (Circle.exp (ψ s)), 0) = h (projIcc 0 1 zero_le_one s) := fun s => by
    rw [hFe, hφ, hx]
  have hψc : ContinuousOn ψ (Icc 0 1) := (hF.comp (by fun_prop)).continuousOn
  have hψi : InjOn ψ (Icc 0 1) := fun s hs s' hs' hss => by
    have h2 := hi ((hψ s).symm.trans ((congrArg (fun θ => c (b (Circle.exp θ), 0)) hss).trans
      (hψ s')))
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ hs'] at h2
    exact congrArg Subtype.val h2
  have ht0 : (0 : ℝ) < t := t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm)
  have ht1 : (t : ℝ) < 1 := t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)
  have hnear : ψ '' Icc 0 1 ∈ 𝓝 (ψ t) := by
    rcases hψc.strictMonoOn_of_injOn_Icc' zero_le_one hψi with hm | hm
    · exact mem_of_superset (Icc_mem_nhds (hm ⟨le_rfl, zero_le_one⟩ t.2 ht0)
        (hm t.2 ⟨zero_le_one, le_rfl⟩ ht1)) (intermediate_value_Icc zero_le_one hψc)
    · exact mem_of_superset (Icc_mem_nhds (hm t.2 ⟨zero_le_one, le_rfl⟩ ht1)
        (hm ⟨le_rfl, zero_le_one⟩ t.2 ht0)) (intermediate_value_Icc' zero_le_one hψc)
  have hψt : c (b (Circle.exp (ψ t)), 0) = h t := by rw [hψ, projIcc_val]
  refine hc.not_eventually_mem_annulus (i := i) hb (θ := ψ t) (hψt ▸ (hr t).2) (hψt ▸ hR)
    (mem_of_superset hnear ?_)
  rintro _ ⟨s, -, rfl⟩
  exact (congrArg (· ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) (hψ s)).mpr (hr _).2

/-- **The arcs in the annuli.**  An arc of the surface in an annulus is a crossing arc exactly when
it is properly embedded, does not separate the annulus and meets the suture in one point. -/
theorem isCrossingArc_iff {C : Set M}
    (hC : C ⊆ c '' {p | p.2 = 0} ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    IsCrossingArc γ i C ↔
      (∃ h : unitInterval ≃ₜ C, ∀ t, (h t : M) ∈ γ.surfaceR ↔ t = 0 ∨ t = 1) ∧
        IsPreconnected (γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ C) ∧
          ∃! z, γ.suture i z ∈ C := by
  have he := γ.collar_isEmbedding i
  rw [IsCrossingArc, ← and_assoc]
  refine and_congr_left fun _ => ?_
  -- an arc of the surface, in the coordinates of the annulus
  have key : ∀ h : unitInterval ≃ₜ C, ∃ g : C(unitInterval, Circle × ℝ), Injective g ∧
      (∀ t, γ.collar i (g t) = h t) ∧ (∀ t, (g t).2 ∈ Icc (-1 : ℝ) 1) ∧
      (∀ t, (h t : M) ∈ γ.surfaceR ↔ (g t).2 = -1 ∨ (g t).2 = 1) ∧
      (∀ t, t ≠ 0 → t ≠ 1 → (g t).2 ∈ Ioo (-1 : ℝ) 1) ∧
      (IsPreconnected (γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ C) ↔
        IsPreconnected ({p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} \ range g)) := fun h => by
    have hhc : Continuous fun t => (h t : M) := continuous_subtype_val.comp h.continuous
    have hhi : Injective fun t => (h t : M) := Subtype.val_injective.comp h.injective
    choose g hg1 hg using fun t => (hC (h t).2).2
    have hgc : Continuous g := he.continuous_iff.2 (by
      rwa [show γ.collar i ∘ g = fun t => (h t : M) from funext hg])
    have hgR : ∀ t, (h t : M) ∈ γ.surfaceR ↔ (g t).2 = -1 ∨ (g t).2 = 1 := fun t => by
      rw [SuturedManifold.surfaceR, mem_union, ← hg, γ.mem_rPlus_iff, γ.mem_rMinus_iff, or_comm]
      exact or_congr ⟨fun h => h.antisymm (hg1 t).1, fun h => h.le⟩
        ⟨fun h => (hg1 t).2.antisymm h, fun h => h.ge⟩
    refine ⟨⟨g, hgc⟩, fun t t' h' => hhi ((hg t).symm.trans ((congrArg _ h').trans (hg t'))), hg,
      hg1, hgR, fun t h0 h1 => ?_, ?_⟩
    · have := mt (hgR t).2 (hc.notMem_surfaceR hhc hhi (fun t => hC (h t).2) h0 h1)
      rw [not_or] at this
      exact ⟨(hg1 t).1.lt_of_ne' this.1, (hg1 t).2.lt_of_ne this.2⟩
    · rw [← he.isInducing.isPreconnected_image]
      refine iff_of_eq (congrArg _ ?_)
      rw [image_sdiff he.injective, ← range_comp]
      congr 1
      rw [ContinuousMap.coe_mk, show γ.collar i ∘ g = Subtype.val ∘ h from funext hg,
        h.surjective.range_comp, Subtype.range_coe]
  have harc : ∀ g : C(unitInterval, Circle × ℝ), Injective g → Jordan.IsArc (range g) (g 0) (g 1) :=
    fun g hg => .of_path ⟨g, rfl, rfl⟩ hg
  constructor
  · rintro ⟨h, z, z', h0, h1⟩
    obtain ⟨g, hgi, hg, hg1, hgR, hgo, hgc⟩ := key h
    have hg0 : g 0 = (z, -1) := he.injective ((hg 0).trans h0)
    have hg1' : g 1 = (z', 1) := he.injective ((hg 1).trans h1)
    refine ⟨⟨h, fun t => ⟨fun ht => ?_, ?_⟩⟩, hgc.2 (isPreconnected_strip_sdiff (harc g hgi) ?_ ?_)⟩
    · by_contra! hn
      rcases (hgR t).1 ht with h' | h'
      exacts [(hgo t hn.1 hn.2).1.ne' h', (hgo t hn.1 hn.2).2.ne h']
    · rintro (rfl | rfl)
      exacts [(hgR 0).2 (.inl (by rw [hg0])), (hgR 1).2 (.inr (by rw [hg1']))]
    · rintro _ ⟨t, rfl⟩ ht
      by_contra hn
      have ht0 : t ≠ 0 := fun e => hn (e ▸ rfl)
      have ht1 : t ≠ 1 := fun e => by
        rw [e, hg1'] at ht
        norm_num at ht
      exact (hgo t ht0 ht1).1.ne' ht
    · rintro _ ⟨t, rfl⟩ ht
      by_contra hn
      have ht1 : t ≠ 1 := fun e => hn (e ▸ rfl)
      have ht0 : t ≠ 0 := fun e => by
        rw [e, hg0] at ht
        norm_num at ht
      exact (hgo t ht0 ht1).2.ne ht
  · rintro ⟨⟨h, hR⟩, hp⟩
    obtain ⟨g, hgi, hg, hg1, hgR, hgo, hgc⟩ := key h
    rcases (hgR 0).1 ((hR 0).2 (.inl rfl)) with h0 | h0 <;>
      rcases (hgR 1).1 ((hR 1).2 (.inr rfl)) with h1 | h1
    · let r : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)
      have hr : ∀ p, (r p).2 = -p.2 := fun _ => rfl
      let g' : C(unitInterval, Circle × ℝ) := ⟨r ∘ g, r.continuous.comp g.continuous⟩
      have hrs : r '' {p | p.2 ∈ Icc (-1 : ℝ) 1} = {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
        ext p
        rw [r.image_eq_preimage_symm]
        show -p.2 ∈ Icc (-1 : ℝ) 1 ↔ p.2 ∈ Icc (-1 : ℝ) 1
        rw [mem_Icc, mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hp' := (hgc.1 hp).image r r.continuous.continuousOn
      rw [image_sdiff r.injective, ← range_comp, hrs] at hp'
      refine absurd hp' (not_isPreconnected_strip_sdiff (harc g' (r.injective.comp hgi)) ?_ ?_ ?_)
      · show -(g 0).2 = 1
        rw [h0, neg_neg]
      · show -(g 1).2 = 1
        rw [h1, neg_neg]
      · rintro _ ⟨t, rfl⟩ ht0 ht1
        show -(g t).2 < 1
        linarith [(hgo t (fun e => ht0 (e ▸ rfl)) fun e => ht1 (e ▸ rfl)).1]
    · exact ⟨h, (g 0).1, (g 1).1, by rw [← hg, ← h0], by rw [← hg, ← h1]⟩
    · exact ⟨unitInterval.symmHomeomorph.trans h, (g 1).1, (g 0).1, by
        rw [← h1]
        simpa using (hg 1).symm, by
        rw [← h0]
        simpa using (hg 0).symm⟩
    · refine absurd (hgc.1 hp) (not_isPreconnected_strip_sdiff (harc g hgi) h0 h1 ?_)
      rintro _ ⟨t, rfl⟩ ht0 ht1
      exact (hgo t (fun e => ht0 (e ▸ rfl)) fun e => ht1 (e ▸ rfl)).2

end IsTube

end Sutured.TraceClass
