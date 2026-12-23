import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Superlevel

/-!
# A smooth chart round a level disc

Let a disc be cut out as the zero set of `G` on the side `0 ≤ H`, with `G` and `H` independent on
its edge. For every small height `ε` the part `ε ≤ H` is a round disc in a chart of the space in
which `G` is the last coordinate, and the rest of the open disc is as near to the edge as we like.

## Main results

* `Canon.Chartwise.exists_discChart`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Two functions with independent differentials at a point have no common critical point near
it on any immersed plane in a level of the first. -/
theorem exists_nhds_fderiv_comp_ne_zero {O : Set N} (hO : IsOpen O) {G H : N → ℝ}
    (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O) (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H O)
    {y : N} (hy : y ∈ O) {v w : EuclideanSpace ℝ (Fin 3)}
    (hHv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ))
    (hGv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ))
    (hHw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y w ≠ (0 : ℝ)) :
    ∃ U ∈ 𝓝 y, ∀ (j : ℂ → N) (z : ℂ), ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j → j z ∈ U →
      (∀ a, G (j a) = 0) →
      (∃ P : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (j z) ∧ ∀ᶠ a in 𝓝 z, P (j a) = a) →
      fderiv ℝ (H ∘ j) z ≠ 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) y
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N := IsManifold.chart_mem_maximalAtlas y
  have hye : y ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 3)) y
  set V := e.target ∩ e.symm ⁻¹' O
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hO
  have hp : e y ∈ V := ⟨e.map_source hye, by rwa [mem_preimage, e.left_inv hye]⟩
  have hes := (contMDiffOn_symm_of_mem_maximalAtlas he).mono (inter_subset_left (t := e.symm ⁻¹' O))
  set g : (EuclideanSpace ℝ (Fin 3)) → ℝ := G ∘ e.symm
  set h : (EuclideanSpace ℝ (Fin 3)) → ℝ := H ∘ e.symm
  have hg : ContDiffOn ℝ ∞ g V := contMDiffOn_iff_contDiffOn.1 (hG.comp hes fun u hu => hu.2)
  have hh : ContDiffOn ℝ ∞ h V := contMDiffOn_iff_contDiffOn.1 (hH.comp hes fun u hu => hu.2)
  let pair : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ) :=
    fun u => (fderiv ℝ g u).prod (fderiv ℝ h u)
  -- a right inverse at the point
  have hGm := (hG.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
  have hHm := (hH.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [mfderiv_eq_fderiv_chartAt hGm] at hGv
  rw [mfderiv_eq_fderiv_chartAt hHm] at hHv hHw
  set a := fderiv ℝ g (e y) v
  set b := fderiv ℝ h (e y) w
  set c := fderiv ℝ g (e y) w
  let R : ℝ × ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a⁻¹ • v) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b⁻¹ • w - (c / (a * b)) • v)
  have hR : (pair (e y)).comp R = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have hA : fderiv ℝ g (e y) v = a := rfl
    have hB : fderiv ℝ h (e y) w = b := rfl
    have hC : fderiv ℝ g (e y) w = c := rfl
    have hD : fderiv ℝ h (e y) v = 0 := hHv
    have ha : a ≠ 0 := hGv
    have hb : b ≠ 0 := hHw
    refine ContinuousLinearMap.ext fun p => Prod.ext ?_ ?_
    · simp only [pair, R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        _root_.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_add, map_smul, map_sub,
        Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hA, hC,
        ContinuousLinearMap.id_apply]
      field_simp
      ring
    · simp only [pair, R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        _root_.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_add, map_smul, map_sub,
        Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, hD, hB,
        ContinuousLinearMap.id_apply]
      field_simp
      ring
  have hcont : ContinuousAt (fun u => (pair u).comp R) (e y) := by
    have h1 : ContinuousOn pair V := ((ContinuousLinearMap.prodₗᵢ ℝ).continuous).comp_continuousOn
      ((hg.continuousOn_fderiv_of_isOpen hV (by simp)).prodMk
        (hh.continuousOn_fderiv_of_isOpen hV (by simp)))
    exact (h1.continuousAt (hV.mem_nhds hp)).clm_comp continuousAt_const
  have hevu : ∀ᶠ u in 𝓝 (e y), ((pair u).comp R).IsInvertible :=
    hcont.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), by rw [hR]; rfl⟩)
  refine ⟨e.source ∩ O ∩ e ⁻¹' {u | ((pair u).comp R).IsInvertible},
    inter_mem (inter_mem (e.open_source.mem_nhds hye) (hO.mem_nhds hy))
      ((e.continuousAt hye).preimage_mem_nhds hevu), ?_⟩
  rintro j z hj ⟨⟨hje, hjO⟩, A, hA⟩ hjG ⟨P, hP, hPj⟩ hzero
  set k : ℂ → (EuclideanSpace ℝ (Fin 3)) := e ∘ j
  have hkV : k z ∈ V := ⟨e.map_source hje, show e.symm (e (j z)) ∈ O by rwa [e.left_inv hje]⟩
  have hk : ContDiffAt ℝ ∞ k z := contMDiffAt_iff_contDiffAt.1
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hje)).comp z
      hj.contMDiffAt)
  have hkd := hk.differentiableAt (by simp)
  have hev : ∀ᶠ x in 𝓝 z, j x ∈ e.source :=
    hj.continuous.continuousAt.eventually_mem (e.open_source.mem_nhds hje)
  have hgz : (fderiv ℝ g (k z)).comp (fderiv ℝ k z) = 0 := by
    rw [← fderiv_comp z ((hg.contDiffAt (hV.mem_nhds hkV)).differentiableAt (by simp)) hkd]
    refine (Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) ?_).trans (fderiv_const_apply _)
    filter_upwards [hev] with x hx
    change G (e.symm (e (j x))) = 0
    rw [e.left_inv hx, hjG]
  have hhz : (fderiv ℝ h (k z)).comp (fderiv ℝ k z) = 0 := by
    rw [← fderiv_comp z ((hh.contDiffAt (hV.mem_nhds hkV)).differentiableAt (by simp)) hkd, ← hzero]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hev] with x hx
    change H (e.symm (e (j x))) = H (j x)
    rw [e.left_inv hx]
  have hki : Injective (fderiv ℝ k z) := by
    have hPd : ContDiffAt ℝ ∞ (P ∘ e.symm) (k z) := contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (k z) (by rwa [show e.symm (k z) = j z from e.left_inv hje])
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds hkV.1)))
    have h1 : fderiv ℝ ((P ∘ e.symm) ∘ k) z = ContinuousLinearMap.id ℝ ℂ := by
      refine (Filter.EventuallyEq.fderiv_eq (f := id) ?_).trans fderiv_id
      filter_upwards [hev, hPj] with x hx hx'
      change P (e.symm (e (j x))) = x
      rw [e.left_inv hx, hx']
    rw [fderiv_comp z (hPd.differentiableAt (by simp)) hkd] at h1
    exact LeftInverse.injective (g := fderiv ℝ (P ∘ e.symm) (k z)) fun p => DFunLike.congr_fun h1 p
  -- the plane lies in the kernel of the surjective pair, which is a line
  have hsurj : Surjective (pair (k z)) := fun p =>
    ⟨R (A.symm p), (DFunLike.congr_fun hA (A.symm p)).symm.trans (A.apply_symm_apply p)⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (pair (k z)).toLinearMap
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin] at h1
  have h2 : LinearMap.range (fderiv ℝ k z).toLinearMap ≤
      LinearMap.ker (pair (k z)).toLinearMap := by
    rintro _ ⟨p, rfl⟩
    exact Prod.ext (DFunLike.congr_fun hgz p) (DFunLike.congr_fun hhz p)
  have h3 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj hki, Complex.finrank_real_complex] at h3
  omega

/-- A small height cuts off a round disc in a chart in which `G` is the last coordinate. -/
theorem exists_discChart [T2Space N] {O : Set N} (hO : IsOpen O) {G H : N → ℝ}
    (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O) (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H O)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N} (hφ : Continuous φ) (hinj : Injective φ)
    (hrange : range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y})
    (hrim : ∀ p, H (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (hdG : ∀ y ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ))
    (hind : ∀ y ∈ range φ, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ))
    (hdH : ∀ y ∈ range φ, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v ≠ (0 : ℝ))
    {Ω : Set N} (hΩ : IsOpen Ω) (hΩrim : ∀ y ∈ range φ, H y = 0 → y ∈ Ω) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
      ∃ (j : ℂ → N) (e : OpenPartialHomeomorph (ℂ × ℝ) N), IsEmbedding j ∧
        range j = {y | y ∈ O ∧ G y = 0 ∧ 0 < H y} ∧
        (∀ z, H (j z) = ε ↔ ‖z‖ = 1) ∧ (∀ z, ε < H (j z) ↔ ‖z‖ < 1) ∧
        (∀ z, 1 ≤ ‖z‖ → j z ∈ Ω) ∧ (∀ z, ‖z‖ = 1 → fderiv ℝ (H ∘ j) z ≠ 0) ∧
        (∀ z, ‖z‖ ≤ 1 → (z, 0) ∈ e.source ∧ e (z, 0) = j z) ∧ e.target ⊆ O ∧
        (∀ p ∈ e.source, G (e p) = p.2) ∧
        ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target := by
  obtain ⟨j, hj, hje, hjr, hjP⟩ := exists_levelPlane hO hG hφ hinj hrange hrim hdG
  have hjmem : ∀ z, j z ∈ O ∧ G (j z) = 0 ∧ 0 < H (j z) := fun z =>
    hjr.subset (mem_range_self z)
  have hD : IsCompact (range φ) := isCompact_range hφ
  have hHc : ContinuousOn H O := hH.continuousOn
  have hDO : range φ ⊆ O := fun y hy => (hrange.subset hy).1
  have hback : ∀ y ∈ range φ, 0 < H y → y ∈ range j := fun y hy hpos =>
    hjr.superset ⟨(hrange.subset hy).1, (hrange.subset hy).2.1, hpos⟩
  have hfront : range j ⊆ range φ := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hjr.subset hy
    exact hrange.superset ⟨h1, h2, h3.le⟩
  have hcj : ∀ C ⊆ range φ, IsCompact C → (∀ y ∈ C, 0 < H y) → IsCompact (j ⁻¹' C) :=
    fun C hC hCc hpos => hje.isCompact_preimage' hCc fun y hy => hback y (hC hy) (hpos y hy)
  -- off a neighbourhood of the rim the points are compact in the plane
  have hgood : ∀ y ∈ range φ, H y = 0 → ∃ U ∈ 𝓝 y, U ⊆ Ω ∧
      ∀ z, j z ∈ U → fderiv ℝ (H ∘ j) z ≠ 0 := fun y hy h0 => by
    obtain ⟨v, hHv, hGv⟩ := hind y hy h0
    obtain ⟨w, hw⟩ := hdH y hy h0
    obtain ⟨U, hU, hUj⟩ := exists_nhds_fderiv_comp_ne_zero hO hG hH (hDO hy) hHv hGv hw
    exact ⟨U ∩ Ω, inter_mem hU (hΩ.mem_nhds (hΩrim y hy h0)), inter_subset_right,
      fun z hz => hUj j z hj hz.1 (fun a => (hjmem a).2.1) (hjP z)⟩
  choose! U hU hUΩ hUj using hgood
  set R := ⋃ y ∈ {y | y ∈ range φ ∧ H y = 0}, interior (U y)
  have hR : IsOpen R := isOpen_biUnion fun y _ => isOpen_interior
  set C₀ := range φ \ R
  have hC₀ : IsCompact C₀ := hD.diff hR
  have hC₀pos : ∀ y ∈ C₀, 0 < H y := fun y hy =>
    ((hrange.subset hy.1).2.2).lt_of_ne fun h0 => hy.2 (mem_iUnion₂.2 ⟨y, ⟨hy.1, h0.symm⟩,
      mem_interior_iff_mem_nhds.2 (hU y hy.1 h0.symm)⟩)
  obtain ⟨r, hr⟩ := (hcj C₀ sdiff_subset hC₀ hC₀pos).isBounded.subset_closedBall 0
  set g : ℂ → ℝ := H ∘ j
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => contMDiffAt_iff_contDiffAt.1
    ((hH.contMDiffAt (hO.mem_nhds (hjmem z).1)).comp z hj.contMDiffAt)
  have hnot : ∀ z, r < ‖z‖ → j z ∈ R := fun z hz => by_contra fun h =>
    not_le.2 hz (mem_closedBall_zero_iff.1 (hr ⟨hfront (mem_range_self z), h⟩))
  have hcrit : ∀ z, fderiv ℝ g z = 0 → ‖z‖ ≤ r := fun z hz => by
    by_contra hzr
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hnot z (not_le.1 hzr))
    exact hUj y hy.1 hy.2 z (interior_subset hzy) hz
  have hgc : ∀ c, 0 < c → IsCompact {z | c ≤ g z} := fun c hc => by
    have h1 : IsCompact (range φ ∩ H ⁻¹' Ici c) := hD.of_isClosed_subset
      ((hHc.mono hDO).preimage_isClosed_of_isClosed hD.isClosed isClosed_Ici) inter_subset_left
    convert hcj _ inter_subset_left h1 fun y hy => hc.trans_le hy.2 using 1
    ext z
    exact ⟨fun h => ⟨hfront (mem_range_self z), h⟩, fun h => h.2⟩
  obtain ⟨ε₁, hε₁, hε⟩ := PlaneCurves.exists_diffeomorph_superlevel hg
    (fun z => (hjmem z).2.2) hgc hcrit
  -- low points lie in Ω
  obtain ⟨ε₂, hε₂, hlow⟩ := hC₀.exists_forall_le' (hHc.mono (sdiff_subset.trans hDO)) hC₀pos
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε0 hεlt => ?_⟩
  obtain ⟨ψ, hψeq, hψlt, hψreg⟩ := hε ε hε0 (hεlt.trans_le (min_le_left _ _))
  set j' : ℂ → N := j ∘ ψ
  have hj' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j' := hj.comp ψ.contMDiff
  have hj'mem : ∀ z, j' z ∈ O ∧ G (j' z) = 0 ∧ 0 < H (j' z) := fun z => hjmem _
  have hB : IsCompact (j' '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image hj'.continuous
  obtain ⟨Φ, X, δ, Ω', hc, hBΩ, hΩO, hδ⟩ := exists_isFlowCollar hO hG hB
    (fun y ⟨z, _, hz⟩ => hz ▸ (hj'mem z).1)
    (fun y ⟨z, _, hz⟩ h0 => by
      obtain ⟨v, hv⟩ := hdG y (hfront (hz ▸ mem_range_self _))
      exact hv (by rw [h0]; rfl))
    (fun y ⟨z, _, hz⟩ => hz ▸ (hj'mem z).2.1)
  let F : ℂ × ℝ → N := fun p => Φ p.2 (j' p.1)
  have hF : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F :=
    hc.contMDiff_flow.comp (contDiff_snd.contMDiff.prodMk (hj'.comp contDiff_fst.contMDiff))
  set U' : Set (ℂ × ℝ) := {p | j' p.1 ∈ Ω' ∧ |p.2| < δ}
  have hU' : IsOpen U' := (hc.isOpen.preimage (hj'.continuous.comp continuous_fst)).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hUval : ∀ p ∈ U', F p ∈ Ω' ∧ G (F p) = p.2 ∧ collarProjection G Φ (F p) = j' p.1 :=
    fun p hp => hc.flow_mem hp.1 (hj'mem _).2.1 hp.2
  set K : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ {0}
  have hKU : K ⊆ U' := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    exact ⟨hBΩ ⟨z, hz, rfl⟩, by simpa using hδ⟩
  have hinjK : InjOn F K := by
    rintro ⟨a, s⟩ ⟨-, rfl : s = 0⟩ ⟨b, t⟩ ⟨-, rfl : t = 0⟩ hab
    have h1 : j (ψ a) = j (ψ b) := by simpa [F, j', hc.zero] using hab
    rw [ψ.injective (hje.injective h1)]
  have : Nonempty (ℂ × ℝ) := ⟨0⟩
  obtain ⟨e, hKe, heU, hef, hes, hes'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (by simp [Complex.finrank_real_complex]) (f := F)
    ((isCompact_closedBall _ _).prod isCompact_singleton) hU' hKU hF.contMDiffOn hinjK
    fun p hp => by
      obtain ⟨P, hP, hPj⟩ := hjP (ψ p.1)
      refine ⟨fun y => (ψ.symm (P (collarProjection G Φ y)), G y), ?_, ?_⟩
      · refine ContMDiffAt.prodMk_space ?_ ?_
        · refine ψ.symm.contMDiff.contMDiffAt.comp _ (ContMDiffAt.comp (g := P) _ ?_
            (hc.contMDiffOn_projection.contMDiffAt (hc.isOpen.mem_nhds (hUval p (hKU hp)).1)))
          rw [(hUval p (hKU hp)).2.2]
          exact hP
        · exact hG.contMDiffAt (hO.mem_nhds (hΩO (hUval p (hKU hp)).1))
      · have h1 : ∀ᶠ q in 𝓝 p, P (j (ψ q.1)) = ψ q.1 :=
          ((ψ.continuous.comp continuous_fst).tendsto p).eventually hPj
        filter_upwards [hU'.mem_nhds (hKU hp), h1] with q hq hqP
        obtain ⟨-, hqG, hqπ⟩ := hUval q hq
        rw [hqπ, hqG, show P (j' q.1) = ψ q.1 from hqP, ψ.symm_apply_apply]
  refine ⟨j', e, hje.comp ψ.toHomeomorph.isEmbedding, ?_, hψeq, hψlt, fun z hz => ?_,
    fun z hz hd => ?_, fun z hz => ⟨hKe ⟨mem_closedBall_zero_iff.2 hz, rfl⟩, ?_⟩,
    fun y hy => ?_, fun p hp => ?_, hes, hes'⟩
  · rw [show range j' = range j from ψ.toEquiv.surjective.range_comp j]
    exact hjr
  · have hle : H (j' z) ≤ ε := by
      by_contra hlt
      exact ((hψlt z).1 (not_le.1 hlt)).not_ge hz
    have hmem : j' z ∈ R := by_contra fun h => (hle.trans_lt
      (hεlt.trans_le (min_le_right _ _))).not_ge (hlow _ ⟨hfront (mem_range_self _), h⟩)
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hmem
    exact hUΩ y hy.1 hy.2 (interior_subset hzy)
  · refine hψreg (ψ z) ((hψeq z).2 hz) ?_
    have hψd : ContDiff ℝ ∞ ψ := ψ.contMDiff.contDiff
    have hψi : ContDiff ℝ ∞ ψ.symm := ψ.symm.contMDiff.contDiff
    have h1 : g = (H ∘ j') ∘ ψ.symm := funext fun u => by
      change H (j u) = H (j (ψ (ψ.symm u)))
      rw [ψ.apply_symm_apply]
    rw [h1, fderiv_comp (f := ψ.symm) (g := H ∘ j') _
      (((hg.comp hψd).differentiable (by simp)) _) (hψi.differentiable (by simp) _),
      ψ.symm_apply_apply, hd, ContinuousLinearMap.zero_comp]
  · rw [hef]
    change Φ 0 (j' z) = j' z
    rw [hc.zero]
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
    rw [hef]
    exact hΩO (hUval p (heU hp)).1
  · rw [hef]
    exact (hUval p (heU hp)).2.1

end Canon.Chartwise
