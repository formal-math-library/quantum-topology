import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.GermExtension

/-!
# A germ along a sphere extends over the ball side

Two sides bounded by spheres, with spheres inside bounding balls, are each a band and a ball: the
level sphere at a small height bounds a ball which is the rest of the side. A germ along the zero
level carries the one band onto the other, and on the ball it is extended by the germ theorem for
the round sphere.

## Main results

* `Canon.Chartwise.exists_extension_ball`
-/

noncomputable section

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']

/-- A smooth open partial homeomorphism with smooth inverse is a local diffeomorphism on its
source. -/
private theorem isLocalDiffeomorphAt_of_contMDiffOn {φ : OpenPartialHomeomorph N N'}
    (h : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source)
    (h' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target) {x : N} (hx : x ∈ φ.source) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x :=
  ⟨{ toPartialEquiv := φ.toPartialEquiv
     open_source := φ.open_source
     open_target := φ.open_target
     contMDiffOn_toFun := h
     contMDiffOn_invFun := h' }, hx, fun _ _ => rfl⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- Just inside a regular side is a product band. -/
private theorem exists_band {h : N → ℝ} (hh : IsRegularSide h) {O : Set N} (hO : IsOpen O)
    (hSO : {x | h x = 0} ⊆ O) :
    ∃ ε > 0, {x | 0 ≤ h x ∧ h x ≤ ε} ⊆ O ∧
      (∀ x, h x = ε → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) ∧
      Nonempty ({x | h x = ε} ≃ₜ {x | h x = 0}) ∧ IsPreconnected {x | 0 < h x ∧ h x < ε} ∧
      {x | h x = 0} ⊆ closure {x | 0 < h x ∧ h x < ε} := by
  have hc := hh.contMDiff.continuous
  have hSK : IsCompact {x | h x = 0} :=
    hh.isCompact.of_isClosed_subset (isClosed_eq hc continuous_const) fun x (hx : h x = 0) => hx.ge
  obtain ⟨Fl, X, δ, Ω, hfl, hSΩ, -, hδ⟩ := exists_isFlowCollar isOpen_univ hh.contMDiff.contMDiffOn
    hSK (subset_univ _) hh.regular fun x hx => hx
  have hflc : Continuous fun p : ℝ × N => Fl p.1 p.2 := hfl.continuous_flow
  obtain ⟨ε, hε, hεδ, hεO⟩ : ∃ ε > 0, ε < δ ∧ {x | 0 ≤ h x ∧ h x ≤ ε} ⊆ O ∩ Ω := by
    set K₀ := {x | 0 ≤ h x} \ (O ∩ Ω)
    rcases K₀.eq_empty_or_nonempty with he | hne
    · exact ⟨δ / 2, by positivity, by linarith, fun x hx => by
        by_contra hn
        exact (eq_empty_iff_forall_notMem.1 he) x ⟨hx.1, hn⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (hh.isCompact.diff (hO.inter hfl.isOpen)).exists_isMinOn hne
      hc.continuousOn
    have hpos : 0 < h x₀ := lt_of_le_of_ne hx₀.1 fun e => hx₀.2 ⟨hSO e.symm, hSΩ e.symm⟩
    refine ⟨min (δ / 2) (h x₀ / 2), by positivity, (min_le_left _ _).trans_lt (by linarith),
      fun x hx => ?_⟩
    by_contra hn
    have h1 : h x₀ ≤ h x := hmin ⟨hx.1, hn⟩
    linarith [hx.2.trans (min_le_right _ _)]
  have hflow : ∀ z, h z = 0 → ∀ t, 0 ≤ t → t ≤ ε → h (Fl t z) = t :=
    fun z hz t h0 h1 => (hfl.flow_mem (hSΩ hz) hz (abs_lt.2 ⟨by linarith, by linarith⟩)).2.1
  have hproj : ∀ x, 0 ≤ h x → h x ≤ ε →
      h (collarProjection h Fl x) = 0 ∧ Fl (h x) (collarProjection h Fl x) = x :=
    fun x h0 h1 => ⟨(hfl.projection_mem (hεO ⟨h0, h1⟩).2).2, hfl.flow_projection x⟩
  refine ⟨ε, hε, fun x hx => (hεO hx).1, fun x hx he => ?_, ⟨?_⟩, ?_, fun x hx => ?_⟩
  · have h1 := hfl.mfderiv_field (hεO ⟨hx.symm ▸ hε.le, hx.le⟩).2
    rw [he] at h1
    exact one_ne_zero (show (1 : ℝ) = 0 from h1.symm)
  · exact
      { toFun := fun x => ⟨collarProjection h Fl x,
          (hproj x (x.2.symm ▸ hε.le) (le_of_eq x.2)).1⟩
        invFun := fun z => ⟨Fl ε z, hflow z z.2 ε hε.le le_rfl⟩
        left_inv := fun x => Subtype.ext <| by
          have := (hproj x (x.2.symm ▸ hε.le) (le_of_eq x.2)).2
          rwa [show h x = ε from x.2] at this
        right_inv := fun z => Subtype.ext
          (hfl.flow_mem (hSΩ z.2) z.2 (abs_lt.2 ⟨by linarith, hεδ⟩)).2.2
        continuous_toFun := Continuous.subtype_mk
          (hflc.comp ((hc.neg.comp continuous_subtype_val).prodMk continuous_subtype_val)) _
        continuous_invFun := Continuous.subtype_mk
          (hflc.comp (continuous_const.prodMk continuous_subtype_val)) _ }
  · have he : {x | 0 < h x ∧ h x < ε} =
        (fun p : ℝ × N => Fl p.1 p.2) '' (Ioo 0 ε ×ˢ {x | h x = 0}) := by
      ext x
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨(h x, collarProjection h Fl x), ⟨⟨h0, h1⟩, (hproj x h0.le h1.le).1⟩,
          (hproj x h0.le h1.le).2⟩
      · rintro ⟨⟨t, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩
        simp only [mem_ofPred_eq, hflow z hz t h0.le h1.le]
        exact ⟨h0, h1⟩
    rw [he]
    exact (isPreconnected_Ioo.prod hh.isConnected_zeros.isPreconnected).image _ hflc.continuousOn
  · have h0 : (0 : ℝ) ∈ closure (Ioo 0 ε) := by
      rw [closure_Ioo hε.ne]
      exact ⟨le_rfl, hε.le⟩
    have := image_closure_subset_closure_image
      (hflc.comp (continuous_id.prodMk (continuous_const (y := x)))) ⟨0, h0, hfl.zero x⟩
    refine closure_mono ?_ this
    rintro _ ⟨t, ht, rfl⟩
    simp only [comp_apply, mem_ofPred_eq, id, hflow x hx t ht.1.le ht.2.le]
    exact ht

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- If a germ carries a band onto a band whose inner sphere bounds a ball, the band and the ball
make up the side, and across the sphere the height passes from below to above as the radius
falls. -/
private theorem band_union_ball [T2Space N'] {h : N → ℝ} {h' : N' → ℝ} (hh : IsRegularSide h)
    (hh' : IsRegularSide h') {φ : OpenPartialHomeomorph N N'} (hφ : IsSideGerm h h' φ) {ε : ℝ}
    (hε : 0 < ε) (hband : {x | 0 ≤ h x ∧ h x ≤ ε} ⊆ φ.source)
    (hreg : ∀ x, h x = ε → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hconn : IsPreconnected {x | 0 < h x ∧ h x < ε})
    (hcl : {x | h x = 0} ⊆ closure {x | 0 < h x ∧ h x < ε})
    {Φ : OpenPartialHomeomorph N' E3} (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) (htgt : Φ.target = univ)
    (hZ : φ '' {x | h x = ε} = Φ.symm '' sphere 0 1)
    (hin : Φ.symm '' closedBall 0 1 ⊆ {y | 0 < h' y}) :
    φ '' {x | 0 ≤ h x ∧ h x < ε} ∪ Φ.symm '' closedBall 0 1 = {y | 0 ≤ h' y} ∧
      Disjoint (φ '' {x | 0 ≤ h x ∧ h x < ε}) (Φ.symm '' closedBall 0 1) ∧
      ∀ᶠ v in 𝓝ˢ (sphere (0 : E3) 1),
        Φ.symm v ∈ φ.target ∧ (‖v‖ < 1 ↔ ε < h (φ.symm (Φ.symm v))) := by
  have hc := hh.contMDiff.continuous
  have hΦc : Continuous Φ.symm :=
    continuousOn_univ.1 (htgt ▸ Φ.symm.continuousOn)
  have hΦi : Injective Φ.symm :=
    injOn_univ.1 (htgt ▸ Φ.symm.injOn)
  have hΦv : ∀ v, Φ.symm v ∈ Φ.source := fun v => Φ.map_target (htgt ▸ mem_univ v)
  have hsrc : ∀ A : Set E3, A ⊆ Φ.symm.source := fun A => by
    rw [Φ.symm_source, htgt]; exact subset_univ A
  set T := {x | 0 < h x ∧ h x < ε}
  set L := {x | 0 ≤ h x ∧ h x ≤ ε}
  have hTs : T ⊆ φ.source := fun x hx => hband ⟨hx.1.le, hx.2.le⟩
  have hT'o : IsOpen (φ '' T) := φ.isOpen_image_of_subset_source
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)) hTs
  have hL' : IsCompact (φ '' L) :=
    (hh.isCompact.of_isClosed_subset
      ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
      fun x hx => hx.1).image_of_continuousOn (φ.continuousOn.mono hband)
  have hL'K : φ '' L ⊆ {y | 0 ≤ h' y} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.lt_or_eq with hp | hz
    · exact ((hφ.pos_iff x (hband hx)).2 hp).le
    · exact ((hφ.eq_zero_iff (hband hx)).2 hz.symm).ge
  set B := Φ.symm '' closedBall 0 1
  set B₀ := Φ.symm '' ball 0 1
  have hBc : IsCompact B := (isCompact_closedBall 0 1).image hΦc
  have hB₀o : IsOpen B₀ :=
    Φ.symm.isOpen_image_of_subset_source isOpen_ball (hsrc _)
  have hB₀B : B₀ ⊆ B := image_mono ball_subset_closedBall
  have hBsplit : B = B₀ ∪ φ '' {x | h x = ε} := by
    rw [hZ, ← image_union, ball_union_sphere]
  have hBZ : Disjoint B₀ (φ '' {x | h x = ε}) := by
    rw [hZ]
    exact (disjoint_image_iff hΦi).2 sphere_disjoint_ball.symm
  -- the open ball avoids the band
  have hB₀L : Disjoint B₀ (φ '' L) := by
    have hsub : B₀ ∩ φ '' L ⊆ φ '' T := by
      rintro y ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨(hφ.pos_iff x (hband hx)).1 (hin (hB₀B hy)), lt_of_le_of_ne hx.2
        fun e => disjoint_left.1 hBZ hy ⟨x, e, rfl⟩⟩, rfl⟩
    refine disjoint_left.2 fun y hy hyL => ?_
    rcases ((convex_ball (0 : E3) 1).isPreconnected.image _ hΦc.continuousOn).subset_or_subset
        hT'o hL'.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left
          (image_mono (show T ⊆ L from fun x hx => ⟨hx.1.le, hx.2.le⟩)))
        (fun z hz => (em (z ∈ φ '' L)).imp (fun hzL => hsub ⟨hz, hzL⟩) id) with hin' | hout
    · -- otherwise the ball would be the band, whose closure reaches the zero level
      have hTB : φ '' T ⊆ B₀ := by
        refine (hconn.image _ (φ.continuousOn.mono hTs)).subset_left_of_subset_union hB₀o
          hBc.isClosed.isOpen_compl (disjoint_compl_right.mono_left hB₀B) (fun z hz => ?_)
          ⟨y, hin' hy, hy⟩
        refine or_iff_not_imp_right.2 fun hzB => ?_
        rw [mem_compl_iff, not_not, hBsplit] at hzB
        refine hzB.resolve_right ?_
        rintro ⟨x, hx, hxz⟩
        obtain ⟨w, hw, rfl⟩ := hz
        rw [φ.injOn (hband ⟨hx.symm ▸ hε.le, le_of_eq hx⟩) (hTs hw) hxz] at hx
        exact hw.2.ne hx
      obtain ⟨x, hx⟩ := hh.isConnected_zeros.nonempty
      have hx' : φ x ∈ closure (φ '' T) :=
        (φ.continuousAt (hφ.subset_source hx)).continuousWithinAt.mem_closure_image (hcl hx)
      have := hin (closure_minimal (hTB.trans hB₀B) hBc.isClosed hx')
      exact absurd this (by simp [(hφ.eq_zero_iff (hφ.subset_source hx)).2 hx])
    · exact hout hy hyL
  -- a shell about the sphere
  set F : E3 → N := fun v => φ.symm (Φ.symm v)
  set O := {v | Φ.symm v ∈ φ.target} ∩ {v | 0 < h (F v)}
  have hO₁ : IsOpen {v | Φ.symm v ∈ φ.target} := φ.open_target.preimage hΦc
  have hFc : ContinuousOn F {v | Φ.symm v ∈ φ.target} :=
    φ.symm.continuousOn.comp hΦc.continuousOn fun v hv => hv
  have hO : IsOpen O := (hc.comp_continuousOn hFc).isOpen_inter_preimage hO₁ isOpen_Ioi
  have hSO : sphere (0 : E3) 1 ⊆ O := fun v hv => by
    obtain ⟨x, hx, hxv⟩ := hZ.superset (mem_image_of_mem Φ.symm hv)
    have hxs : x ∈ φ.source := hband ⟨hx.symm ▸ hε.le, le_of_eq hx⟩
    refine ⟨show Φ.symm v ∈ φ.target from hxv ▸ φ.map_source hxs, show 0 < h (F v) from ?_⟩
    rw [show F v = x by change φ.symm (Φ.symm v) = x; rw [← hxv, φ.left_inv hxs], hx]
    exact hε
  obtain ⟨η, hη, hηO⟩ := (isCompact_sphere (0 : E3) 1).exists_thickening_subset_open hO hSO
  set W := O ∩ thickening η (sphere (0 : E3) 1)
  have hWo : IsOpen W := hO.inter isOpen_thickening
  have hzero : ∀ v ∈ O, h (F v) = ε → ‖v‖ = 1 := fun v hv he => by
    obtain ⟨w, hw, hwv⟩ := hZ.subset ⟨F v, he, φ.right_inv hv.1⟩
    exact hΦi hwv ▸ mem_sphere_zero_iff_norm.1 hw
  have hone : ∀ v ∈ O, ‖v‖ = 1 → h (F v) = ε := fun v hv h1 => by
    obtain ⟨x, hx, hxv⟩ := hZ.superset
      (mem_image_of_mem Φ.symm (mem_sphere_zero_iff_norm.2 h1))
    change h (φ.symm (Φ.symm v)) = ε
    rw [← hxv, φ.left_inv (hband ⟨hx.symm ▸ hε.le, le_of_eq hx⟩), hx]
  have hinner : ∀ v ∈ O, ‖v‖ < 1 → ε < h (F v) := fun v hv h1 => by
    by_contra hle
    exact disjoint_left.1 hB₀L (mem_image_of_mem _ (mem_ball_zero_iff.2 h1))
      ⟨F v, ⟨(show 0 < h (F v) from hv.2).le, not_lt.1 hle⟩, φ.right_inv hv.1⟩
  -- the outer half of the shell
  set Q := (fun p : E3 × ℝ => p.2 • p.1) '' (sphere (0 : E3) 1 ×ˢ Ioo 1 (1 + η))
  have hQc : IsPreconnected Q :=
    ((isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 1).prod isPreconnected_Ioo).image _ (continuous_snd.smul continuous_fst).continuousOn
  have hQO : Q ⊆ O := by
    rintro _ ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
    refine hηO (mem_thickening_iff.2 ⟨u, hu, ?_⟩)
    change dist (r • u) u < η
    rw [dist_eq_norm, ← one_smul ℝ u, smul_smul, mul_one, ← sub_smul, norm_smul,
      mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hQmem : ∀ v, 1 < ‖v‖ → ‖v‖ < 1 + η → v ∈ Q := fun v h1 h2 => by
    have h0 : (0 : ℝ) < ‖v‖ := one_pos.trans h1
    refine ⟨(‖v‖⁻¹ • v, ‖v‖), ⟨?_, h1, h2⟩, smul_inv_smul₀ h0.ne' v⟩
    simp [norm_smul, h0.ne']
  have hQnorm : ∀ v ∈ Q, 1 < ‖v‖ := by
    rintro _ ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
    change 1 < ‖r • u‖
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs,
      abs_of_pos (one_pos.trans hr.1)]
    exact hr.1
  have hWQ : ∀ v ∈ W, 1 < ‖v‖ → v ∈ Q := fun v hv h1 => by
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.1 hv.2
    refine hQmem v h1 ?_
    have := norm_le_norm_add_norm_sub' v u
    rw [mem_sphere_zero_iff_norm.1 hu, ← dist_eq_norm] at this
    linarith
  have houter : ∀ v ∈ W, 1 < ‖v‖ → h (F v) < ε := by
    obtain ⟨u₀, hu₀⟩ : (sphere (0 : E3) 1).Nonempty := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hu₀W : u₀ ∈ W := ⟨hSO hu₀, self_subset_thickening hη _ hu₀⟩
    obtain ⟨x, hx, hxv⟩ := hZ.superset (mem_image_of_mem Φ.symm hu₀)
    have hxs : x ∈ φ.source := hband ⟨hx.symm ▸ hε.le, le_of_eq hx⟩
    have hu₁ : h (F u₀) = ε := hone u₀ hu₀W.1 (mem_sphere_zero_iff_norm.1 hu₀)
    have hd : fderiv ℝ (fun v => h (F v)) u₀ ≠ 0 := fun h0 => by
      refine hreg x hx ?_
      have hu : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun v => h (F v)) u₀ := by
        have hat : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ.symm (Φ.symm u₀) :=
          hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hu₀W.1.1)
        exact hh.contMDiff.contMDiffAt.comp u₀ (hat.comp u₀
          (hΦ'.contMDiffAt (Φ.open_target.mem_nhds (htgt ▸ mem_univ _))))
      have hφx : φ x ∈ Φ.source := hxv ▸ hΦv u₀
      have hG : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => Φ (φ z)) x :=
        (hΦ.contMDiffAt (Φ.open_source.mem_nhds hφx)).comp x
          (hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hxs))
      have hGx : Φ (φ x) = u₀ := by rw [hxv]; exact Φ.right_inv (htgt ▸ mem_univ u₀)
      have hev : h =ᶠ[𝓝 x] (fun v => h (F v)) ∘ fun z => Φ (φ z) := by
        filter_upwards [φ.open_source.mem_nhds hxs,
          (φ.continuousAt hxs).preimage_mem_nhds (Φ.open_source.mem_nhds hφx)] with z hz hz'
        change h z = h (φ.symm (Φ.symm (Φ (φ z))))
        rw [Φ.left_inv hz', φ.left_inv hz]
      rw [hev.mfderiv_eq, mfderiv_comp x ((hGx.symm ▸ hu).mdifferentiableAt (by simp))
        (hG.mdifferentiableAt (by simp)), hGx, mfderiv_eq_fderiv, h0]
      exact ContinuousLinearMap.zero_comp _
    obtain ⟨v₁, hv₁W, hv₁⟩ : ∃ v ∈ W, h (F v) < ε := by
      by_contra! hge
      exact hd (IsLocalMin.fderiv_eq_zero (eventually_of_mem (hWo.mem_nhds hu₀W)
        fun v hv => hu₁.trans_le (hge v hv)))
    have hv₁1 : 1 < ‖v₁‖ := by
      rcases lt_trichotomy ‖v₁‖ 1 with h1 | h1 | h1
      · exact absurd (hinner v₁ hv₁W.1 h1) (not_lt.2 hv₁.le)
      · exact absurd (hone v₁ hv₁W.1 h1) hv₁.ne
      · exact h1
    have hQlt : Q ⊆ O ∩ {v | h (F v) < ε} := by
      have hcO : ContinuousOn (fun v => h (F v)) O :=
        hc.comp_continuousOn (hFc.mono inter_subset_left)
      refine hQc.subset_left_of_subset_union (hcO.isOpen_inter_preimage hO isOpen_Iio)
        (hcO.isOpen_inter_preimage hO (isOpen_Ioi (a := ε)))
        (disjoint_left.2 fun v h1 h2 => ?_)
        (fun v hv => ?_) ⟨v₁, hWQ v₁ hv₁W hv₁1, hv₁W.1, hv₁⟩
      · exact lt_asymm (show h (F v) < ε from h1.2) h2.2
      · rcases lt_trichotomy (h (F v)) ε with h1 | h1 | h1
        · exact Or.inl ⟨hQO hv, h1⟩
        · exact absurd (hzero v (hQO hv) h1) (hQnorm v hv).ne'
        · exact Or.inr ⟨hQO hv, h1⟩
    exact fun v hv h1 => (hQlt (hWQ v hv h1)).2
  have hSW : sphere (0 : E3) 1 ⊆ W := fun v hv => ⟨hSO hv, self_subset_thickening hη _ hv⟩
  -- band and ball fill the side
  have hC : φ '' {x | 0 ≤ h x ∧ h x < ε} ⊆ φ '' L := image_mono fun x hx => ⟨hx.1, hx.2.le⟩
  have hLB : φ '' L ⊆ φ '' {x | 0 ≤ h x ∧ h x < ε} ∪ B := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.2.lt_or_eq with hlt | he
    · exact Or.inl ⟨x, ⟨hx.1, hlt⟩, rfl⟩
    · exact Or.inr (hBsplit.superset (Or.inr ⟨x, he, rfl⟩))
  refine ⟨(union_subset (hC.trans hL'K) fun y hy => (show 0 < h' y from hin hy).le).antisymm
    fun y₀ hy₀ => ?_, disjoint_left.2 ?_, ?_⟩
  · set V := φ '' (φ.source ∩ {x | h x < ε}) ∪ B₀ ∪ Φ.symm '' W
    have hVo : IsOpen V := ((φ.isOpen_image_source_inter (isOpen_lt hc continuous_const)).union
      hB₀o).union (Φ.symm.isOpen_image_of_subset_source hWo (hsrc _))
    have hback : ∀ x ∈ φ.source, h x < ε → 0 ≤ h' (φ x) →
        φ x ∈ φ '' {x | 0 ≤ h x ∧ h x < ε} := fun x hx hlt hge => by
      refine ⟨x, ⟨?_, hlt⟩, rfl⟩
      rcases hge.lt_or_eq with hp | hz
      · exact ((hφ.pos_iff x hx).1 hp).le
      · exact ((hφ.eq_zero_iff hx).1 hz.symm).ge
    have hVK : ∀ y ∈ V, 0 ≤ h' y → y ∈ φ '' {x | 0 ≤ h x ∧ h x < ε} ∪ B := by
      rintro y ((⟨x, ⟨hx, hlt⟩, rfl⟩ | hy) | ⟨v, hv, rfl⟩) hge
      · exact Or.inl (hback x hx hlt hge)
      · exact Or.inr (hB₀B hy)
      · rcases le_or_gt ‖v‖ 1 with h1 | h1
        · exact Or.inr (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h1))
        · have := hback (F v) (φ.map_target hv.1.1) (houter v hv h1)
            (by rwa [φ.right_inv hv.1.1])
          exact Or.inl (by rwa [φ.right_inv hv.1.1] at this)
    have hCV : φ '' {x | 0 ≤ h x ∧ h x < ε} ∪ B ⊆ V := by
      refine union_subset (fun y hy => ?_) ?_
      · obtain ⟨x, hx, rfl⟩ := hy
        exact Or.inl (Or.inl ⟨x, ⟨hband ⟨hx.1, hx.2.le⟩, hx.2⟩, rfl⟩)
      · rintro y hy
        rcases hBsplit.subset hy with hy | hy
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (image_mono hSW (hZ.subset hy))
    have hclosed : IsClosed (φ '' L ∪ B) := hL'.isClosed.union hBc.isClosed
    have hsub : φ '' L ∪ B ⊆ φ '' {x | 0 ≤ h x ∧ h x < ε} ∪ B :=
      union_subset hLB subset_union_right
    by_contra hn
    obtain ⟨y, hy, hyV, hyC⟩ := hh'.isConnected.isPreconnected V (φ '' L ∪ B)ᶜ hVo
      hclosed.isOpen_compl
      (fun y hy => (em (y ∈ φ '' L ∪ B)).imp (fun hyC => hCV (hsub hyC)) id)
      (by
        obtain ⟨x, hx⟩ := hh.isConnected_zeros.nonempty
        have hxL : x ∈ L := ⟨(show h x = 0 from hx).ge, (show h x = 0 from hx).trans_le hε.le⟩
        exact ⟨φ x, hL'K (mem_image_of_mem _ hxL), hCV (hLB (mem_image_of_mem _ hxL))⟩)
      ⟨y₀, hy₀, fun hc' => hn (hsub hc')⟩
    exact hyC ((union_subset_union_left B hC) (hVK y hyV hy))
  · rintro _ ⟨x, hx, rfl⟩ hy
    rcases hBsplit.subset hy with hy | ⟨w, hw, hwx⟩
    · exact disjoint_left.1 hB₀L hy ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩
    · rw [φ.injOn (hband ⟨hw.symm ▸ hε.le, le_of_eq hw⟩) (hband ⟨hx.1, hx.2.le⟩) hwx] at hw
      exact hx.2.ne hw
  · filter_upwards [hWo.mem_nhdsSet.2 hSW] with v hv
    refine ⟨hv.1.1, fun h1 => hinner v hv.1 h1, fun hlt => ?_⟩
    rcases lt_trichotomy ‖v‖ 1 with h1 | h1 | h1
    · exact h1
    · exact absurd hlt (hone v hv.1 h1).le.not_gt
    · exact absurd hlt (houter v hv h1).le.not_gt

variable [IsManifold (𝓡 3) ∞ N'] [T2Space N']

/-- A germ along the sphere level of a side in which spheres bound balls extends to a
diffeomorphism of the sides. -/
theorem exists_extension_ball {h : N → ℝ} {h' : N' → ℝ} (hh : IsRegularSide h)
    (hh' : IsRegularSide h')
    (hS : Nonempty ({x | h x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hb : SpheresBoundBalls {x | 0 < h x}) (hb' : SpheresBoundBalls {x | 0 < h' x})
    {φ : OpenPartialHomeomorph N N'} (hφ : IsSideGerm h h' φ) :
    ∃ Ψ : OpenPartialHomeomorph N N', ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target ∧ {x | 0 ≤ h x} ⊆ Ψ.source ∧
      Ψ '' {x | 0 ≤ h x} = {y | 0 ≤ h' y} ∧ ∀ᶠ x in 𝓝ˢ {x | h x = 0}, Ψ x = φ x := by
  classical
  have hc := hh.contMDiff.continuous
  obtain ⟨ε, hε, hband, hreg, ⟨eS⟩, hconn, hcl⟩ := exists_band hh φ.open_source hφ.subset_source
  obtain ⟨eS'⟩ := hS
  have hlev : {x | h x = ε} ⊆ φ.source := fun x hx => hband ⟨hx.symm ▸ hε.le, le_of_eq hx⟩
  -- the two balls
  obtain ⟨Φ, hΦ, hΦi, htgt, hZ, hin⟩ : BoundsSmoothBallIn {x | 0 < h x} {x | h x = ε} := by
    have := hb univ (fun x => h x - ε) isOpen_univ
      (hh.contMDiff.sub contMDiff_const).contMDiffOn (fun x _ hx => ?_)
      (fun x hx => ?_) ?_
    · simpa [sub_eq_zero] using this
    · have hxε : h x = ε := sub_eq_zero.1 hx
      have := ((hh.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const (I := 𝓡 3) (c := ε) (x := x))).mfderiv
      rw [show (fun x => h x - ε) = h - fun _ => ε from rfl, this]
      exact fun h0 => hreg x hxε (sub_eq_zero.1 h0)
    · change 0 < h x
      rw [sub_eq_zero.1 hx.2]
      exact hε
    · exact ⟨((Homeomorph.setCongr (by simp [sub_eq_zero])).trans eS).trans eS'⟩
  obtain ⟨Φ', hΦ', hΦ'i, htgt', hZ', hin'⟩ :
      BoundsSmoothBallIn {y | 0 < h' y} (φ '' {x | h x = ε}) := by
    have hset : {y | y ∈ φ.target ∧ h (φ.symm y) - ε = 0} = φ '' {x | h x = ε} := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        exact ⟨φ.symm y, sub_eq_zero.1 hy', φ.right_inv hy⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨φ.map_source (hlev hx), ?_⟩
        rw [φ.left_inv (hlev hx), sub_eq_zero]
        exact hx
    rw [← hset]
    refine hb' φ.target (fun y => h (φ.symm y) - ε) φ.open_target
      ((hh.contMDiff.comp_contMDiffOn hφ.contMDiffOn_symm).sub contMDiffOn_const)
      (fun y hy hy0 h0 => ?_) ?_ ?_
    · set x := φ.symm y
      have hx : x ∈ φ.source := φ.map_target hy
      refine hreg x (sub_eq_zero.1 hy0) ?_
      have hev : h =ᶠ[𝓝 x] fun z => (fun y => h (φ.symm y) - ε) (φ z) + ε := by
        filter_upwards [φ.open_source.mem_nhds hx] with z hz
        show h z = h (φ.symm (φ z)) - ε + ε
        rw [φ.left_inv hz, sub_add_cancel]
      have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => h (φ.symm y) - ε) (φ x) := by
        rw [φ.right_inv hy]
        exact ((hh.contMDiff.comp_contMDiffOn hφ.contMDiffOn_symm).sub contMDiffOn_const
          |>.contMDiffAt (φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
      have hf0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => h (φ.symm y) - ε) (φ x) = 0 := by
        rw [φ.right_inv hy]; exact h0
      have := ((hf.hasMFDerivAt.comp x ((hφ.contMDiffOn.contMDiffAt
        (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt).add
        (hasMFDerivAt_const (I := 𝓡 3) (c := ε) (x := x))).mfderiv
      rw [hev.mfderiv_eq]
      refine this.trans ?_
      rw [hf0]
      exact (add_zero _).trans (ContinuousLinearMap.zero_comp _)
    · rintro y ⟨hy, hy0⟩
      have := (hφ.pos_iff _ (φ.map_target hy)).2
        (show 0 < h (φ.symm y) by rw [sub_eq_zero.1 hy0]; exact hε)
      rwa [φ.right_inv hy] at this
    · rw [hset]
      have hcomp : IsCompact {x | h x = ε} := hh.isCompact.of_isClosed_subset
        (isClosed_eq hc continuous_const) fun x (hx : h x = ε) =>
          show 0 ≤ h x by rw [hx]; exact hε.le
      have : CompactSpace {x | h x = ε} := isCompact_iff_compactSpace.1 hcomp
      let eZ : {x | h x = ε} ≃ₜ φ '' {x | h x = ε} :=
        (show Continuous (Equiv.Set.imageOfInjOn φ _ (φ.injOn.mono hlev)) from
          Continuous.subtype_mk (φ.continuousOn.comp_continuous continuous_subtype_val
            fun x => hlev x.2) _).homeoOfEquivCompactToT2
      exact ⟨(eZ.symm.trans eS).trans eS'⟩
  -- both sides are band and ball
  have hrefl : IsSideGerm h h (OpenPartialHomeomorph.refl N) :=
    { contMDiffOn := contMDiff_id.contMDiffOn
      contMDiffOn_symm := contMDiff_id.contMDiffOn
      subset_source := subset_univ _
      image_eq := image_id _
      pos_iff := fun _ _ => Iff.rfl }
  obtain ⟨hK, hdisj, hsh⟩ := band_union_ball hh hh hrefl hε (subset_univ _) hreg hconn hcl hΦ hΦi
    htgt (by rw [← hZ]; exact image_id _) hin
  obtain ⟨hK', hdisj', hsh'⟩ := band_union_ball hh hh' hφ hε hband hreg hconn hcl hΦ' hΦ'i
    htgt' hZ' hin'
  simp only [OpenPartialHomeomorph.refl_apply, image_id', OpenPartialHomeomorph.refl_symm, id]
    at hK hdisj hsh
  have hΦc : Continuous Φ.symm := continuousOn_univ.1 (htgt ▸ Φ.symm.continuousOn)
  have hBsrc : Φ.symm '' closedBall 0 1 ⊆ Φ.source := by
    rintro _ ⟨v, -, rfl⟩; exact Φ.map_target (htgt ▸ mem_univ v)
  have hΦ'm : ∀ v, Φ'.symm v ∈ Φ'.source := fun v => Φ'.map_target (htgt' ▸ mem_univ v)
  -- the germ in the balls
  set g : E3 → E3 := fun v => Φ' (φ (Φ.symm v))
  set V := Φ.symm ⁻¹' (φ.source ∩ φ ⁻¹' Φ'.source)
  have hV : IsOpen V := (φ.isOpen_inter_preimage Φ'.open_source).preimage hΦc
  have hmemZ : ∀ v ∈ sphere (0 : E3) 1, h (Φ.symm v) = ε := fun v hv =>
    hZ.superset (mem_image_of_mem _ hv)
  have hKV : sphere (0 : E3) 1 ⊆ V := fun v hv => by
    refine ⟨hlev (hmemZ v hv), ?_⟩
    obtain ⟨w, -, hw⟩ := hZ'.subset (mem_image_of_mem φ (hmemZ v hv))
    change φ (Φ.symm v) ∈ Φ'.source
    exact hw ▸ hΦ'm w
  have hgd : ∀ v ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g v := fun v hv =>
    ((isLocalDiffeomorphAt_of_contMDiffOn (φ := Φ.symm) hΦi hΦ
      (show v ∈ Φ.target from htgt ▸ mem_univ v)).comp
      (g := φ) (hg := isLocalDiffeomorphAt_of_contMDiffOn hφ.contMDiffOn hφ.contMDiffOn_symm
        hv.1)).comp (g := Φ') (hg := isLocalDiffeomorphAt_of_contMDiffOn hΦ' hΦ'i hv.2)
  have hgS : g '' sphere 0 1 = sphere 0 1 := by
    change (fun v => Φ' (φ (Φ.symm v))) '' sphere 0 1 = _
    rw [← image_image Φ' (fun v => φ (Φ.symm v)), ← image_image φ Φ.symm, ← hZ, hZ']
    exact Φ'.image_symm_image_of_subset_target (htgt'.symm ▸ subset_univ _)
  have hginj : InjOn g (sphere 0 1) := fun a ha b hb hab =>
    injOn_univ.1 (htgt ▸ Φ.symm.injOn) (φ.injOn (hKV ha).1 (hKV hb).1
      (Φ'.injOn (hKV ha).2 (hKV hb).2 hab))
  have hgB : ∀ᶠ v in 𝓝ˢ (sphere (0 : E3) 1), ‖v‖ < 1 → ‖g v‖ < 1 := by
    rw [eventually_nhdsSet_iff_forall] at hsh ⊢
    intro v₀ hv₀
    have hgv₀ : g v₀ ∈ sphere (0 : E3) 1 := hgS.subset (mem_image_of_mem g hv₀)
    filter_upwards [hsh v₀ hv₀, hV.mem_nhds (hKV hv₀),
      (hgd v₀ (hKV hv₀)).contMDiffAt.continuousAt.eventually
        (eventually_nhdsSet_iff_forall.1 hsh' _ hgv₀)] with v h1 hvV h2 hlt
    rw [h2.2]
    change ε < h (φ.symm (Φ'.symm (Φ' (φ (Φ.symm v)))))
    rw [Φ'.left_inv hvV.2, φ.left_inv hvV.1]
    exact h1.2.1 hlt
  obtain ⟨G, hG⟩ := exists_diffeomorph_eventuallyEq_nhdsSet_sphere hV hKV hgd hginj hgS hgB
  have hGS : G '' sphere 0 1 = sphere 0 1 :=
    (image_congr fun v hv => hG.self_of_nhdsSet v hv).trans hgS
  have hGball : G '' ball 0 1 = ball 0 1 :=
    image_ball_eq_of_image_sphere_eq G.toHomeomorph.isOpenEmbedding hGS
  have hGB : G '' closedBall 0 1 = closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, hGball, hGS]
  -- the glued map
  set f : N → N' := fun x => if h x < ε then φ x else Φ'.symm (G (Φ x)) with hfdef
  set U₁ := φ.source ∩ {x | h x < ε}
  set U₂ := Φ.source ∩ {x | ε < h x}
  obtain ⟨W, hW, hSW, hWG⟩ : ∃ W, IsOpen W ∧ sphere (0 : E3) 1 ⊆ W ∧ ∀ v ∈ W, G v = g v := by
    obtain ⟨W, hW, hSW, hWG⟩ := eventually_nhdsSet_iff_exists.1 hG
    exact ⟨W, hW, hSW, hWG⟩
  set U₃ := Φ.source ∩ Φ ⁻¹' (W ∩ V)
  have hU₃ : IsOpen U₃ := Φ.isOpen_inter_preimage (hW.inter hV)
  have hfU₁ : EqOn f φ U₁ := fun x hx => if_pos hx.2
  have hfU₂ : EqOn f (fun x => Φ'.symm (G (Φ x))) U₂ := fun x hx => if_neg (lt_asymm hx.2)
  have hU₃s : U₃ ⊆ φ.source := fun x hx => by
    have : Φ.symm (Φ x) ∈ φ.source := hx.2.2.1
    rwa [Φ.left_inv hx.1] at this
  have hfU₃ : EqOn f φ U₃ := fun x hx => by
    by_cases hlt : h x < ε
    · exact if_pos hlt
    · have h2 : φ (Φ.symm (Φ x)) ∈ Φ'.source := hx.2.2.2
      change f x = φ x
      rw [hfdef]; simp only [if_neg hlt]
      rw [hWG _ hx.2.1]
      change Φ'.symm (Φ' (φ (Φ.symm (Φ x)))) = φ x
      rw [Φ'.left_inv h2, Φ.left_inv hx.1]
  have hU₁o : IsOpen U₁ := φ.open_source.inter (isOpen_lt hc continuous_const)
  have hU₂o : IsOpen U₂ := Φ.open_source.inter (isOpen_lt continuous_const hc)
  set U := U₁ ∪ U₂ ∪ U₃
  have hU : IsOpen U := (hU₁o.union hU₂o).union hU₃
  have hfs₂ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => Φ'.symm (G (Φ x))) U₂ :=
    hΦ'i.comp (G.contMDiff.comp_contMDiffOn (hΦ.mono inter_subset_left))
      fun x _ => htgt' ▸ mem_univ _
  have hfU : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U := by
    rintro x ((hx | hx) | hx)
    · exact (((hφ.contMDiffOn.mono inter_subset_left).congr hfU₁).contMDiffAt
        (hU₁o.mem_nhds hx)).contMDiffWithinAt
    · exact ((hfs₂.congr hfU₂).contMDiffAt (hU₂o.mem_nhds hx)).contMDiffWithinAt
    · exact (((hφ.contMDiffOn.mono hU₃s).congr hfU₃).contMDiffAt
        (hU₃.mem_nhds hx)).contMDiffWithinAt
  have hKU : {x | 0 ≤ h x} ⊆ U := fun x hx => by
    rcases lt_trichotomy (h x) ε with hlt | he | hgt
    · exact Or.inl (Or.inl ⟨hband ⟨hx, hlt.le⟩, hlt⟩)
    · obtain ⟨v, hv, rfl⟩ := hZ.subset he
      refine Or.inr ⟨Φ.map_target (htgt ▸ mem_univ v), ?_⟩
      rw [mem_preimage, Φ.right_inv (htgt ▸ mem_univ v)]
      exact ⟨hSW hv, hKV hv⟩
    · refine Or.inl (Or.inr ⟨hBsrc ?_, hgt⟩)
      rcases hK.superset hx with hxT | hxB
      · exact absurd hxT.2 (lt_asymm hgt)
      · exact hxB
  have hfT : f '' {x | 0 ≤ h x ∧ h x < ε} = φ '' {x | 0 ≤ h x ∧ h x < ε} :=
    image_congr fun x hx => hfU₁ ⟨hband ⟨hx.1, hx.2.le⟩, hx.2⟩
  have hfB : ∀ x ∈ Φ.symm '' closedBall 0 1, f x = Φ'.symm (G (Φ x)) := fun x hx => by
    refine if_neg fun hlt => ?_
    exact disjoint_left.1 hdisj ⟨(show 0 < h x from hin hx).le, hlt⟩ hx
  have hfB' : f '' (Φ.symm '' closedBall 0 1) = Φ'.symm '' closedBall 0 1 := by
    rw [image_congr hfB, ← image_image Φ'.symm (fun x => G (Φ x)), ← image_image G Φ,
      show Φ '' (Φ.symm '' closedBall 0 1) = closedBall 0 1 from
        Φ.image_symm_image_of_subset_target (htgt.symm ▸ subset_univ _), hGB]
  have hfK : f '' {x | 0 ≤ h x} = {y | 0 ≤ h' y} := by
    rw [← hK, image_union, hfT, hfB', hK']
  have hinj : InjOn f {x | 0 ≤ h x} := by
    rw [← hK, injOn_union hdisj]
    refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
    · rw [hfU₁ ⟨hband ⟨ha.1, ha.2.le⟩, ha.2⟩, hfU₁ ⟨hband ⟨hb.1, hb.2.le⟩, hb.2⟩] at hab
      exact φ.injOn (hband ⟨ha.1, ha.2.le⟩) (hband ⟨hb.1, hb.2.le⟩) hab
    · rw [hfB a ha, hfB b hb] at hab
      exact Φ.injOn (hBsrc ha) (hBsrc hb)
        (G.injective (injOn_univ.1 (htgt' ▸ Φ'.symm.injOn) hab))
    · exact disjoint_left.1 hdisj' (hfT.subset (mem_image_of_mem f ha))
        (hab.symm ▸ hfB'.subset (mem_image_of_mem f hb))
  have hLφ : ∀ {A : Set N}, IsOpen A → A ⊆ φ.source → EqOn f φ A → ∀ x ∈ A,
      ∃ L : N' → N, ContMDiffAt (𝓡 3) (𝓡 3) ∞ L (f x) ∧ ∀ᶠ y in 𝓝 x, L (f y) = y :=
    fun hA hAs hfA x hx => by
      refine ⟨φ.symm, ?_, ?_⟩
      · rw [hfA hx]
        exact hφ.contMDiffOn_symm.contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source (hAs hx)))
      · filter_upwards [hA.mem_nhds hx] with y hy
        rw [hfA hy, φ.left_inv (hAs hy)]
  have : Nonempty N := ⟨hh.isConnected.nonempty.some⟩
  obtain ⟨Ψ, hKΨ, -, hΨf, hΨs, hΨs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓡 3) (J := 𝓡 3) rfl hh.isCompact hU hKU hfU hinj fun x hx => by
      rcases hKU hx with (hx' | hx') | hx'
      · exact hLφ hU₁o inter_subset_left hfU₁ x hx'
      · refine ⟨fun y => Φ.symm (G.symm (Φ' y)), ?_, ?_⟩
        · rw [hfU₂ hx']
          exact (hΦi.contMDiffAt (Φ.open_target.mem_nhds (htgt ▸ mem_univ _))).comp _
            (G.symm.contMDiff.contMDiffAt.comp _
              (hΦ'.contMDiffAt (Φ'.open_source.mem_nhds (hΦ'm _))))
        · filter_upwards [hU₂o.mem_nhds hx'] with y hy
          rw [hfU₂ hy, Φ'.right_inv (htgt' ▸ mem_univ _), G.symm_apply_apply, Φ.left_inv hy.1]
      · exact hLφ hU₃ hU₃s hfU₃ x hx'
  refine ⟨Ψ, hΨs, hΨs', hKΨ, hΨf ▸ hfK, ?_⟩
  rw [hΨf]
  exact eventually_of_mem (hU₁o.mem_nhdsSet.2 fun x (hx : h x = 0) =>
    ⟨hφ.subset_source hx, show h x < ε from hx.symm ▸ hε⟩) hfU₁

end Canon.Chartwise
