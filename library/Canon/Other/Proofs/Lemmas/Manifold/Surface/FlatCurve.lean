import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension

/-!
# Embedded curves in surfaces are locally flat

Near each of its points a periodic simple curve in a surface is, with its own parametrisation, the
real axis in suitable coordinates: a short piece of it is a crosscut of a small round disc of a
chart, which the Jordan–Schoenflies theorem straightens. No tameness of the curve is assumed.

## Main results

* `Canon.exists_flatChart`
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A periodic simple curve in a surface is, near each of its parameters, the real axis with the
same parametrisation in some coordinates. -/
theorem exists_flatChart (hX : HasPlaneCharts X) {γ : ℝ → X} (hγ : Continuous γ)
    (hper : Function.Periodic γ 1) (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) (t₀ : ℝ) :
    ∃ (c : OpenPartialHomeomorph ℂ X) (δ : ℝ), 0 < δ ∧ c.source = ball (t₀ : ℂ) δ ∧
      (∀ t : ℝ, |t - t₀| < δ → c t = γ t) ∧
      ∀ z ∈ ball (t₀ : ℂ) δ, c z ∈ range γ → z.im = 0 := by
  obtain ⟨φ, hφ⟩ := hX (γ t₀)
  obtain ⟨η₀, hη₀, hsrc⟩ := nhds_basis_closedBall.mem_iff.1
    (hγ.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφ))
  -- a short piece of the curve, read in the chart
  set η := min η₀ (1 / 4)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hI : ∀ t ∈ Icc (t₀ - η) (t₀ + η), γ t ∈ φ.source := fun t ht ↦ hsrc (by
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [ht.1, min_le_left η₀ (1 / 4 : ℝ)],
      by linarith [ht.2, min_le_left η₀ (1 / 4 : ℝ)]⟩)
  set e₀ : ℝ → ℂ := fun t ↦ φ (γ t)
  have he₀ : ContinuousOn e₀ (Icc (t₀ - η) (t₀ + η)) :=
    φ.continuousOn.comp hγ.continuousOn hI
  have heq : ∀ s t : ℝ, |s - t| < 1 → γ s = γ t → s = t := fun s t hst h ↦ by
    obtain ⟨n, rfl⟩ := hinj s t h
    obtain rfl : n = 0 := by
      rw [sub_add_cancel_left, abs_neg, ← Int.cast_abs] at hst
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hst)
    simp
  have hinjI : InjOn e₀ (Icc (t₀ - η) (t₀ + η)) := fun s hs t ht h ↦
    heq s t (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)
      (φ.injOn (hI s hs) (hI t ht) h)
  set p := e₀ t₀
  have h0 : t₀ ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  obtain ⟨r₀, hr₀, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hφ))
  have hfar : ∀ t ∈ Icc (t₀ - η) (t₀ + η), t ≠ t₀ → 0 < dist (e₀ t) p := fun t ht hne ↦
    dist_pos.2 fun h ↦ hne (hinjI ht h0 h)
  obtain ⟨r, hr, hrlt⟩ := exists_between
    (lt_min hr₀ (lt_min (hfar (t₀ - η) ⟨le_rfl, by linarith⟩ (by linarith))
      (hfar (t₀ + η) ⟨by linarith, le_rfl⟩ (by linarith))))
  obtain ⟨hrr₀, hrl, hrr⟩ := lt_min_iff.1 hrlt |>.imp_right lt_min_iff.1
  have hd : ContinuousOn (fun t ↦ dist (e₀ t) p) (Icc (t₀ - η) (t₀ + η)) :=
    (continuous_id.dist continuous_const).comp_continuousOn he₀
  -- the first exits from the disc on the two sides
  obtain ⟨a, ⟨ha, har : r ≤ dist (e₀ a) p⟩, hamax⟩ := (isCompact_Icc.of_isClosed_subset
    ((hd.mono (Icc_subset_Icc le_rfl (le_add_of_nonneg_right hη.le))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left :
      IsCompact (Icc (t₀ - η) t₀ ∩ (fun t ↦ dist (e₀ t) p) ⁻¹' Ici r)).exists_isGreatest
    ⟨t₀ - η, ⟨le_rfl, by linarith⟩, hrl.le⟩
  obtain ⟨b, ⟨hb, hbr : r ≤ dist (e₀ b) p⟩, hbmin⟩ := (isCompact_Icc.of_isClosed_subset
    ((hd.mono (Icc_subset_Icc (sub_le_self _ hη.le) le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left :
      IsCompact (Icc t₀ (t₀ + η) ∩ (fun t ↦ dist (e₀ t) p) ⁻¹' Ici r)).exists_isLeast
    ⟨t₀ + η, ⟨by linarith, le_rfl⟩, hrr.le⟩
  have hne : ∀ t, r ≤ dist (e₀ t) p → t ≠ t₀ := by
    rintro t ht rfl
    simp [p] at ht
    linarith
  have hat : a < t₀ := ha.2.lt_of_ne (hne a har)
  have hbt : t₀ < b := hb.1.lt_of_ne (hne b hbr).symm
  have hab : Icc a b ⊆ Icc (t₀ - η) (t₀ + η) := Icc_subset_Icc ha.1 hb.2
  have hin : ∀ t ∈ Ioo a b, dist (e₀ t) p < r := fun t ht ↦ not_le.1 fun h ↦ by
    rcases le_total t t₀ with h' | h'
    · exact (hamax ⟨⟨ha.1.trans ht.1.le, h'⟩, h⟩).not_gt ht.1
    · exact (hbmin ⟨⟨h', ht.2.le.trans hb.2⟩, h⟩).not_gt ht.2
  have hclos : ∀ t ∈ Icc a b, dist (e₀ t) p ≤ r := fun t ht ↦
    le_on_closure (s := Ioo a b) (g := fun _ ↦ r) (fun x hx ↦ (hin x hx).le)
      (by rw [closure_Ioo (hat.trans hbt).ne]; exact hd.mono hab) continuousOn_const
      (by rwa [closure_Ioo (hat.trans hbt).ne])
  set at' : ℝ → ℝ := fun s ↦ a + s * (b - a)
  have hpos : 0 < b - a := by linarith
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, at' s ∈ Icc a b := fun s hs ↦
    ⟨le_add_of_nonneg_right (mul_nonneg hs.1 hpos.le), by
      simp only [at']; nlinarith [hs.2]⟩
  set e : ℝ → ℂ := fun s ↦ (r⁻¹ : ℝ) • (e₀ (at' s) - p)
  have hnorm : ∀ s, ‖e s‖ = r⁻¹ * dist (e₀ (at' s)) p := fun s ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le, dist_eq_norm]
  have he : IsCrosscut e :=
    { continuousOn := by
        simp only [e]
        exact ((he₀.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ hab (hmem s hs)).sub continuousOn_const).fun_const_smul r⁻¹
      injOn := fun s hs t ht h ↦ by
        have := hinjI (hab (hmem s hs)) (hab (hmem t ht))
          (sub_left_inj.1 (smul_right_injective ℂ (inv_ne_zero hr.ne') h))
        exact mul_right_cancel₀ hpos.ne' (add_left_cancel this)
      norm_zero := by
        rw [hnorm, show at' 0 = a by simp [at'],
          le_antisymm (hclos a ⟨le_rfl, by linarith⟩) har, inv_mul_cancel₀ hr.ne']
      norm_one := by
        rw [hnorm, show at' 1 = b by simp [at'],
          le_antisymm (hclos b ⟨by linarith, le_rfl⟩) hbr, inv_mul_cancel₀ hr.ne']
      norm_lt := fun s hs ↦ by
        rw [hnorm, inv_mul_lt_iff₀ hr, mul_one]
        exact hin _ ⟨lt_add_of_pos_right a (mul_pos hs.1 hpos), by
          simp only [at']; nlinarith [hs.2]⟩ }
  obtain ⟨G, hGc, hGi, hGim, -, hGe⟩ := he.exists_straighten
  -- the coordinates
  let L : ℂ → ℂ := fun z ↦ e 0 + (z - a) / (b - a) * (e 1 - e 0)
  let c : ℂ → X := fun z ↦ φ.symm (p + r • G (L z))
  have hLi : Function.Injective L := fun z w h ↦ by
    have hba : ((b : ℂ) - a) ≠ 0 := by exact_mod_cast hpos.ne'
    simpa [L, hba, sub_ne_zero.2 he.ne.symm] using h
  have hGb : ∀ z, ‖L z‖ < 1 → p + r • G (L z) ∈ φ.target := fun z hz ↦ hball (by
    have := hGim.subset (mem_image_of_mem G (mem_closedBall_zero_iff.2 hz.le))
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 this)).trans hrr₀.le)
  have hU : IsOpen {z | ‖L z‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have hcc : ContinuousOn c {z | ‖L z‖ < 1} :=
    φ.continuousOn_symm.comp (continuousOn_const.add (((hGc.comp (Continuous.continuousOn
      (by fun_prop)) fun z hz ↦ mem_closedBall_zero_iff.2 (le_of_lt hz))).const_smul r)) hGb
  have hci : InjOn c {z | ‖L z‖ < 1} := fun z hz w hw h ↦ by
    have := φ.symm.injOn (hGb z hz) (hGb w hw) h
    exact hLi (hGi (mem_closedBall_zero_iff.2 (le_of_lt hz))
      (mem_closedBall_zero_iff.2 (le_of_lt hw))
      (smul_right_injective ℂ hr.ne' (add_left_cancel this)))
  have hct : ∀ t ∈ Ioo a b, c t = γ t ∧ ‖L t‖ < 1 := fun t ht ↦ by
    set s := (t - a) / (b - a) with hs'
    have hs : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [ht.1]) hpos, (div_lt_one hpos).2 (by linarith [ht.2])⟩
    have hLt : L t = (1 - s) • e 0 + s • e 1 := by
      simp only [L, hs', Complex.real_smul]
      push_cast
      ring
    have hat' : at' s = t := by simp [at', hs', hpos.ne']
    refine ⟨?_, hLt ▸ norm_combo_lt_one he.norm_zero he.norm_one he.ne hs⟩
    simp only [c, hLt, hGe s (Ioo_subset_Icc_self hs)]
    simp only [e, hat', smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    exact φ.left_inv (hI t (hab (Ioo_subset_Icc_self ht)))
  -- the rest of the curve is kept away
  have hrest : γ t₀ ∉ γ '' Icc b (a + 1) := by
    rintro ⟨t, ht, h⟩
    have := heq t t₀ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) h
    linarith [ht.1]
  have hopen : IsOpen ({z | ‖L z‖ < 1} ∩ c ⁻¹' (γ '' Icc b (a + 1))ᶜ) :=
    hcc.isOpen_inter_preimage hU ((isCompact_Icc.image hγ).isClosed.isOpen_compl)
  obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.isOpen_iff.1 hopen t₀
    ⟨(hct t₀ ⟨hat, hbt⟩).2, by rwa [mem_preimage, mem_compl_iff, (hct t₀ ⟨hat, hbt⟩).1]⟩
  set δ := min δ₀ (min (t₀ - a) (b - t₀))
  have hcU : ball (t₀ : ℂ) δ ⊆ {z | ‖L z‖ < 1} := fun z hz ↦
    (hsub (ball_subset_ball (min_le_left _ _) hz)).1
  have hbi : InjOn c (ball (t₀ : ℂ) δ) := hci.mono hcU
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hbi.toPartialEquiv c _)
    (hcc.mono hcU) (fun S hS ↦ ?_) isOpen_ball, δ,
    lt_min hδ₀ (lt_min (by linarith) (by linarith)), rfl, fun t ht ↦ (hct t ?_).1, ?_⟩
  · have hS' : IsOpen (Subtype.val '' S) := isOpen_ball.isOpenMap_subtype_val S hS
    have hSU : Subtype.val '' S ⊆ {z | ‖L z‖ < 1} := by
      rintro _ ⟨z, -, rfl⟩
      exact hcU z.2
    refine (congrArg IsOpen (image_image c Subtype.val S).symm).mpr ?_
    exact isOpen_image_of_planeCharts hasPlaneCharts_plane hX hS' (hcc.mono hSU) (hci.mono hSU)
  · obtain ⟨-, h1, h2⟩ := lt_min_iff.1 ht |>.imp_right lt_min_iff.1
    exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h2).2]⟩
  rintro z hz ⟨t, (ht : γ t = c z)⟩
  obtain ⟨hzU, hzR⟩ := hsub (ball_subset_ball (min_le_left _ _) hz)
  have hmod : γ (a + Int.fract (t - a)) = γ t := by
    rw [show a + Int.fract (t - a) = t - ⌊t - a⌋ by rw [Int.fract]; ring]
    simpa using hper.sub_int_mul_eq ⌊t - a⌋
  set t' := a + Int.fract (t - a)
  have h1 : a ≤ t' := le_add_of_nonneg_right (Int.fract_nonneg _)
  have h2 : t' < a + 1 := by simp [t', Int.fract_lt_one]
  have htR : t' ∉ Icc b (a + 1) := fun h ↦ hzR ⟨t', h, hmod.trans ht⟩
  have hta : t' ≠ a := fun h ↦ hzR ⟨a + 1, ⟨by linarith [ha.1, hb.2], le_rfl⟩,
    by rw [hper, ← h, hmod, ht]⟩
  have ht' : t' ∈ Ioo a b := ⟨h1.lt_of_ne hta.symm, not_le.1 fun h ↦ htR ⟨h, h2.le⟩⟩
  rw [hci hzU (hct t' ht').2 (by rw [(hct t' ht').1, hmod, ht])]
  exact Complex.ofReal_im t'

end Canon
