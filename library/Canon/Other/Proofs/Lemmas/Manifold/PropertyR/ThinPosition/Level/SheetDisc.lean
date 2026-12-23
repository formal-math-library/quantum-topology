import Canon.Other.Proofs.Lemmas.Analysis.RegularArc
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SphereTurn
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.RimArc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.ThickDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Blowup
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SideDisc
import Canon.Other.Proofs.Lemmas.Topology.LocallyInjective
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscImage
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Level discs from the side discs of a sheet

A sheet is an immersed plane domain in the three-sphere whose interior is embedded off the knot and
whose frontier runs along the knot. A side disc of the domain that is below a regular level along
the frontier and in it along the other half of its rim thickens to a low disc in the sheet, and
likewise above. For the blown-up trace of a surgery sphere these are discs in the trace.

## Main results

* `Canon.ThinPosition.exists_levelDisc_of_sheet`
* `Canon.PropertyR.SurgerySphere.Blowup.exists_levelDisc_isLow`,
  `Canon.PropertyR.SurgerySphere.Blowup.exists_levelDisc_isHigh`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.ThinPosition

variable {K : Knot} {r : ℝ}

/-- An immersed plane region in the sphere as a smooth map to `ℝ⁴` with injective derivative. -/
theorem contDiffOn_val_of_immersion {g : ℂ → SphereThree} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g U)
    (hgd : ∀ w ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g w)) :
    ContDiffOn ℝ ∞ (fun w => (g w).1) U ∧
      ∀ w ∈ U, Injective (fderiv ℝ (fun w => (g w).1) w) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (fun w => (g w).1) U :=
    contMDiff_coe_sphere.comp_contMDiffOn hg
  refine ⟨contMDiffOn_iff_contDiffOn.1 hs, fun w hw => ?_⟩
  have h := (((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))
    (m := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
      ((hg.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (fun w => (g w).1) w = _ at h
  rw [h]
  exact (injective_mvfderiv_subtypeVal_sphere (g w)).comp (hgd w hw)

/-- Where an immersed plane region meets the knot along a set without isolated point at a height
at which the knot is transverse to the levels, the height on the region is regular. -/
theorem fderiv_height_ne_zero_of_mapsTo_knot
    (hK : ∀ t, height K t = r → deriv (height K) t ≠ 0) {g : ℂ → SphereThree} {U : Set ℂ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ (fun w => (g w).1) U)
    (hgd : ∀ w ∈ U, Injective (fderiv ℝ (fun w => (g w).1) w)) {s : Set ℂ}
    (hs : MapsTo g s K.1.sphereImage) {x : ℂ} (hx : x ∈ U) (hxs : x ∈ s)
    (hxc : x ∈ closure (s \ {x})) (hxr : (g x).1 3 = r) :
    fderiv ℝ (fun w => (g w).1 3) x ≠ 0 := by
  intro h0
  set G : ℂ → EuclideanSpace ℝ (Fin 4) := fun w => (g w).1
  obtain ⟨t₀, ht₀⟩ : g x ∈ range (sphereCurve K) := (range_sphereCurve K).symm ▸ hs hxs
  -- along the knot the distance is bounded by the difference of heights
  have hc : DifferentiableAt ℝ (fun t => (sphereCurve K t).1) t₀ :=
    ((contDiff_coe_toSphereThree.comp (K.1.smooth _)).differentiable (by simp)) t₀
  have hne : deriv (height K) t₀ ≠ 0 :=
    hK t₀ (show (sphereCurve K t₀).1 3 = r by rw [ht₀, hxr])
  obtain ⟨C, hC⟩ := (hc.hasFDerivAt.isBigO_sub.trans
    (HasFDerivAt.isTheta_sub
      ((contDiff_height K).differentiable (by simp) t₀).hasDerivAt.hasFDerivAt
      (LinearMap.isClosedEmbedding_of_injective
        (f := (ContinuousLinearMap.toSpanSingleton ℝ (deriv (height K) t₀) : ℝ →ₗ[ℝ] ℝ))
        (LinearMap.ker_eq_bot.2 (smul_left_injective ℝ hne))).isInducing).isBigO_symm).bound
  -- near the point the region is on the knot near the parameter
  have hemb := isEmbedding_sphereCurve_lift K
  set lift := (periodic_sphereCurve K).lift
  have hlift : ∀ t : ℝ, lift (t : UnitAddCircle) = sphereCurve K t :=
    (periodic_sphereCurve K).lift_coe
  have hrange : range lift = K.1.sphereImage := by
    rw [← range_sphereCurve K]
    refine subset_antisymm ?_ (range_subset_iff.2 fun t => ⟨(t : UnitAddCircle), hlift t⟩)
    rintro _ ⟨u, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
    exact ⟨t, (hlift t).symm⟩
  have hmem : lift '' ((↑) '' {t : ℝ | ‖(sphereCurve K t).1 - (sphereCurve K t₀).1‖ ≤
      C * ‖height K t - height K t₀‖}) ∈ 𝓝[K.1.sphereImage] g x := by
    rw [← ht₀, ← hlift, ← hrange, ← hemb.map_nhds_eq]
    exact image_mem_map (QuotientAddGroup.isOpenMap_coe.image_mem_nhds hC)
  have hev : ∀ᶠ y in 𝓝[s] x, ‖G y - G x‖ ≤ C * ‖(g y).1 3 - r‖ := by
    have hgc : Tendsto g (𝓝[s] x) (𝓝[K.1.sphereImage] g x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hs⟩
      exact tendsto_subtype_rng.2
        ((hg.continuousOn.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hgc.eventually_mem hmem] with y hy
    obtain ⟨_, ⟨t, ht, rfl⟩, hty⟩ := hy
    rw [hlift] at hty
    have e : height K t₀ = r := show (sphereCurve K t₀).1 3 = r by rw [ht₀, hxr]
    have e' : height K t = (g y).1 3 := show (sphereCurve K t).1 3 = _ by rw [hty]
    simpa only [G, ← hty, ← ht₀, e, e', mem_ofPred_eq] using ht
  -- so the distance to the point is of smaller order than itself
  have hne' : (𝓝[s \ {x}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxc
  have hle : 𝓝[s \ {x}] x ≤ 𝓝 x := nhdsWithin_le_nhds
  have hGd := ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h1 : (fun y => y - x) =O[𝓝[s \ {x}] x] fun y => G y - G x :=
    ((hGd.isTheta_sub ((LinearMap.isClosedEmbedding_of_injective
      (f := (fderiv ℝ G x : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
      (LinearMap.ker_eq_bot.2 (hgd x hx))).isInducing)).isBigO_symm).mono hle
  have h2 : (fun y => G y - G x) =O[𝓝[s \ {x}] x] fun y => (g y).1 3 - r :=
    Asymptotics.IsBigO.of_bound C (hev.filter_mono (nhdsWithin_mono x fun _ h => h.1))
  have h3 : (fun y => (g y).1 3 - r) =o[𝓝[s \ {x}] x] fun y => y - x := by
    have hd : DifferentiableAt ℝ (fun w => (g w).1 3) x :=
      (EuclideanSpace.proj (3 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt.comp x hGd.differentiableAt
    simpa [h0, hxr] using hd.hasFDerivAt.isLittleO.mono hle
  obtain ⟨y, hy, hyx⟩ := (((h1.trans h2).trans_isLittleO h3).bound
    (show (0 : ℝ) < 1 / 2 by norm_num) |>.and self_mem_nhdsWithin).exists
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx.2)
  linarith

/-- The lower half of the rim of a low disc of a sheet goes injectively to the knot: it cannot
go round the knot, as the knot would keep to one side of a regular level at which it has a point. -/
theorem injOn_comp_lowerRim (hK : ∀ t, height K t = r → deriv (height K) t ≠ 0) {σ : ℝ}
    (hσ : σ ≠ 0) {Ω : Set ℂ} (hΩ : IsClosed Ω) {g : ℂ → SphereThree}
    (himm : ∃ U, IsOpen U ∧ Ω ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g U ∧
      ∀ w ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g w))
    (hfr : MapsTo g (frontier Ω) K.1.sphereImage) {P : ℂ → ℂ}
    (hP : IsLowDisc Ω (fun z => σ * ((g z).1 3 - r)) P) :
    InjOn (g ∘ lowerRim P) (Icc 0 1) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨U, hU, hΩU, hg, hgd⟩ := himm
  set l := lowerRim P
  have hlU : ∀ s ∈ Icc (0 : ℝ) 1, l s ∈ U := fun s hs => hΩU (hΩ.frontier_subset (hP.lower s hs))
  have hper := periodic_sphereCurve K
  have hemb := isEmbedding_sphereCurve_lift K
  have hex : ∀ s : unitInterval, ∃ u : UnitAddCircle, hper.lift u = g (l s) := fun s => by
    obtain ⟨t, ht⟩ := (range_sphereCurve K).symm ▸ hfr (hP.lower s s.2)
    exact ⟨t, (hper.lift_coe t).trans ht⟩
  choose u hu using hex
  have hgl : ContinuousOn (g ∘ l) (Icc 0 1) :=
    hg.continuousOn.comp hP.continuousOn_lowerRim hlU
  have huc : Continuous u := hemb.continuous_iff.2
    ((continuousOn_iff_continuous_domRestrict.1 hgl).congr fun s => (hu s).symm)
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (u 0)
  obtain ⟨Γ, hΓ, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts ⟨u, huc⟩ t₀
    ht₀.symm
  -- the parameters of the knot along the half rim
  set γ : ℝ → ℝ := IccExtend zero_le_one Γ
  have hγc : ContinuousOn γ (Icc 0 1) := Γ.continuous.Icc_extend'.continuousOn
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, sphereCurve K (γ s) = g (l s) := fun s hs => by
    rw [show γ s = Γ ⟨s, hs⟩ from IccExtend_of_mem _ _ hs, ← hper.lift_coe,
      show ((Γ ⟨s, hs⟩ : ℝ) : UnitAddCircle) = u ⟨s, hs⟩ from congrFun hΓ _, hu]
  have hγi : InjOn γ (Icc 0 1) := by
    refine injOn_of_locallyInjOn_real hγc fun s hs => ?_
    obtain ⟨V, hV, hVi⟩ := exists_injOn_nhds_of_injective_mfderiv
      ((hg.contMDiffAt (hU.mem_nhds (hlU s hs))).of_le (by simp)) (hgd _ (hlU s hs))
    obtain ⟨W, hWo, hWs, hW⟩ :=
      mem_nhdsWithin.1 ((hP.continuousOn_lowerRim s hs).preimage_mem_nhdsWithin hV)
    exact ⟨W, hWo.mem_nhds hWs, fun x hx y hy e => hP.injOn_lowerRim hx.1 hy.1
      (hVi (hW ⟨hx.2, hx.1⟩) (hW ⟨hy.2, hy.1⟩) (by rw [← hγ x hx.1, ← hγ y hy.1, e]))⟩
  intro x hx y hy hxy
  by_contra hne
  -- otherwise the half rim runs a whole turn
  have hsame : sphereCurve K (γ x) = sphereCurve K (γ y) := by
    rw [hγ x hx, hγ y hy]
    exact hxy
  have hturn : 1 ≤ |γ x - γ y| :=
    not_lt.1 fun h => hne (hγi hx hy (eq_of_sphereCurve_eq hsame h))
  have hside : ∀ s ∈ Icc (0 : ℝ) 1, σ * (height K (γ s) - r) ≤ 0 := fun s hs => by
    show σ * ((sphereCurve K (γ s)).1 3 - r) ≤ 0
    rw [hγ s hs]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    · have h' : σ * ((g (upperRim P 1)).1 3 - r) = 0 := hP.upper_eq 1 (right_mem_Icc.2 zero_le_one)
      rw [IsSideDisc.upperRim_one] at h'
      exact h'.le
    · have h' : σ * ((g (upperRim P 0)).1 3 - r) = 0 := hP.upper_eq 0 (left_mem_Icc.2 zero_le_one)
      rw [IsSideDisc.upperRim_zero] at h'
      exact h'.le
    · exact (hP.lower_neg s h).le
  have hall : ∀ t, σ * (height K t - r) ≤ 0 := fun t => by
    obtain ⟨t', ht', e⟩ := (periodic_height K).exists_mem_Ico one_pos t (min (γ x) (γ y))
    obtain ⟨s, hs, rfl⟩ : t' ∈ γ '' uIcc x y :=
      intermediate_value_uIcc (hγc.mono (uIcc_subset_Icc hx hy)) ⟨ht'.1, ht'.2.le.trans (by
        linarith [max_sub_min_eq_abs' (γ x) (γ y)])⟩
    rw [e]
    exact hside s (uIcc_subset_Icc hx hy hs)
  -- so the knot touches the level at the start
  have h0 : σ * (height K (γ 0) - r) = 0 := by
    show σ * ((sphereCurve K (γ 0)).1 3 - r) = 0
    rw [hγ 0 (left_mem_Icc.2 zero_le_one), show l 0 = upperRim P 1 from
      (IsSideDisc.upperRim_one P).symm]
    exact hP.upper_eq 1 (right_mem_Icc.2 zero_le_one)
  have hd : deriv (fun t => σ * (height K t - r)) (γ 0) = 0 :=
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => (hall t).trans h0.ge)
  rw [deriv_const_mul_field'] at hd
  simp only [deriv_sub_const, mul_eq_zero, or_iff_right hσ] at hd
  exact hK _ (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ)) hd

/-- A side disc of a sheet on one side of a regular level along the frontier, in it along the
upper half of the rim, gives a level disc in the sheet with the arc of the knot on that side. -/
theorem exists_levelDisc_of_sheet (hK : ∀ t, height K t = r → deriv (height K) t ≠ 0) {σ : ℝ}
    (hσ : σ ≠ 0) {Ω : Set ℂ} (hΩ : IsClosed Ω) {g : ℂ → SphereThree} {T : Set SphereThree}
    (himm : ∃ U, IsOpen U ∧ Ω ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g U ∧
      ∀ w ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g w))
    (hmaps : MapsTo g (interior Ω) T) (hT : Disjoint T K.1.sphereImage)
    (hgi : InjOn g (interior Ω)) (hfr : MapsTo g (frontier Ω) K.1.sphereImage)
    (hreg : ∀ z ∈ interior Ω, (g z).1 3 = r → fderiv ℝ (fun w => (g w).1 3) z ≠ 0) {P : ℂ → ℂ}
    (hP : IsLowDisc Ω (fun z => σ * ((g z).1 3 - r)) P) :
    ∃ D : LevelDisc K r, (∀ z ∈ halfCircle, 0 < z.im → σ * ((D.thick (z, 0)).1 3 - r) < 0) ∧
      D.disc ⊆ g '' (P '' closedBall 0 1) ∧
        D.ends = {g (upperRim P 0), g (upperRim P 1)} := by
  classical
  have hinj := injOn_comp_lowerRim hK hσ hΩ himm hfr hP
  obtain ⟨U, hU, hΩU, hg, hgd⟩ := himm
  obtain ⟨hGs, hGd⟩ := contDiffOn_val_of_immersion hU hg hgd
  have hgc : ContinuousOn g U := hg.continuousOn
  set A : Set ℂ := P '' closedBall 0 1
  have hAc : IsCompact A := (isCompact_closedBall _ _).image_of_continuousOn hP.continuousOn
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, lowerRim P s ∈ frontier Ω ∧ lowerRim P s ∈ A := fun s hs =>
    ⟨hP.lower s hs, mem_image_of_mem P (exp_mem_closedBall _)⟩
  have hcases : ∀ z ∈ A, z ∈ interior Ω ∨ ∃ s ∈ Icc (0 : ℝ) 1, z = lowerRim P s := fun z hz => by
    rcases IsSideDisc.mem_image_cases P hz with ⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩ | h
    exacts [Or.inl (hP.mapsTo hw), Or.inl (hP.upper s hs), Or.inr h]
  have hAΩ : A ⊆ Ω := fun z hz => (hcases z hz).elim (fun h => interior_subset h)
    fun ⟨s, hs, e⟩ => e ▸ hΩ.frontier_subset (hlow s hs).1
  have hlowK : ∀ s ∈ Icc (0 : ℝ) 1, g (lowerRim P s) ∈ K.1.sphereImage := fun s hs =>
    hfr (hlow s hs).1
  have honK : ∀ z ∈ A, g z ∈ K.1.sphereImage → ∃ s ∈ Icc (0 : ℝ) 1, z = lowerRim P s :=
    fun z hz hzK => (hcases z hz).resolve_left fun h => disjoint_left.1 hT (hmaps h) hzK
  have hinjA : InjOn g A := fun z hz w hw h => by
    rcases hcases z hz with hz' | ⟨s, hs, rfl⟩
    · rcases hcases w hw with hw' | ⟨t, ht, rfl⟩
      · exact hgi hz' hw' h
      · exact absurd (h ▸ hlowK t ht) (disjoint_left.1 hT (hmaps hz'))
    · obtain ⟨t, ht, rfl⟩ := honK w hw (h ▸ hlowK s hs)
      exact congrArg (lowerRim P) (hinj hs ht h)
  -- the arc in the level is regular, so it has a smooth parametrisation
  have hupA : ∀ s, upperRim P s ∈ A := fun s => mem_image_of_mem P (exp_mem_closedBall _)
  have hupr : ∀ s ∈ Icc (0 : ℝ) 1, (g (upperRim P s)).1 3 = r := fun s hs =>
    sub_eq_zero.1 ((mul_eq_zero.1 (hP.upper_eq s hs)).resolve_left hσ)
  have hend : ∀ q ∈ Icc (0 : ℝ) 1, (g (lowerRim P q)).1 3 = r →
      fderiv ℝ (fun w => (g w).1 3) (lowerRim P q) ≠ 0 := by
    intro q hq he
    refine fderiv_height_ne_zero_of_mapsTo_knot hK hU hGs hGd (s := lowerRim P '' Icc 0 1)
      (image_subset_iff.2 hlowK) (hΩU (hAΩ (hlow q hq).2)) (mem_image_of_mem _ hq) ?_ he
    have hacc : q ∈ closure (Icc (0 : ℝ) 1 \ {q}) := by
      rw [Set.sdiff_eq, inter_comm]
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hV
      rcases hq.2.lt_or_eq with h | h
      · obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hu h)
        exact ⟨y, hsub ⟨hl.trans hy, hy'.trans_le (min_le_left _ _)⟩, hy.ne',
          hq.1.trans hy.le, (hy'.trans_le (min_le_right _ _)).le⟩
      · obtain ⟨y, hy, hy'⟩ := exists_between (max_lt hl (show 0 < q by rw [h]; exact one_pos))
        exact ⟨y, hsub ⟨(le_max_left _ _).trans_lt hy, hy'.trans hu⟩, hy'.ne,
          ((le_max_right _ _).trans_lt hy).le, hy'.le.trans hq.2⟩
    refine closure_mono ?_ (((hP.continuousOn_lowerRim q hq).mono
      Set.sdiff_subset).mem_closure_image hacc)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_image_of_mem _ hy.1, fun e => hy.2 (hP.injOn_lowerRim hy.1 hq e)⟩
  have hupd : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ (fun w => (g w).1 3) (upperRim P s) ≠ 0 := by
    intro s hs
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    · rw [IsSideDisc.upperRim_zero]
      exact hend 1 (right_mem_Icc.2 zero_le_one) (by
        rw [← IsSideDisc.upperRim_zero]; exact hupr 0 (left_mem_Icc.2 zero_le_one))
    · rw [IsSideDisc.upperRim_one]
      exact hend 0 (left_mem_Icc.2 zero_le_one) (by
        rw [← IsSideDisc.upperRim_one]; exact hupr 1 (right_mem_Icc.2 zero_le_one))
    · exact hreg _ (hP.upper s h) (hupr s (Ioo_subset_Icc_self h))
  obtain ⟨F, hF, hFi, hFim, hF0, hF1, hFmem⟩ :=
    exists_smooth_parametrisation_of_regular_arc hU
      ((EuclideanSpace.proj (3 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp_contDiffOn hGs)
      hP.continuousOn_upperRim (fun s hs t ht e => eq_of_exp_pi_eq
        (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)
        (hP.injOn (exp_mem_closedBall _) (exp_mem_closedBall _) e))
      (fun s _ => hΩU (hAΩ (hupA s))) hupr hupd
  have hFr : ∀ t, (g (F t)).1 3 = r := fun t => by
    obtain ⟨s, hs, e⟩ := hFmem t
    exact e ▸ hupr s hs
  have hFU : ∀ t, F t ∈ U := fun t => by
    obtain ⟨s, -, e⟩ := hFmem t
    exact e ▸ hΩU (hAΩ (hupA s))
  have hr1 : r ≠ 1 := by
    obtain ⟨t, ht⟩ := (range_sphereCurve K).symm.subset (hlowK 0 (left_mem_Icc.2 zero_le_one))
    rw [← hupr 1 (right_mem_Icc.2 zero_le_one), IsSideDisc.upperRim_one, ← ht]
    exact coe_toSphereThree_three_ne_one _
  -- a point of the knot off the disc is turned to the pole
  obtain ⟨u, v, huv, hv, himg, -, -⟩ := exists_curve_Icc_of_path (g := g ∘ lowerRim P)
    (hgc.comp hP.continuousOn_lowerRim fun s hs => hΩU (hAΩ (hlow s hs).2)) hinj hlowK
  set p : SphereThree := sphereCurve K ((v + (u + 1)) / 2)
  have hp : ∀ z ∈ A, g z ≠ p := fun z hz e => by
    obtain ⟨s, hs, rfl⟩ := honK z hz (e ▸ (range_sphereCurve K).subset (mem_range_self _))
    obtain ⟨y, hy, hye⟩ := himg.subset (mem_image_of_mem _ hs)
    have := eq_of_sphereCurve_eq (hye.trans e)
      (abs_lt.2 ⟨by linarith [hy.1, hv], by linarith [hy.2, huv]⟩)
    linarith [hy.2]
  obtain ⟨R, h, -, hR, hhp⟩ := exists_linear_areIsotopic_apply_eq p SphereThree.northPole
  set U₁ : Set ℂ := U ∩ g ⁻¹' {p}ᶜ
  have hU₁ : IsOpen U₁ := hgc.isOpen_inter_preimage hU isOpen_compl_singleton
  set G : ℂ → EuclideanSpace ℝ (Fin 3) := fun w => ofSphereThree (h (g w))
  have hGh : ∀ w ∈ U₁, toSphereThree (G w) = h (g w) := fun w hw =>
    toSphereThree_ofSphereThree fun e => hw.2 (h.injective (e.trans hhp.symm))
  have hRs : ContDiffOn ℝ ∞ (fun w => R (g w).1) U₁ :=
    R.contDiff.comp_contDiffOn (hGs.mono inter_subset_left)
  have hG : ContDiffOn ℝ ∞ G U₁ := fun w hw => by
    show ContDiffWithinAt ℝ ∞ (fun w => stereographicExtension ((h (g w)).1)) U₁ w
    simp only [hR]
    refine (contDiffAt_stereographicExtension ?_).comp_contDiffWithinAt w (hRs w hw)
    rw [← hR, ← hGh w hw]
    exact coe_toSphereThree_three_ne_one _
  have hGd' : ∀ w ∈ U₁, Injective (fderiv ℝ G w) := fun w hw => by
    have hd := (hG.contDiffAt (hU₁.mem_nhds hw)).differentiableAt (by simp)
    have hd' := (hGs.contDiffAt (hU.mem_nhds hw.1)).differentiableAt (by simp)
    have e : (fun w => (toSphereThree (G w)).1) =ᶠ[𝓝 w] fun w => R (g w).1 := by
      filter_upwards [hU₁.mem_nhds hw] with y hy
      rw [hGh y hy, hR]
    have h1 := ((contDiff_coe_toSphereThree.differentiable (by simp) (G w)).hasFDerivAt.comp w
      hd.hasFDerivAt).congr_of_eventuallyEq e.symm
    have h2 := (R.hasFDerivAt.comp w hd'.hasFDerivAt).unique h1
    refine Injective.of_comp (f := fderiv ℝ (fun q => (toSphereThree q).1) (G w)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← h2]
    exact R.injective.comp (hGd w hw.1)
  -- the map is injective near the disc
  have hAU₁ : A ⊆ U₁ := fun z hz => ⟨hΩU (hAΩ hz), hp z hz⟩
  obtain ⟨W, hW, hWi⟩ := InjOn.exists_mem_nhdsSet (f := G) (s := A)
    (fun z hz w hw e => hinjA hz hw (h.injective (by
      rw [← hGh z (hAU₁ hz), ← hGh w (hAU₁ hw), e])))
    hAc (fun z hz => hG.continuousOn.continuousAt (hU₁.mem_nhds (hAU₁ hz))) fun z hz => by
      obtain ⟨C, hC⟩ := (HasStrictFDerivAt.isTheta_sub
        ((hG.contDiffAt (hU₁.mem_nhds (hAU₁ hz))).hasStrictFDerivAt (by simp))
        (LinearMap.isClosedEmbedding_of_injective
          (f := (fderiv ℝ G z : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
          (LinearMap.ker_eq_bot.2 (hGd' z (hAU₁ hz)))).isInducing).isBigO_symm.bound
      obtain ⟨u₁, hu₁, u₂, hu₂, hsub⟩ := mem_nhds_prod_iff.1 hC
      refine ⟨u₁ ∩ u₂, inter_mem hu₁ hu₂, fun a ha b hb e => ?_⟩
      have : ‖a - b‖ ≤ C * ‖G a - G b‖ := hsub (mk_mem_prod ha.1 hb.2)
      rw [e, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
      exact this
  obtain ⟨W', hW'o, hAW', hW'W⟩ := mem_nhdsSet_iff_exists.1 hW
  -- the two arcs and their inside
  set α : ℝ → ℂ := fun x => F ((x + 1) / 2)
  set β : ℝ → ℂ := fun x => lowerRim P ((1 - x) / 2)
  have hαim : α '' Icc (-1) 1 = upperRim P '' Icc 0 1 := by
    rw [← hFim]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp [α]⟩
  have hβim : β '' Icc (-1) 1 = lowerRim P '' Icc 0 1 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨1 - 2 * t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [β]⟩
  have hin : ∀ z, Bornology.IsBounded
      (connectedComponentIn (α '' Icc (-1) 1 ∪ β '' Icc (-1) 1)ᶜ z) → z ∈ A := by
    intro z hz
    by_contra hzA
    refine not_isBounded_connectedComponentIn_compl_image_closedBall hP.continuousOn hP.injOn hzA
      (hz.subset (connectedComponentIn_mono z (compl_subset_compl.2 ?_)))
    rw [hαim, hβim, union_subset_iff, image_subset_iff, image_subset_iff]
    exact ⟨fun s _ => hupA s, fun s hs => (hlow s hs).2⟩
  have hsub : W' ∩ U₁ ⊆ W := inter_subset_left.trans hW'W
  obtain ⟨e, he, heα, heβ, hdisc⟩ := exists_thick_halfDisc (hW'o.inter hU₁)
    (hG.mono inter_subset_right) (hWi.mono hsub) (fun z hz => hGd' z hz.2) (α := α) (β := β)
    (hF.continuous.comp (by fun_prop)).continuousOn
    (fun x hx y hy e' => by
      have := hFi (x₁ := (x + 1) / 2) (x₂ := (y + 1) / 2)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ e'
      linarith)
    (hP.continuousOn_lowerRim.comp (by fun_prop)
      fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun x hx y hy e' => by
      have := hP.injOn_lowerRim (x₁ := (1 - x) / 2) (x₂ := (1 - y) / 2)
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩ e'
      linarith)
    (by simp only [α, β]; norm_num; rw [hF0, IsSideDisc.upperRim_zero])
    (by simp only [α, β]; norm_num; rw [hF1, IsSideDisc.upperRim_one])
    (fun x hx hxβ => by
      rw [hβim] at hxβ
      obtain ⟨s, hs, hse⟩ := hxβ
      obtain ⟨t, ht, hte⟩ := hαim.subset (mem_image_of_mem α (Ioo_subset_Icc_self hx))
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
      · have := hFi (x₁ := (x + 1) / 2) (x₂ := 0) ⟨by linarith [hx.1], by linarith [hx.2]⟩
          (left_mem_Icc.2 zero_le_one) (hte.symm.trans hF0.symm)
        linarith [hx.1]
      · have := hFi (x₁ := (x + 1) / 2) (x₂ := 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
          (right_mem_Icc.2 zero_le_one) (hte.symm.trans hF1.symm)
        linarith [hx.2]
      · exact (hse.trans hte.symm ▸ hP.lower s hs).2 (hP.upper t ht))
    fun z hz => ⟨hAW' (hin z hz), hAU₁ (hin z hz)⟩
  -- back to the first position
  have hα' : ∀ x ∈ Icc (-1 : ℝ) 1, h.symm (e ((x : ℂ), 0)) = g (α x) := fun x hx => by
    obtain ⟨s, -, hs⟩ := hαim.subset (mem_image_of_mem α hx)
    rw [heα x hx, hGh _ (hs ▸ hAU₁ (hupA s)), Homeomorph.symm_apply_apply]
  have hβ' : ∀ z ∈ halfCircle, ∃ s ∈ Icc (0 : ℝ) 1, s = (1 - z.re) / 2 ∧
      h.symm (e (z, 0)) = g (lowerRim P s) := fun z hz => by
    have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.1.le)
    have hs : (1 - z.re) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hre.2], by linarith [hre.1]⟩
    refine ⟨_, hs, rfl, ?_⟩
    rw [heβ z hz, hGh _ (hAU₁ (hlow _ hs).2), Homeomorph.symm_apply_apply]
  have hz' : ∀ z ∈ halfDisc, ∃ w ∈ A, h.symm (e (z, 0)) = g w ∧
      (z ∉ halfCircle → w ∉ β '' Icc (-1) 1) := fun z hz => by
    obtain ⟨w, hw, hwe, hwβ⟩ := hdisc z hz
    exact ⟨w, hin w hw, by rw [hwe, hGh w (hAU₁ (hin w hw)), Homeomorph.symm_apply_apply], hwβ⟩
  set arc : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => ofSphereThree (g (α x))
  have harc : ∀ x, toSphereThree (arc x) = g (α x) := fun x =>
    toSphereThree_ofSphereThree fun he' => hr1 (by
      rw [← hFr ((x + 1) / 2)]
      exact (SphereThree.eq_northPole_iff _).1 he')
  refine ⟨{ thick := h.symm ∘ e, arc := arc,
            isOpenEmbedding := h.symm.isOpenEmbedding.comp he, inter_knot := ?_,
            height_diameter := fun x hx => ?_, contDiff_arc := ?_, injOn_arc := ?_,
            image_arc := ?_, arc_neg_one := ?_, arc_one := ?_ }, fun z hz him => ?_, ?_, ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
      refine ⟨z, by_contra fun hn => ?_, rfl⟩
      obtain ⟨w, hwA, hwe, hwβ⟩ := hz' z hz
      obtain ⟨s, hs, rfl⟩ := honK w hwA (hwe ▸ hzK)
      exact hwβ hn (hβim ▸ mem_image_of_mem _ hs)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, hs, -, hse⟩ := hβ' z hz
      exact ⟨⟨z, ⟨hz.1.le, hz.2⟩, rfl⟩, show h.symm (e (z, 0)) ∈ _ from hse ▸ hlowK s hs⟩
  · show (h.symm (e ((x : ℂ), 0))).1 3 = r
    rw [hα' x hx]
    exact hFr _
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    show ContDiffAt ℝ ∞ (stereographicExtension ∘ ((fun w => (g w).1) ∘ α)) x
    refine ContDiffAt.comp x (contDiffAt_stereographicExtension ?_)
      ((hGs.contDiffAt (hU.mem_nhds (hFU ((x + 1) / 2)))).comp x
        (hF.comp ((contDiff_id.add (contDiff_const (c := (1 : ℝ)))).div_const 2)).contDiffAt)
    show (g (F _)).1 3 ≠ 1
    rwa [hFr]
  · intro x hx y hy he'
    have he'' := congrArg toSphereThree he'
    rw [harc, harc] at he''
    obtain ⟨s, -, hs⟩ := hαim.subset (mem_image_of_mem α hx)
    obtain ⟨t, -, ht⟩ := hαim.subset (mem_image_of_mem α hy)
    have := hFi (x₁ := (x + 1) / 2) (x₂ := (y + 1) / 2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (hinjA (show α x ∈ A from hs ▸ hupA s) (show α y ∈ A from ht ▸ hupA t) he'')
    linarith
  · rw [image_image]
    exact image_congr fun x hx => (harc x).trans (hα' x hx).symm
  · rw [harc]
    simpa using (hα' (-1) (left_mem_Icc.2 (by norm_num))).symm
  · rw [harc]
    simpa using (hα' 1 (right_mem_Icc.2 (by norm_num))).symm
  · obtain ⟨s, -, rfl, hse⟩ := hβ' z hz
    have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz.1, Complex.normSq_apply] at this
      linarith
    show σ * ((h.symm (e (z, 0))).1 3 - r) < 0
    rw [hse]
    exact hP.lower_neg _ ⟨by nlinarith, by nlinarith⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hwA, hwe, -⟩ := hz' z hz
    show h.symm (e (z, 0)) ∈ _
    rw [hwe]
    exact mem_image_of_mem g hwA
  · have h0 : h.symm (e (-1, 0)) = g (α (-1)) := by simpa using hα' (-1) (by norm_num)
    have h1 : h.symm (e (1, 0)) = g (α 1) := by simpa using hα' 1 (by norm_num)
    show ({h.symm (e (-1, 0)), h.symm (e (1, 0))} : Set SphereThree) = _
    rw [h0, h1]
    simp only [α]
    norm_num [hF0, hF1]

end Canon.ThinPosition

namespace Canon.PropertyR.SurgerySphere.Blowup

open ThinPosition

variable {K : Knot} {S : SurgerySphere K}

/-- The frontier of a blown-up domain goes to the knot. -/
theorem mapsTo_frontier (B : S.Blowup) :
    MapsTo B.toSphere (frontier B.domain) K.1.sphereImage := fun z hz => by
  obtain ⟨u, hu, y, rfl⟩ : ∃ u ∈ S.marks, z ∈ range fun y => B.rim u (y, 0) := by
    rw [B.frontier_eq] at hz
    simpa using hz
  rw [← S.seifert.1.range_core]
  exact ⟨y, by rw [B.toSphere_rim u hu y 0 (left_mem_Ico.2 one_pos)]; simp⟩

/-- A side disc on the given side of a regular level gives a level disc in the image
of that disc. -/
theorem exists_levelDisc_subset_image (B : S.Blowup) {r : ℝ}
    (hK : ∀ t, height K t = r → deriv (height K) t ≠ 0)
    (hreg : ∀ z ∈ interior B.domain, (B.toSphere z).1 3 = r →
      fderiv ℝ (fun w => (B.toSphere w).1 3) z ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) {P : ℂ → ℂ}
    (hP : IsLowDisc B.domain (fun z => σ * ((B.toSphere z).1 3 - r)) P) :
    ∃ D : LevelDisc K r, (∀ z ∈ halfCircle, 0 < z.im → σ * ((D.thick (z, 0)).1 3 - r) < 0) ∧
      D.disc ⊆ B.toSphere '' (P '' closedBall 0 1) := by
  obtain ⟨U, f, hU, hdU, hf, hfs, hfi⟩ := B.exists_immersion
  have hΩ := B.isCompact_domain.isClosed
  have hi : EqOn f B.toSphere (interior B.domain) := hf.mono interior_subset
  have hfd : ∀ {z}, z ∈ frontier B.domain → f z = B.toSphere z := fun hz =>
    hf (hΩ.frontier_subset hz)
  have hdom : P '' closedBall 0 1 ⊆ B.domain :=
    hP.image_subset.trans (union_subset interior_subset hΩ.frontier_subset)
  have hup : ∀ s ∈ Icc (0 : ℝ) 1, upperRim P s ∈ B.domain := fun s _ =>
    hdom (mem_image_of_mem P (exp_mem_closedBall _))
  refine (exists_levelDisc_of_sheet hK hσ hΩ ⟨U, hU, hdU, hfs, hfi⟩
    (fun z hz => hi hz ▸ B.mapsTo_planar hz)
    (disjoint_left.2 fun x hx hxK => hx.1 (S.seifert.1.range_core.symm.subset hxK))
    (fun a ha b hb e => congrArg Subtype.val (B.isEmbedding_interior.injective
      (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) ((hi ha).symm.trans (e.trans (hi hb)))))
    (fun z hz => ?_) (fun z hz h0 => ?_)
    ⟨hP.toIsSideDisc, fun s hs => by simpa only [hf (hup s hs)] using hP.upper_eq s hs,
      fun s hs => by
        simpa only [hfd (hP.lower s (Ioo_subset_Icc_self hs))] using hP.lower_neg s hs⟩).imp
    fun _ h => ⟨h.1, h.2.1.trans (image_congr fun z hz => hf (hdom hz)).le⟩
  rotate_left
  · rw [hi hz] at h0
    have he : (fun w => (f w).1 3) =ᶠ[𝓝 z] fun w => (B.toSphere w).1 3 := by
      filter_upwards [isOpen_interior.mem_nhds hz] with w hw using by rw [hi hw]
    rw [he.fderiv_eq]
    exact hreg z hz h0
  rw [hfd hz]
  exact B.mapsTo_frontier hz

/-- The disc of a side disc lies in the trace and on the knot. -/
theorem image_subset_planar_union (B : S.Blowup) {P : ℂ → ℂ} (hP : IsSideDisc B.domain P) :
    B.toSphere '' (P '' closedBall 0 1) ⊆ S.planar ∪ K.1.sphereImage := by
  rintro _ ⟨z, hz, rfl⟩
  exact (hP.image_subset hz).imp (fun h => B.mapsTo_planar h) fun h => B.mapsTo_frontier h

/-- A low disc in the blown-up domain gives a low disc in the trace. -/
theorem exists_levelDisc_isLow (B : S.Blowup) {r : ℝ}
    (hK : ∀ t, height K t = r → deriv (height K) t ≠ 0)
    (hreg : ∀ z ∈ interior B.domain, (B.toSphere z).1 3 = r →
      fderiv ℝ (fun w => (B.toSphere w).1 3) z ≠ 0) {P : ℂ → ℂ}
    (hP : IsLowDisc B.domain (fun z => (B.toSphere z).1 3 - r) P) :
    ∃ D : LevelDisc K r, D.IsLow ∧ D.disc ⊆ S.planar ∪ K.1.sphereImage := by
  obtain ⟨D, hD, hsub⟩ := B.exists_levelDisc_subset_image hK hreg one_ne_zero (P := P)
    (by simpa using hP)
  exact ⟨D, fun z hz him => by simpa using hD z hz him,
    hsub.trans (B.image_subset_planar_union hP.toIsSideDisc)⟩

/-- A low disc of the negated height in the blown-up domain gives a high disc in the trace. -/
theorem exists_levelDisc_isHigh (B : S.Blowup) {r : ℝ}
    (hK : ∀ t, height K t = r → deriv (height K) t ≠ 0)
    (hreg : ∀ z ∈ interior B.domain, (B.toSphere z).1 3 = r →
      fderiv ℝ (fun w => (B.toSphere w).1 3) z ≠ 0) {P : ℂ → ℂ}
    (hP : IsLowDisc B.domain (fun z => r - (B.toSphere z).1 3) P) :
    ∃ D : LevelDisc K r, D.IsHigh ∧ D.disc ⊆ S.planar ∪ K.1.sphereImage := by
  obtain ⟨D, hD, hsub⟩ := B.exists_levelDisc_subset_image hK hreg (σ := -1) (by norm_num)
    (P := P) (by simpa using hP)
  exact ⟨D, fun z hz him => by simpa using hD z hz him,
    hsub.trans (B.image_subset_planar_union hP.toIsSideDisc)⟩

end Canon.PropertyR.SurgerySphere.Blowup

end
