/-
Local homeomorphisms of a punctured disc that tend to zero at the puncture are powers.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PuncturedCover

/-!
# Local homeomorphisms of a punctured disc

A function on a disc that is zero at the centre only and injective near every other point is a
power of a coordinate.

## Main results

* `Surface.exists_eq_pow`: the coordinate.
-/

open Set Filter Metric Topology
open StableMappingClass.Moduli

namespace Surface

/-- An injective continuous function on an open set of the plane is a chart. -/
theorem exists_openPartialHomeomorph_of_injOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContinuousOn f U) (hi : InjOn f U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ ⇑e = f := by
  refine ⟨.ofContinuousOpenRestrict (hi.toPartialEquiv f U) hf (fun V hV => ?_) hU, rfl, rfl⟩
  rw [show (hi.toPartialEquiv f U).source.domRestrict (hi.toPartialEquiv f U) '' V =
    f '' (Subtype.val '' V) from (image_image f Subtype.val V).symm]
  have hVU : Subtype.val '' V ⊆ U := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2
  exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hU.isOpenMap_subtype_val _ hV)
    (hf.mono hVU) (hi.mono hVU)

/-- A function on an open set of the plane that is injective near each point and proper over an
open set is a covering there with finite fibres. -/
theorem isCoveringMapOn_of_isCompact_preimage {f : ℂ → ℂ} {O W : Set ℂ} (hO : IsOpen O)
    (hW : IsOpen W) (hf : ContinuousOn f O) (hi : ∀ z ∈ O, ∃ U ∈ 𝓝 z, InjOn f U)
    (hm : MapsTo f O W) (hK : ∀ K ⊆ W, IsCompact K → IsCompact (O ∩ f ⁻¹' K)) :
    IsCoveringMapOn (fun z : O => f z) W ∧ ∀ w ∈ W, ((fun z : O => f z) ⁻¹' {w}).Finite := by
  have hl : IsLocalHomeomorph fun z : O => f z := .mk _ fun z => by
    obtain ⟨U, hU, hUi⟩ := hi z z.2
    obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (hO.mem_nhds z.2))
    obtain ⟨e, hes, he⟩ := exists_openPartialHomeomorph_of_injOn hVo
      (hf.mono fun w hw => (hV hw).2) (hUi.mono fun w hw => (hV hw).1)
    have : Nonempty O := ⟨z⟩
    exact ⟨(hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e,
      ⟨mem_univ _, hes ▸ hzV⟩, fun w _ => (congrFun he w).symm⟩
  let q : O → W := fun z => ⟨f z, hm z.2⟩
  have hqc : Continuous q := hl.continuous.subtype_mk _
  have hql : IsLocalHomeomorph q := IsLocalHomeomorph.of_comp (g := (Subtype.val : W → ℂ)) hl
    hW.isOpenEmbedding_subtypeVal.isLocalHomeomorph hqc
  have hproper : IsProperMap q := isProperMap_iff_isCompact_preimage.2 ⟨hqc, fun K hKc => by
    rw [Subtype.isCompact_iff]
    have h : Subtype.val '' (q ⁻¹' K) = O ∩ f ⁻¹' (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, q y, hy, rfl⟩
      · rintro ⟨hx, w, hw, hwx⟩
        exact ⟨⟨x, hx⟩, mem_preimage.2 (by rwa [show q ⟨x, hx⟩ = w from Subtype.ext hwx.symm]), rfl⟩
    rw [h]
    exact hK _ (by rintro _ ⟨w, -, rfl⟩; exact w.2) (Subtype.isCompact_iff.1 hKc)⟩
  have hdisc : ∀ w, (q ⁻¹' {w}).Finite := fun w =>
    (hproper.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph q subset_rfl fun x _ => by
        obtain ⟨φ, hφ, h⟩ := hql x
        exact ⟨φ, hφ, h.symm⟩)
  refine ⟨IsCoveringMapOn.of_isCoveringMap_subtype hW (fun x => hm x.2)
    (isCoveringMap_iff_isCoveringMapOn_univ.2
      (hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun w _ => hdisc w)
        (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hql))), fun w hw => ?_⟩
  convert hdisc ⟨w, hw⟩ using 1
  ext x
  simp [q, Subtype.ext_iff]

/-- **Powers.** A function on a disc that is zero at the centre only and injective near every other
point is a power of a coordinate. -/
theorem exists_eq_pow {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : ContinuousOn f (closedBall 0 r))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) r, f z = 0 ↔ z = 0)
    (hi : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → ∃ U ∈ 𝓝 z, InjOn f U) :
    ∃ p, 0 < p ∧ ∃ g : OpenPartialHomeomorph ℂ ℂ, 0 ∈ g.source ∧ g 0 = 0 ∧
      ∀ z ∈ g.source, f z = g z ^ p := by
  have h00 : f 0 = 0 := (h0 0 (mem_closedBall_self hr.le)).2 rfl
  -- values near zero are taken inside the disc
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) (hf.mono sphere_subset_closedBall).norm
  set m := ‖f z₁‖
  have hm : 0 < m := norm_pos_iff.2 fun h => by
    rw [h0 z₁ (sphere_subset_closedBall hz₁)] at h
    exact hr.ne (by simpa [h] using hz₁)
  set O : Set ℂ := ball 0 r ∩ f ⁻¹' ring 0 m
  have hO : IsOpen O :=
    (hf.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball (isOpen_ring 0 m)
  have hne : ∀ z ∈ O, z ≠ 0 := fun z hz h => ne_zero_of_mem_ring le_rfl hz.2 (h ▸ h00)
  obtain ⟨hcov, hfin⟩ := isCoveringMapOn_of_isCompact_preimage hO (isOpen_ring 0 m)
    (hf.mono fun z hz => ball_subset_closedBall hz.1) (fun z hz => hi z hz.1 (hne z hz))
    (fun z hz => hz.2) fun K hK hKc => by
      have : O ∩ f ⁻¹' K = closedBall 0 r ∩ f ⁻¹' K := by
        refine Subset.antisymm (fun z hz => ⟨ball_subset_closedBall hz.1.1, hz.2⟩) fun z hz =>
          ⟨⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h => ?_), hK hz.2⟩,
            hz.2⟩
        exact (hmin (mem_sphere_zero_iff_norm.2 h)).not_gt (hK hz.2).2
      rw [this]
      exact (isCompact_closedBall 0 r).of_isClosed_subset
        (hf.preimage_isClosed_of_isClosed isClosed_closedBall hKc.isClosed) inter_subset_left
  obtain ⟨t, ht, htr⟩ : ∃ t : ℂ, t ∈ O ∧ t ≠ 0 := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ < m := (hf.continuousAt
      (closedBall_mem_nhds 0 hr)).norm.eventually_lt_const (by simpa [h00] using hm)
    obtain ⟨t, ⟨ht, htr⟩, ht0⟩ := (((h1.and (ball_mem_nhds 0 hr)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    exact ⟨t, ⟨htr, norm_pos_iff.2 fun h => ht0 ((h0 t (ball_subset_closedBall htr)).1 h), ht⟩, ht0⟩
  have : Nonempty O := ⟨⟨t, ht⟩⟩
  obtain ⟨n, k, Φ, hk, hpΦ, hcΦ, hinj, -, -, hU⟩ := exists_power_parametrisation le_rfl hm hcov hfin
  obtain ⟨i, -⟩ := mem_iUnion.1 (hU.symm.subset (show (⟨t, ht⟩ : O) ∈ _ from ht.2))
  have hring : ∀ u : ℂ, u ≠ 0 → ‖u‖ ^ k i < m → u ^ k i ∈ ring 0 m := fun u hu hum =>
    ⟨norm_pos_iff.2 (pow_ne_zero _ hu), by rwa [norm_pow]⟩
  -- the parametrisation extends to the centre
  let U : Set ℂ := {u | ‖u‖ ^ k i < m}
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  classical
  let Ψ : ℂ → ℂ := fun u => if u = 0 then 0 else Φ i u
  have hΨ : ∀ u, u ≠ 0 → Ψ u = Φ i u := fun u hu => if_neg hu
  have hΨ0 : Ψ 0 = 0 := if_pos rfl
  have hlim : ContinuousAt Ψ 0 := by
    rw [ContinuousAt, hΨ0, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    have hK : IsCompact (f '' (closedBall 0 r \ ball 0 ε)) :=
      ((isCompact_closedBall 0 r).diff isOpen_ball).image_of_continuousOn (hf.mono sdiff_subset)
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∉ f '' (closedBall 0 r \ ball 0 ε) :=
      hK.isClosed.isOpen_compl.mem_nhds fun ⟨z, hz, hz0⟩ =>
        hz.2 ((h0 z hz.1).1 hz0 ▸ mem_ball_self hε)
    have h2 : Tendsto (fun u : ℂ => u ^ k i) (𝓝 0) (𝓝 0) :=
      (continuous_pow (k i)).tendsto' 0 0 (zero_pow (hk i).ne')
    filter_upwards [h2.eventually h1, hUo.mem_nhds (show ‖(0 : ℂ)‖ ^ k i < m by
      simpa [(hk i).ne'] using hm)] with u hu hum
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [hΨ0]
      exact mem_ball_self hε
    · rw [hΨ u hu0]
      by_contra hz
      exact hu ⟨Φ i u, ⟨ball_subset_closedBall (Φ i u).2.1, hz⟩, hpΦ i u (hring u hu0 hum)⟩
  obtain ⟨e, hes, he⟩ := exists_openPartialHomeomorph_of_injOn hUo (f := Ψ) (fun u hu => by
      refine ContinuousAt.continuousWithinAt ?_
      rcases eq_or_ne u 0 with rfl | hu0
      · exact hlim
      · refine ContinuousAt.congr (f := fun u => (Φ i u : ℂ))
          (continuous_subtype_val.continuousAt.comp ((hcΦ i).continuousAt
            (((isOpen_ring 0 m).preimage (continuous_pow (k i))).mem_nhds (hring u hu0 hu)))) ?_
        filter_upwards [isOpen_ne.mem_nhds hu0] with w hw using (hΨ w hw).symm)
    fun u hu u' hu' h => by
      by_cases hu0 : u = 0 <;> by_cases hu0' : u' = 0
      · rw [hu0, hu0']
      · rw [hu0, hΨ0, hΨ u' hu0'] at h
        exact absurd h.symm (hne _ (Φ i u').2)
      · rw [hu0', hΨ0, hΨ u hu0] at h
        exact absurd h (hne _ (Φ i u).2)
      · rw [hΨ u hu0, hΨ u' hu0'] at h
        exact hinj i (hring u hu0 hu) (hring u' hu0' hu') (Subtype.ext h)
  have h0U : (0 : ℂ) ∈ e.source := by
    rw [hes]
    simpa [U, (hk i).ne'] using hm
  have he0 : e 0 = 0 := (congrFun he 0).trans hΨ0
  refine ⟨k i, hk i, e.symm, he0 ▸ e.map_source h0U, by
    conv_lhs => rw [← he0]
    exact e.left_inv h0U, fun z hz => ?_⟩
  have hu := e.map_target hz
  rw [hes] at hu
  conv_lhs => rw [← e.right_inv hz, he]
  rcases eq_or_ne (e.symm z) 0 with h | h
  · rw [h, hΨ0, h00, zero_pow (hk i).ne']
  · rw [hΨ _ h]
    exact hpΦ i _ (hring _ h hu)

end Surface
