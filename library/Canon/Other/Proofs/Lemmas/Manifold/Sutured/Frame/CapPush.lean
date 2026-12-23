import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.HandleModel

/-!
# Contracting the cap of a handle cut

Along a field tangent to the levels of the model the cap of a handle cut flows into any
neighbourhood of any inner point of it. So a diffeomorphism keeping the sides of the cut carries
the cap into such a neighbourhood.

## Main results

* `Canon.exists_iterate_mapsTo_of_lt`
* `Canon.Chartwise.IsHandleCut.exists_capPush`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

/-- A continuous map of a compact set into itself that lowers a function everywhere but at its
least point carries the set, after enough steps, into any neighbourhood of this point. -/
theorem exists_iterate_mapsTo_of_lt {X : Type*} [TopologicalSpace X] {Z : Set X} (hZ : IsCompact Z)
    {f : X → X} (hf : ContinuousOn f Z) (hfZ : MapsTo f Z Z) {L : X → ℝ} (hL : ContinuousOn L Z)
    {q : X} (hpos : ∀ p ∈ Z, p ≠ q → L q < L p) (hlt : ∀ p ∈ Z, p ≠ q → L (f p) < L p)
    (hle : ∀ p ∈ Z, L (f p) ≤ L p) {W : Set X} (hW : W ∈ 𝓝 q) :
    ∃ n, MapsTo f^[n] Z W := by
  obtain ⟨V, hVW, hV, hqV⟩ := mem_nhds_iff.1 hW
  rcases (Z \ V).eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun p hp => hVW (sdiff_eq_empty.1 he hp)⟩
  have hK : IsCompact (Z \ V) := hZ.diff hV
  have hKq : ∀ p ∈ Z \ V, p ≠ q := fun p hp h => hp.2 (h ▸ hqV)
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hne (hL.mono sdiff_subset)
  set η := L m
  have hη : L q < η := hpos m hm.1 (hKq m hm)
  have hK' : IsCompact (Z ∩ L ⁻¹' Ici η) := by
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hL _ (isClosed_Ici (a := η))
    rw [inter_comm, hu']
    exact hZ.inter_left hu
  obtain ⟨μ, hμ, hdrop⟩ : ∃ μ > (0 : ℝ), ∀ p ∈ Z, η ≤ L p → L (f p) ≤ L p - μ := by
    obtain ⟨a, ha, hamin⟩ := hK'.exists_isMinOn ⟨m, hm.1, le_refl η⟩
      ((hL.sub (hL.comp hf hfZ)).mono inter_subset_left)
    have hne' : a ≠ q := fun h => (h ▸ ha.2 : η ≤ L q).not_gt hη
    exact ⟨L a - L (f a), sub_pos.2 (hlt a ha.1 hne'), fun p hp hpη => by
      have : L a - L (f a) ≤ L p - L (f p) := hamin ⟨hp, hpη⟩
      linarith⟩
  obtain ⟨b, hb⟩ := hZ.bddAbove_image hL
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - η) / μ)
  refine ⟨n, fun p hp => hVW (by_contra fun hV' => ?_)⟩
  have key : ∀ k, f^[k] p ∈ Z ∧ (L (f^[k] p) < η ∨ L (f^[k] p) ≤ b - k * μ) := fun k => by
    induction k with
    | zero => exact ⟨hp, .inr (by simpa using hb (mem_image_of_mem L hp))⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      refine ⟨hfZ ih.1, ?_⟩
      rcases lt_or_ge (L (f^[k] p)) η with h | h
      · exact .inl ((hle _ ih.1).trans_lt h)
      · refine .inr ?_
        have := hdrop _ ih.1 h
        have := ih.2.resolve_left h.not_gt
        push_cast
        linarith
  obtain ⟨hmem, h | h⟩ := key n
  · exact h.not_ge (hmin ⟨hmem, hV'⟩)
  · rw [div_lt_iff₀ hμ] at hn
    linarith [show η ≤ L (f^[n] p) from hmin ⟨hmem, hV'⟩]

namespace Chartwise

/-- The field along which the cap contracts to the point over `c`. -/
private def capField (τ : ℝ) (c : ℂ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (handleSlope τ p.2 • (c - p.1), 2 * ⟪p.1, c - p.1⟫)

private theorem contDiff_capField (τ : ℝ) (c : ℂ) : ContDiff ℝ ∞ (capField τ c) :=
  (((contDiff_handleSlope τ).comp contDiff_snd).smul (contDiff_const.sub contDiff_fst)).prodMk
    (contDiff_const.mul (contDiff_fst.inner ℝ (contDiff_const.sub contDiff_fst)))

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- The cap of a handle cut is carried, keeping the sides of the cut and moving nothing outside a
given neighbourhood of the cap, into any neighbourhood of an inner point of it. -/
theorem IsHandleCut.exists_capPush (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    {q : ℂ × ℝ} (hq : q ∈ handleCap τ) (hq1 : ‖q.1‖ < 1) {U W : Set N} (hU : IsOpen U)
    (hZU : e '' handleCap τ ⊆ U) (hW : W ∈ 𝓝 (e q)) :
    ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, (0 < h₁ (G x) ↔ 0 < h₁ x) ∧ (h₁ (G x) = 0 ↔ h₁ x = 0)) ∧
      (∀ y ∉ U, G y = y) ∧ G '' (e '' handleCap τ) ⊆ W := by
  set m := handleModel τ
  set Z := handleCap τ
  set c := q.1
  have hτ := hc.pos
  have hZsrc : Z ⊆ e.source := fun p hp => hc.slab_subset
    ⟨mem_closedBall_zero_iff.2
      ((norm_le_one_of_mem_handleCap hp).trans (le_add_of_nonneg_right hτ.le)),
      ⟨(neg_nonpos.2 hτ.le).trans hp.2.1, hp.2.2⟩⟩
  have hΩ : IsOpen (e.source ∩ e ⁻¹' U ∩ {p | 0 < p.2}) :=
    (e.isOpen_inter_preimage hU).inter (isOpen_lt continuous_const continuous_snd)
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ := exists_contDiff_bump (isCompact_handleCap τ) hΩ fun p hp =>
    ⟨⟨hZsrc hp, hZU (mem_image_of_mem e hp)⟩, pos_of_mem_handleCap hp⟩
  let V : ℂ × ℝ → ℂ × ℝ := fun p => χ p • capField τ c p
  have hV : ContDiff ℝ ∞ V := hχ.smul (contDiff_capField τ c)
  have hVs : tsupport V ⊆ tsupport χ := tsupport_smul_subset_left χ _
  obtain ⟨g, hgs, hg0, hgadd, hgd, hgfix, -⟩ := exists_fieldFlow hV hχc.smul_right
  have hgc := hgs.continuous
  have hgcont : ∀ p, Continuous fun s => g s p := fun p =>
    hgc.comp (continuous_id.prodMk continuous_const)
  -- the model is constant along the flow
  have hm : ∀ p s, m (g s p) = m p := fun p s => by
    have hd : ∀ u, HasDerivAt (fun u => m (g u p)) 0 u := fun u => by
      refine ((hasFDerivAt_handleModel τ (g u p)).comp_hasDerivAt u (hgd p u)).congr_deriv ?_
      simp only [V, capField, Prod.smul_mk, smul_eq_mul, _root_.add_apply,
        _root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
        real_inner_smul_right, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    simpa [hg0] using
      is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
  -- it stays at positive heights
  have hup : ∀ p ∈ Z, ∀ s, 0 < (g s p).2 := fun p hp s => by
    by_contra hle
    have hfix := hgfix (-s) (g s p) fun hmem => hle (hχs (hVs hmem)).2
    rw [← hgadd, neg_add_cancel, hg0] at hfix
    exact hle (hfix ▸ pos_of_mem_handleCap hp)
  have hχZ : ∀ r ∈ Z, V r = capField τ c r := fun r hr => by
    simp [V, hχ1.self_of_nhdsSet r hr]
  have htop : ∀ r ∈ Z, r.2 = τ → (V r).2 < 0 := fun r hr hrτ => by
    rw [hχZ r hr]
    have h1 : ‖r.1‖ = 1 := (norm_eq_one_iff_of_mem_handleCap hτ hr).2 hrτ
    have h2 : ⟪r.1, c⟫ ≤ ‖c‖ := by simpa [h1] using real_inner_le_norm r.1 c
    simp only [capField, inner_sub_right, real_inner_self_eq_norm_sq, h1]
    linarith
  have hder : ∀ p u, HasDerivAt (fun s => (g s p).2) (V (g u p)).2 u := fun p u =>
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt u (hgd p u)
  -- and at heights at most the thickness
  have hZmem : ∀ p ∈ Z, ∀ s, 0 ≤ s → g s p ∈ Z := fun p hp s hs => by
    refine ⟨(hm p s).trans hp.1, (hup p hp s).le, ?_⟩
    exact image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := s)
      (B := fun _ => τ) (B' := fun _ => 0)
      (continuous_snd.comp (hgcont p)).continuousOn
      (fun u _ => (hder p u).hasDerivWithinAt) (by simpa [hg0] using hp.2.2)
      (fun _ => hasDerivAt_const _ _)
      (fun u _ hu => htop _ ⟨(hm p u).trans hp.1, (hup p hp u).le, hu.le⟩ hu)
      (right_mem_Icc.2 hs)
  have hstrict : ∀ p ∈ Z, ∀ s, 0 < s → (g s p).2 < τ := fun p hp s hs => by
    refine (hZmem p hp s hs.le).2.2.lt_of_ne fun hsτ => ?_
    have hneg := htop _ (hZmem p hp s hs.le) hsτ
    have hev : ∀ᶠ u in 𝓝[<] s, slope (fun u => (g u p).2) s u < 0 :=
      ((hder p s).tendsto_slope.mono_left
        (nhdsWithin_mono _ fun u hu => ne_of_lt hu)).eventually_lt_const hneg
    obtain ⟨u, hu, hu'⟩ := (hev.and (Ioo_mem_nhdsLT hs)).exists
    rw [slope_def_field, hsτ, div_neg_iff] at hu
    rcases hu with ⟨hu, -⟩ | ⟨-, hu⟩
    · linarith [(hZmem p hp u hu'.1.le).2.2]
    · linarith [hu'.2]
  -- the distance to the axis through `c` falls
  set L : ℂ × ℝ → ℝ := fun r => ‖r.1 - c‖ ^ 2
  have hqfix : ∀ r ∈ Z, r.1 = c → r = q := fun r hr hrc => by
    refine Prod.ext hrc ((strictMonoOn_handleModel hτ c).injOn hr.2 hq.2 ?_)
    change m (c, r.2) = m (c, q.2)
    rw [← hrc, show m (r.1, r.2) = 0 from hr.1, hrc]
    exact hq.1.symm
  obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hχc.smul_right (by simp)
  have hconst : ∀ u, g u q = q := fun u => by
    refine congrFun (integralCurve_unique hK (hgd q) (δ := fun _ => q) (fun r => ?_) (t₀ := 0)
      (hg0 q)) u
    refine (hasDerivAt_const r q).congr_deriv ?_
    show (0 : ℂ × ℝ) = V q
    rw [hχZ q hq]
    simp [capField, c, Prod.ext_iff]
  have hqZ : ∀ p, ∀ s, g s p = q → p = q := fun p s hsq => by
    calc p = g (-s) (g s p) := by rw [← hgadd, neg_add_cancel, hg0]
      _ = q := by rw [hsq, hconst]
  have hLd : ∀ p ∈ Z, ∀ u, 0 ≤ u → HasDerivAt (fun s => L (g s p))
      (-(2 * handleSlope τ (g u p).2 * L (g u p))) u := fun p hp u hu => by
    have h1 := ((hasFDerivAt_fst (p := g u p)).comp_hasDerivAt u (hgd p u)).sub_const c
    refine h1.norm_sq.congr_deriv ?_
    simp only [hχZ _ (hZmem p hp u hu), capField, comp_apply, ContinuousLinearMap.coe_fst',
      real_inner_smul_right, L]
    rw [← neg_sub (g u p).1 c, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hLlt : ∀ p ∈ Z, p ≠ q → L (g 1 p) < L p := fun p hp hne => by
    have hLpos : ∀ u, 0 ≤ u → 0 < L (g u p) := fun u hu => by
      refine sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => hne ?_))
      exact hqZ p u (hqfix _ (hZmem p hp u hu) h)
    have hanti : StrictAntiOn (fun s => L (g s p)) (Icc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
        (fun u hu => (hLd p hp u hu.1).continuousAt.continuousWithinAt) fun u hu => ?_
      rw [interior_Icc] at hu
      rw [(hLd p hp u hu.1.le).deriv, neg_lt_zero]
      exact mul_pos (mul_pos two_pos
        (handleSlope_pos hτ (hup p hp u) (hstrict p hp u hu.1))) (hLpos u hu.1.le)
    simpa [hg0] using hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have hW' : e.source ∩ e ⁻¹' W ∈ 𝓝 q :=
    inter_mem (e.open_source.mem_nhds (hZsrc hq))
      ((e.continuousAt (hZsrc hq)).preimage_mem_nhds hW)
  obtain ⟨n, hn⟩ := exists_iterate_mapsTo_of_lt (isCompact_handleCap τ)
    (f := g 1) (L := L) (q := q)
    (g 1).continuous.continuousOn (fun p hp => hZmem p hp 1 zero_le_one)
    ((continuous_fst.sub continuous_const).norm.pow 2).continuousOn
    (fun p hp hne => by
      simp only [L, c, sub_self, norm_zero, zero_pow two_ne_zero]
      exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (hqfix p hp h))))
    hLlt (fun p hp => by
      by_cases hne : p = q
      · rw [hne, hconst]
      · exact (hLlt p hp hne).le) hW'
  have hiter : ∀ (k : ℕ) p, (g 1)^[k] p = g k p := fun k p => by
    induction k with
    | zero => simp [hg0]
    | succ k ih => rw [iterate_succ_apply', ih, ← hgadd]; push_cast; ring_nf
  obtain ⟨G, hGh, hGe, hGfix⟩ := exists_diffeomorph_keeping_sides (L := m) e he.contMDiffOn
    he.contMDiffOn_symm (fun p hp => ⟨hc.pos_iff_chart p hp, hc.eq_zero_iff_chart p hp⟩)
    (g (n : ℝ)) hχc.isCompact (hχs.trans fun p hp => hp.1.1)
    (fun p hp => hgfix _ p fun h => hp (hVs h))
    (fun p _ => by rw [hm]; exact ⟨Iff.rfl, Iff.rfl⟩)
  refine ⟨G, hGh, fun y hy => hGfix y ?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact hy (hχs hp).1.2
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [hGe p (hZsrc hp), ← hiter]
    exact (hn hp).2

end Chartwise

end Canon

end
