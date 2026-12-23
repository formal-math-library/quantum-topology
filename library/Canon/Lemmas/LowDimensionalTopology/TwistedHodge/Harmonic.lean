/-
Every cocycle of a unitary representation of a cocompact Fuchsian group has a harmonic map.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Minimiser

/-!
# The twisted Hodge theorem on a compact quotient of the half-plane

The differentials of a minimising sequence of equivariant maps converge to a harmonic differential;
its primitive is equivariant up to a constant, which is a coboundary because the differences to the
sequence converge modulo constants and the coboundaries of constants form a closed set.

## Main results

* `LowDimensionalTopology.TwistedHodge.exists_harmonic_equivariant`
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal MatrixGroups

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {c : Γ → V}

/-- Every compact part of the half-plane lies in a convex compact one. -/
theorem exists_convex_compact {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ K, IsCompact K ∧ Convex ℝ K ∧ K ⊆ upperHalfPlaneSet ∧ L ⊆ K := by
  obtain ⟨r, hr⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨ε, hε, hεL⟩ : ∃ ε > 0, ∀ z ∈ L, ε ≤ z.im := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨z, hz, hmin⟩ := hL.exists_isMinOn hne continuous_im.continuousOn
      exact ⟨z.im, hLU hz, hmin⟩
  exact ⟨Metric.closedBall 0 r ∩ {z | ε ≤ z.im},
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im),
    (convex_closedBall _ _).inter (convex_halfSpace_im_ge ε),
    fun z hz => lt_of_lt_of_le hε hz.2, fun z hz => ⟨hr hz, hεL z hz⟩⟩

/-- The transfer of a test function along a Möbius map. -/
def transfer (a : SL(2, ℝ)) (f : ℂ → ℂ) : ℂ → ℂ :=
  upperHalfPlaneSet.indicator fun w => (‖deriv (moebius a⁻¹) w‖ ^ 2 : ℝ) • f (moebius a⁻¹ w)

/-- The support of a transferred test function is the translate of the support. -/
theorem tsupport_transfer_subset (a : SL(2, ℝ)) {f : ℂ → ℂ} (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ upperHalfPlaneSet) : tsupport (transfer a f) ⊆ moebius a '' tsupport f :=
  closure_minimal (fun w (hw : transfer a f w ≠ 0) => by
    by_cases hwU : w ∈ upperHalfPlaneSet
    · rw [transfer, indicator_of_mem hwU] at hw
      exact ⟨moebius a⁻¹ w, subset_tsupport _ fun hn => hw (by simp [hn]),
        moebius_moebius_inv a hwU⟩
    · exact absurd (indicator_of_notMem hwU _) hw)
    (hc.isCompact.image_of_continuousOn ((contDiffOn_moebius a).continuousOn.mono hU)).isClosed

/-- The integrals of a transferred test function against a map are those of the test function
against the translate of the map. -/
theorem integral_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : SL(2, ℝ))
    {f : ℂ → ℂ} (hc : HasCompactSupport f) (hU : tsupport f ⊆ upperHalfPlaneSet) (D : ℂ → E) :
    ∫ z, transfer a f z • D z = ∫ z, f z • D (moebius a z) := by
  have htsU : tsupport (transfer a f) ⊆ upperHalfPlaneSet :=
    (tsupport_transfer_subset a hc hU).trans (image_subset_iff.2 fun z hz => moebius_mem a (hU hz))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet) fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hz (htsU hm)],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := upperHalfPlaneSet)
      (f := fun z => f z • D (moebius a z)) fun z hz => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hU hm)],
    ← setIntegral_comp_moebius a⁻¹ fun z => f z • D (moebius a z)]
  refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz => ?_
  simp only [transfer, indicator_of_mem hz, moebius_moebius_inv a hz, smul_assoc]

/-- A transferred test function is again a test function, with the same integral. -/
theorem transfer_spec (a : SL(2, ℝ)) {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ upperHalfPlaneSet) :
    Continuous (transfer a f) ∧ HasCompactSupport (transfer a f) ∧
      tsupport (transfer a f) ⊆ upperHalfPlaneSet ∧ ∫ z, transfer a f z = ∫ z, f z := by
  have hts := tsupport_transfer_subset a hc hU
  have htsU : tsupport (transfer a f) ⊆ upperHalfPlaneSet :=
    hts.trans (image_subset_iff.2 fun z hz => moebius_mem a (hU hz))
  refine ⟨?_, (hc.isCompact.image_of_continuousOn
    ((contDiffOn_moebius a).continuousOn.mono hU)).of_isClosed_subset (isClosed_tsupport _) hts,
    htsU, by simpa using integral_transfer a hc hU fun _ => (1 : ℂ)⟩
  refine ContinuousOn.continuous_of_tsupport_subset ?_ isOpen_upperHalfPlaneSet htsU
  refine ContinuousOn.congr ?_ fun w hw => indicator_of_mem hw _
  exact ((((differentiableOn_halfPlane_moebius a⁻¹).analyticOnNhd
    isOpen_upperHalfPlaneSet).deriv.continuousOn.norm.pow 2)).smul
      (hf.comp_continuousOn (contDiffOn_moebius _).continuousOn)

/-- **The twisted Hodge theorem.**  For every cocycle there is an equivariant map with
holomorphic `∂` and antiholomorphic `∂̄`. -/
theorem exists_harmonic_equivariant (h : IsProperCocompact ι)
    (hc : ∀ γ δ, c (γ * δ) = c γ + R γ (c δ)) :
    ∃ P, IsAffineEquivariant ι R c P ∧ ContDiffOn ℝ ∞ P upperHalfPlaneSet ∧
      DifferentiableOn ℂ (dz P) upperHalfPlaneSet ∧
      ∀ v, DifferentiableOn ℂ (fun z => inner ℂ (dzbar P z) v) upperHalfPlaneSet := by
  obtain ⟨χ, hχ, hχc, hχU, hχ0, hχ1⟩ := h.exists_cutoff
  obtain ⟨ν, M, hM, hac, hνq, hνL⟩ := h.exists_weight hχ.continuous hχc hχU hχ0 hχ1
  set S := energy χ '' {P | IsCompetitor R ι c P} with hS
  have hSne : S.Nonempty := (h.exists_competitor hc).imp' _ fun P hP => ⟨P, hP, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨P, -, rfl⟩; exact energy_nonneg hχ0 P⟩
  have hδpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hex : ∀ m : ℕ, ∃ P, IsCompetitor R ι c P ∧
      ∀ Q, IsCompetitor R ι c Q → energy χ P ≤ energy χ Q + 1 / ((m : ℝ) + 1) := fun m => by
    obtain ⟨x, ⟨P, hP, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hSne
      (lt_add_of_pos_right (sInf S) (hδpos m))
    exact ⟨P, hP, fun Q hQ => hx.le.trans
      (add_le_add (csInf_le hSbdd ⟨Q, hQ, rfl⟩) le_rfl)⟩
  choose P hP hmin using hex
  set A : ℕ → ℂ → V := fun m => dz (P m) with hA
  set B : ℕ → ℂ → V := fun m => dzbar (P m) with hB
  have hAc : ∀ m, ContinuousOn (A m) upperHalfPlaneSet := fun m =>
    (continuousOn_dz isOpen_upperHalfPlaneSet (hP m).2).1
  have hBc : ∀ m, ContinuousOn (B m) upperHalfPlaneSet := fun m =>
    (continuousOn_dz isOpen_upperHalfPlaneSet (hP m).2).2
  -- the square mean for the weight is the energy
  have hnorm : ∀ {c' : Γ → V} (u : ℂ → V), IsCompetitor R ι c' u →
      (∫⁻ z, ‖dz u z‖ₑ ^ 2 ∂ν ≤ M * ENNReal.ofReal (energy χ u)) ∧
        ∫⁻ z, ‖dzbar u z‖ₑ ^ 2 ∂ν ≤ M * ENNReal.ofReal (energy χ u) := by
    intro c' u hu
    have hm := continuousOn_dz isOpen_upperHalfPlaneSet hu.2
    have hen : ENNReal.ofReal (energy χ u) =
        ∫⁻ z, ENNReal.ofReal (χ z * (‖dz u z‖ ^ 2 + ‖dzbar u z‖ ^ 2)) := by
      refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun z =>
        mul_nonneg (hχ0 z) (by positivity))
      exact Continuous.integrable_of_hasCompactSupport
        (ContinuousOn.continuous_of_tsupport_subset
          (hχ.continuous.continuousOn.mul ((hm.1.norm.pow 2).add (hm.2.norm.pow 2)))
          isOpen_upperHalfPlaneSet ((tsupport_mul_subset_left (f := χ)).trans hχU)) hχc.mul_right
    have hone : ∀ G : ℂ → V, (∀ z, ‖G z‖ ^ 2 ≤ ‖dz u z‖ ^ 2 + ‖dzbar u z‖ ^ 2) →
        ∫⁻ z in upperHalfPlaneSet, ENNReal.ofReal (χ z) * ‖G z‖ₑ ^ 2 ≤ ENNReal.ofReal
            (energy χ u) :=
      fun G hG => by
        rw [hen]
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => ?_)
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hχ0 z)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hG z) (hχ0 z))
    constructor
    · rw [hνq _
        ((hm.1.aestronglyMeasurable isOpen_upperHalfPlaneSet.measurableSet).enorm.pow_const _)
        fun γ z hz => by
          rw [← mul_pow, ← enorm_smul, (hu.1.dz_moebius hu.2 γ hz).1, ← ofReal_norm,
            LinearIsometryEquiv.norm_map, ofReal_norm]]
      exact mul_le_mul' le_rfl (hone _ fun z => le_add_of_nonneg_right (sq_nonneg _))
    · rw [hνq _
        ((hm.2.aestronglyMeasurable isOpen_upperHalfPlaneSet.measurableSet).enorm.pow_const _)
        fun γ z hz => by
          rw [← mul_pow, ← RCLike.enorm_conj (deriv (moebius (ι γ)) z), ← enorm_smul,
            (hu.1.dz_moebius hu.2 γ hz).2, ← ofReal_norm, LinearIsometryEquiv.norm_map,
            ofReal_norm]]
      exact mul_le_mul' le_rfl (hone _ fun z => le_add_of_nonneg_left (sq_nonneg _))
  have he2 : ∀ G : ℂ → V, eLpNorm G 2 ν = (∫⁻ z, ‖G z‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := fun G => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    norm_cast
  have hmem : ∀ {G : ℂ → V}, ContinuousOn G upperHalfPlaneSet → (∫⁻ z, ‖G z‖ₑ ^ 2 ∂ν < ⊤) →
      MemLp G 2 ν :=
    fun hG hfin => ⟨(hG.aestronglyMeasurable isOpen_upperHalfPlaneSet.measurableSet).mono_ac hac, by
      rw [he2]; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne⟩
  have hAm : ∀ m, MemLp (A m) 2 ν := fun m => hmem (hAc m)
    ((hnorm _ (hP m)).1.trans_lt (ENNReal.mul_lt_top hM.lt_top ENNReal.ofReal_lt_top))
  have hBm : ∀ m, MemLp (B m) 2 ν := fun m => hmem (hBc m)
    ((hnorm _ (hP m)).2.trans_lt (ENNReal.mul_lt_top hM.lt_top ENNReal.ofReal_lt_top))
  -- the differentials form Cauchy sequences
  set d : ℕ → ℝ≥0∞ := fun N => (M * ENNReal.ofReal (4 / ((N : ℝ) + 1))) ^ (1 / 2 : ℝ) with hd
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 4 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ))
    have h2 : Tendsto (fun N : ℕ => M * ENNReal.ofReal (4 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr hM)
    simpa [hd] using h2.ennrpow_const (r := (1 / 2 : ℝ)) |>.congr'
      (Eventually.of_forall fun _ => rfl)
  have hdiff : ∀ N m k, N ≤ m → N ≤ k →
      eLpNorm (A m - A k) 2 ν ≤ d N ∧ eLpNorm (B m - B k) 2 ν ≤ d N := by
    intro N m k hNm hNk
    set u : ℂ → V := fun w => P m w + (-1 : ℂ) • P k w with hu
    have hu' : IsCompetitor R ι (c + (-1 : ℂ) • c) u := (hP m).add_smul (hP k) (-1)
    have hle : energy χ u ≤ 4 / ((N : ℝ) + 1) := by
      refine (energy_sub_le hχ.continuous hχc hχU (hP k) (hP m) (hmin k) (hmin m)).trans ?_
      have e1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have e2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have e3 : (4 : ℝ) / ((N : ℝ) + 1) = 4 * (1 / ((N : ℝ) + 1)) := by ring
      linarith
    have hae : ∀ᵐ z ∂ν, (A m - A k) z = dz u z ∧ (B m - B k) z = dzbar u z := by
      refine hac.ae_le ((ae_restrict_iff' isOpen_upperHalfPlaneSet.measurableSet).2
        (Eventually.of_forall fun z hz => ?_))
      obtain ⟨e1, e2⟩ := dz_add_smul (hP m).2 (hP k).2 (-1) hz
      rw [hA, hB, Pi.sub_apply, Pi.sub_apply, hu, e1, e2]
      simp [sub_eq_add_neg]
    constructor
    · rw [eLpNorm_congr_ae (hae.mono fun z hz => hz.1), he2, hd]
      exact ENNReal.rpow_le_rpow ((hnorm u hu').1.trans
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hle))) (by norm_num)
    · rw [eLpNorm_congr_ae (hae.mono fun z hz => hz.2), he2, hd]
      exact ENNReal.rpow_le_rpow ((hnorm u hu').2.trans
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hle))) (by norm_num)
  have hcau : ∀ (F : ℕ → ℂ → V) (hF : ∀ m, MemLp (F m) 2 ν),
      (∀ N m k, N ≤ m → N ≤ k → eLpNorm (F m - F k) 2 ν ≤ d N) →
      ∃ G : ℂ → V, AEStronglyMeasurable G ν ∧
        Tendsto (fun m => eLpNorm (F m - G) 2 ν) atTop (𝓝 0) := by
    intro F hF hFd
    have hC : CauchySeq fun m => (hF m).toLp (F m) := by
      refine EMetric.cauchySeq_iff_le_tendsto_0.2 ⟨d, fun m k N hm hk => ?_, hd0⟩
      rw [Lp.edist_toLp_toLp]
      exact hFd N m k hm hk
    obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨G, Lp.aestronglyMeasurable G, ?_⟩
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hG).congr fun m => ?_
    exact eLpNorm_congr_ae ((hF m).coeFn_toLp.sub (ae_eq_refl _))
  obtain ⟨GA, hGA, hlimA⟩ := hcau A hAm fun N m k hm hk => (hdiff N m k hm hk).1
  obtain ⟨GB, hGB, hlimB⟩ := hcau B hBm fun N m k hm hk => (hdiff N m k hm hk).2
  have hTA := fun (L : Set ℂ) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) =>
    tendsto_integral_smul_of_eLpNorm hνL hAc hGA hlimA hL hLU
  have hTB := fun (L : Set ℂ) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) =>
    tendsto_integral_smul_of_eLpNorm hνL hBc hGB hlimB hL hLU
  have hloc : ∀ G : ℂ → V, (∀ L, IsCompact L → L ⊆ upperHalfPlaneSet → IntegrableOn G L) →
      LocallyIntegrableOn G upperHalfPlaneSet := fun G hG x hx => by
    obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_between (isCompact_singleton (x := x))
      isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hx)
    exact ⟨L, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hxL rfl)), hG L hL hLU⟩
  have hmain : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ upperHalfPlaneSet →
      ∀ v : V, (∫ z, inner ℂ v (GA z) * wirtingerBar ψ z) = 0 ∧
        (∫ z, inner ℂ v (GB z) * wirtinger ψ z) = 0 := by
    intro ψ hψ hψc hψU v
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top :
        ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    set φ : ℂ → V := fun z => conj (ψ z) • v with hφ
    have hφs : ContDiff ℝ ∞ φ := (Complex.conjCLE.contDiff.comp hψ).smul contDiff_const
    have hφsupp : tsupport φ ⊆ tsupport ψ :=
      closure_mono fun z (hz : conj (ψ z) • v ≠ 0) (hn : ψ z = 0) => hz (by simp [hn])
    have hφc : HasCompactSupport φ := hψc.of_isClosed_subset (isClosed_tsupport _) hφsupp
    obtain ⟨hu, hus⟩ := h.isAffineEquivariant_periodize (R := R) hφs hφc (hφsupp.trans hψU)
    set u := periodize ι fun γ w => R γ⁻¹ (φ w)
    have hw : Continuous (wirtinger ψ) ∧ Continuous (wirtingerBar ψ) :=
      ⟨(contDiff_wirtinger hψ).1.continuous, (contDiff_wirtinger hψ).2.continuous⟩
    have hws : tsupport (wirtinger ψ) ⊆ tsupport ψ ∧ tsupport (wirtingerBar ψ) ⊆ tsupport ψ :=
      ⟨closure_minimal (fun x (hx : wirtinger ψ x ≠ 0) => by_contra fun h' =>
        hx (wirtinger_of_notMem_tsupport h').1) (isClosed_tsupport _),
      closure_minimal (fun x (hx : wirtingerBar ψ x ≠ 0) => by_contra fun h' =>
        hx (wirtinger_of_notMem_tsupport h').2) (isClosed_tsupport _)⟩
    have hLU := hψU
    -- the scalar limits
    have hclA : ∀ w : ℂ → ℂ, Continuous w → tsupport w ⊆ tsupport ψ →
        Tendsto (fun m => ∫ z, inner ℂ v (A m z) * w z) atTop
          (𝓝 (∫ z, inner ℂ v (GA z) * w z)) ∧
        Tendsto (fun m => ∫ z, inner ℂ v (B m z) * w z) atTop
          (𝓝 (∫ z, inner ℂ v (GB z) * w z)) := by
      intro w hwc hws
      have hbnd : ∀ G : ℂ → V, IntegrableOn G (tsupport ψ) →
          inner ℂ v (∫ z, w z • G z) = ∫ z, inner ℂ v (G z) * w z := fun G hG => by
        have hi : Integrable fun z => w z • G z := by
          refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ)
            fun z hz => hws (subset_tsupport _ fun hn => hz (by simp [hn]))).1 ?_
          exact (hG.continuousOn_smul hwc.continuousOn hψc.isCompact :
            IntegrableOn (fun z => w z • G z) (tsupport ψ))
        rw [← innerSL_apply_apply (𝕜 := ℂ), ← (innerSL ℂ v).integral_comp_comm hi]
        exact integral_congr_ae (Eventually.of_forall fun z => by
          simp [mul_comm])
      obtain ⟨hiA, -, htA⟩ := hTA _ hψc.isCompact hLU
      obtain ⟨hiB, -, htB⟩ := hTB _ hψc.isCompact hLU
      have hA' := ((innerSL ℂ v).continuous.tendsto _).comp (htA w hwc hws)
      have hB' := ((innerSL ℂ v).continuous.tendsto _).comp (htB w hwc hws)
      simp only [Function.comp_def, innerSL_apply_apply] at hA' hB'
      rw [hbnd _ hiA] at hA'
      rw [hbnd _ hiB] at hB'
      exact ⟨hA'.congr fun m => hbnd _ (((hAc m).mono hLU).integrableOn_compact hψc.isCompact),
        hB'.congr fun m => hbnd _ (((hBc m).mono hLU).integrableOn_compact hψc.isCompact)⟩
    -- closedness
    have hclosed : ∀ m, ∫ z, inner ℂ v (B m z) * wirtinger ψ z =
        ∫ z, inner ℂ v (A m z) * wirtingerBar ψ z := by
      intro m
      set G : ℂ → ℂ := fun z => inner ℂ v (P m z) with hG
      have hGd : ContDiffOn ℝ 1 G upperHalfPlaneSet :=
        ((innerSL ℂ v).restrictScalars ℝ).contDiff.comp_contDiffOn (hP m).2
      have e := integral_wirtinger_mul_wirtingerBar isOpen_upperHalfPlaneSet hGd hψ2 hψc hψU
      have hval : ∀ z ∈ upperHalfPlaneSet, wirtinger G z = inner ℂ v (A m z) ∧
          wirtingerBar G z = inner ℂ v (B m z) := fun z hz => by
        have h' := dz_clm (innerSL ℂ v)
          (((hP m).2.differentiableOn one_ne_zero).differentiableAt
              (isOpen_upperHalfPlaneSet.mem_nhds hz))
        rw [dz_eq_wirtinger, dzbar_eq_wirtingerBar] at h'
        exact h'
      refine Eq.trans ?_ (e.trans ?_) <;>
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      · by_cases hz : z ∈ upperHalfPlaneSet
        · simp only [(hval z hz).2]
        · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hψU (hws.1 hm))]
      · by_cases hz : z ∈ upperHalfPlaneSet
        · simp only [(hval z hz).1]
        · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hψU (hws.2 hm))]
    -- orthogonality
    have horth : Tendsto (fun m => (∫ z, inner ℂ v (A m z) * wirtingerBar ψ z) +
        ∫ z, inner ℂ v (B m z) * wirtinger ψ z) atTop (𝓝 0) := by
      have hbound : ∀ m, ‖∫ z, χ z • formPairing (P m) u z‖ ≤
          Real.sqrt (1 / ((m : ℝ) + 1)) * (1 + energy χ u) := fun m =>
        norm_pairing_le hχ.continuous hχc hχU hχ0 (hP m) ⟨hu, hus.of_le (by norm_num)⟩ (hδpos m)
          (hmin m)
      have h0 : Tendsto (fun m : ℕ => Real.sqrt (1 / ((m : ℝ) + 1)) * (1 + energy χ u)) atTop
          (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (1 + energy χ u)
      have hpair := squeeze_zero_norm hbound h0
      have hconj := ((Complex.continuous_conj.tendsto _).comp hpair)
      rw [map_zero] at hconj
      refine hconj.congr fun m => ?_
      simp only [Function.comp_apply, u]
      rw [integral_pairing_periodize h hχ.continuous hχc hχU hχ1 (hP m).1 (hP m).2 hφs hφc
        (hφsupp.trans hψU), ← integral_conj]
      have hi1 : Integrable fun z => inner ℂ v (A m z) * wirtingerBar ψ z :=
        integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet
          (((innerSL ℂ v).continuous.comp_continuousOn (hAc m))) hw.2
          (hψc.of_isClosed_subset (isClosed_tsupport _) hws.2) (hws.2.trans hψU)
      have hi2 : Integrable fun z => inner ℂ v (B m z) * wirtinger ψ z :=
        integrable_mul_of_tsupport_subset isOpen_upperHalfPlaneSet
          (((innerSL ℂ v).continuous.comp_continuousOn (hBc m))) hw.1
          (hψc.of_isClosed_subset (isClosed_tsupport _) hws.1) (hws.1.trans hψU)
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have hdiffψ : DifferentiableAt ℝ ψ z := (hψ.differentiable (by simp)).differentiableAt
      have hc1 := dz_smul_vec v (φ := fun z => conj (ψ z))
        (Complex.conjCLE.differentiableAt.comp z hdiffψ)
      obtain ⟨hq1, hq2⟩ := wirtinger_conj hdiffψ
      simp only [formPairing, hφ, hc1.1, hc1.2, hq1, hq2, inner_smul_right, map_add, map_mul,
        conj_conj, inner_conj_symm, hA, hB]
      ring
    have hzero : (∫ z, inner ℂ v (GA z) * wirtingerBar ψ z) +
        (∫ z, inner ℂ v (GB z) * wirtinger ψ z) = 0 :=
      tendsto_nhds_unique ((hclA _ hw.2 hws.2).1.add (hclA _ hw.1 hws.1).2) horth
    have heq : (∫ z, inner ℂ v (GB z) * wirtinger ψ z) =
        ∫ z, inner ℂ v (GA z) * wirtingerBar ψ z :=
      tendsto_nhds_unique (hclA _ hw.1 hws.1).2
        ((hclA _ hw.2 hws.2).1.congr fun m => (hclosed m).symm)
    rw [heq, ← two_mul] at hzero
    have hA0 : (∫ z, inner ℂ v (GA z) * wirtingerBar ψ z) = 0 :=
      (mul_eq_zero.1 hzero).resolve_left two_ne_zero
    exact ⟨hA0, heq.trans hA0⟩
  have hweyl : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ upperHalfPlaneSet →
      ∀ v : V, (∫ z, inner ℂ v (GA z) * wirtingerBar ψ z) = 0 ∧
        (∫ z, inner ℂ (GB z) v * wirtingerBar ψ z) = 0 := by
    intro ψ hψ hψc hψU v
    refine ⟨(hmain ψ hψ hψc hψU v).1, ?_⟩
    have hsupp : tsupport (fun z => conj (ψ z)) ⊆ tsupport ψ :=
      closure_mono fun z (hz : conj (ψ z) ≠ 0) (hn : ψ z = 0) => hz (by simp [hn])
    have h2 := congrArg (starRingEnd ℂ) ((hmain (fun z => conj (ψ z))
      (Complex.conjCLE.contDiff.comp hψ) (hψc.of_isClosed_subset (isClosed_tsupport _) hsupp)
      (hsupp.trans hψU) v).2)
    rw [map_zero, ← integral_conj] at h2
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h2
    have hd := (hψ.differentiable (by simp)).differentiableAt (x := z)
    simp only [map_mul, (wirtinger_conj hd).1, conj_conj, inner_conj_symm]
  obtain ⟨Q, hQ, hQh, hQa, hAQ, hBQ⟩ := exists_harmonic_primitive
    (hloc GA fun L hL hLU => (hTA L hL hLU).1) (hloc GB fun L hL hLU => (hTB L hL hLU).1) hweyl
  have hQ1 : ContDiffOn ℝ 1 Q upperHalfPlaneSet := hQ.of_le (by simp)
  set D : ℕ → ℂ → V := fun m w => P m w + (-1 : ℂ) • Q w with hDdef
  have hD : ∀ m, ContDiffOn ℝ 1 (D m) upperHalfPlaneSet := fun m =>
    (hP m).2.add (hQ1.const_smul (-1 : ℂ))
  -- the differentials of the differences tend to zero on compact sets
  have hDt : ∀ K, IsCompact K → K ⊆ upperHalfPlaneSet →
      Tendsto (fun m => ∫ w in K, ‖fderiv ℝ (D m) w‖) atTop (𝓝 0) := by
    intro K hK hKU
    have hne : ∀ (F : ℕ → ℂ → V) (G G' : ℂ → V), (∀ m, ContinuousOn (F m) upperHalfPlaneSet) →
        ContinuousOn G' upperHalfPlaneSet → G =ᵐ[volume.restrict upperHalfPlaneSet] G' →
        Tendsto (fun m => ∫⁻ z in K, ‖F m z - G z‖ₑ) atTop (𝓝 0) →
        Tendsto (fun m => ∫ w in K, ‖F m w - G' w‖) atTop (𝓝 0) := by
      intro F G G' hF hG' hGG' ht
      refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).congr fun m => ?_
      have e := integral_norm_eq_lintegral_enorm (f := fun w => F m w - G' w)
        ((((hF m).sub hG').mono hKU).aestronglyMeasurable hK.measurableSet (μ := volume))
      rw [e, Function.comp_apply]
      refine congrArg ENNReal.toReal (lintegral_congr_ae ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU hGG'] with z hz
      rw [hz]
    have hcd := continuousOn_dz isOpen_upperHalfPlaneSet hQ1
    have hsum := (hne A GA (dz Q) hAc hcd.1 hAQ (hTA K hK hKU).2.1).add
      (hne B GB (dzbar Q) hBc hcd.2 hBQ (hTB K hK hKU).2.1)
    rw [add_zero] at hsum
    refine squeeze_zero (fun m => integral_nonneg fun w => norm_nonneg _) (fun m => ?_) hsum
    have hiA : IntegrableOn (fun w => ‖A m w - dz Q w‖) K :=
      (((hAc m).sub hcd.1).norm.mono hKU).integrableOn_compact hK
    have hiB : IntegrableOn (fun w => ‖B m w - dzbar Q w‖) K :=
      (((hBc m).sub hcd.2).norm.mono hKU).integrableOn_compact hK
    rw [← integral_add hiA hiB]
    refine setIntegral_mono_on ((((hD m).continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet
      le_rfl).norm.mono hKU).integrableOn_compact hK) (hiA.add hiB) hK.measurableSet fun w hw => ?_
    refine (norm_fderiv_le_dz _ _).trans (le_of_eq ?_)
    obtain ⟨e1, e2⟩ := dz_add_smul (hP m).2 hQ1 (-1) (hKU hw)
    rw [hA, hB, hDdef, e1, e2]
    simp [sub_eq_add_neg]
  -- a test function of integral one
  have hpos : 0 < ∫ z, χ z := by
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, χ z₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 := hχ1 I (by simp [upperHalfPlaneSet])
      simp [periodize, hall] at h1
    exact hχ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hχc (fun z => hχ0 z) hz₀
  set χ1 : ℂ → ℂ := fun z => ((χ z / ∫ w, χ w : ℝ) : ℂ) with hχ1def
  have hχ1c : Continuous χ1 := continuous_ofReal.comp (hχ.continuous.div_const _)
  have hχ1supp : tsupport χ1 ⊆ tsupport χ :=
    closure_mono fun z (hz : χ1 z ≠ 0) (hn : χ z = 0) => hz (by simp [hχ1def, hn])
  have hχ1cs : HasCompactSupport χ1 := hχc.of_isClosed_subset (isClosed_tsupport _) hχ1supp
  have hχ1U := hχ1supp.trans hχU
  have hχ1int : ∫ z, χ1 z = 1 := by
    rw [hχ1def, integral_complex_ofReal, integral_div, div_self hpos.ne', ofReal_one]
  set X : ℕ → V := fun m => ∫ z, χ1 z • D m z with hX
  have hint : ∀ (G : ℂ → V) (f : ℂ → ℂ), ContinuousOn G upperHalfPlaneSet → Continuous f →
      HasCompactSupport f → tsupport f ⊆ upperHalfPlaneSet → Integrable fun z => f z • G z :=
    fun G f hG hf hfc hfU => Continuous.integrable_of_hasCompactSupport
      (ContinuousOn.continuous_of_tsupport_subset (hf.continuousOn.smul hG) isOpen_upperHalfPlaneSet
        ((tsupport_smul_subset_left f G).trans hfU)) hfc.smul_right
  -- modulo constants the differences tend to zero
  have hmean : ∀ f : ℂ → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ upperHalfPlaneSet →
      Tendsto (fun m => (∫ z, f z • D m z) - (∫ z, f z) • X m) atTop (𝓝 0) := by
    intro f hf hfc hfU
    obtain ⟨K, hK, hKc, hKU, hsub⟩ := exists_convex_compact (hfc.isCompact.union hχ1cs)
      (union_subset hfU hχ1U)
    obtain ⟨C, hC⟩ := exists_norm_integral_smul_sub_le (V := V) hK hKc hf hχ1c
      (subset_union_left.trans hsub) (subset_union_right.trans hsub)
    refine squeeze_zero_norm (fun m => ?_) (by simpa using (hDt K hK hKU).const_mul C)
    have h1 := hC _ _ isOpen_upperHalfPlaneSet hKU (hD m)
    rwa [hχ1int, one_smul] at h1
  -- the defect of equivariance is a constant
  set δ : Γ → ℂ → V := fun γ z => Q (moebius (ι γ) z) - R γ (Q z) - c γ with hδ
  have hδD : ∀ γ m, ∀ z ∈ upperHalfPlaneSet, δ γ z = R γ (D m z) - D m (moebius (ι γ) z) :=
    fun γ m z hz => by
      simp only [hδ, hDdef, (hP m).1 γ z hz, map_add, neg_one_smul, map_neg]
      abel
  have hδc : ∀ γ, ContinuousOn (δ γ) upperHalfPlaneSet := fun γ =>
    ((hQ1.continuousOn.comp (contDiffOn_moebius _).continuousOn
      fun z hz => moebius_mem _ hz).sub ((R γ).continuous.comp_continuousOn hQ1.continuousOn)).sub
      continuousOn_const
  have hlim : ∀ γ (f : ℂ → ℂ), Continuous f → HasCompactSupport f → tsupport f ⊆ upperHalfPlaneSet →
      Tendsto (fun m => (∫ z, f z) • (R γ (X m) - X m)) atTop (𝓝 (∫ z, f z • δ γ z)) := by
    intro γ f hf hfc hfU
    obtain ⟨hgc, hgs, hgU, hgint⟩ := transfer_spec (ι γ) hf hfc hfU
    have h1 := (((R γ).continuous.tendsto _).comp (hmean f hf hfc hfU)).sub (hmean _ hgc hgs hgU)
    simp only [map_zero, sub_zero, hgint, Function.comp_def] at h1
    have h2 := tendsto_const_nhds (x := ∫ z, f z • δ γ z) |>.sub h1
    rw [sub_zero] at h2
    refine h2.congr fun m => ?_
    have hmc : ContinuousOn (fun z => D m (moebius (ι γ) z)) upperHalfPlaneSet :=
      (hD m).continuousOn.comp (contDiffOn_moebius _).continuousOn fun z hz => moebius_mem _ hz
    have h3 : ∫ z, f z • δ γ z = R γ (∫ z, f z • D m z) - ∫ z, transfer (ι γ) f z • D m z := by
      have h4 : ∫ z, f z • R γ (D m z) = R γ (∫ z, f z • D m z) := by
        have h5 := (R γ).toContinuousLinearEquiv.integral_comp_comm (μ := volume)
          fun z => f z • D m z
        simpa only [map_smul, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h5
      rw [integral_transfer (ι γ) hfc hfU, ← h4,
        ← integral_sub (hint (fun z => R γ (D m z)) f
          ((R γ).continuous.comp_continuousOn (hD m).continuousOn) hf hfc hfU)
          (hint _ f hmc hf hfc hfU)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ upperHalfPlaneSet
      · simp only [hδD γ m z hz, smul_sub]
      · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hfU hm)]
    rw [h3, map_sub, map_smul, smul_sub]
    abel
  -- the constants are coboundaries
  let T : V →ₗ[ℂ] Γ → V := LinearMap.pi fun γ => (R γ).toLinearEquiv.toLinearMap - LinearMap.id
  set L : Γ → V := fun γ => ∫ z, χ1 z • δ γ z with hL
  have hTX : Tendsto (fun m => T (X m)) atTop (𝓝 L) := tendsto_pi_nhds.2 fun γ => by
    simpa [T, hχ1int, hL] using hlim γ χ1 hχ1c hχ1cs hχ1U
  obtain ⟨X', hX'⟩ : L ∈ LinearMap.range T :=
    (LinearMap.range T).closed_of_finiteDimensional.mem_of_tendsto hTX
      (Eventually.of_forall fun m => LinearMap.mem_range_self T _)
  have hδL : ∀ γ, ∀ z ∈ upperHalfPlaneSet, δ γ z = L γ := by
    intro γ
    have hdc : ContinuousOn (fun z => δ γ z - L γ) upperHalfPlaneSet :=
        (hδc γ).sub continuousOn_const
    have hz : ∀ᵐ z ∂volume, z ∈ upperHalfPlaneSet → δ γ z - L γ = 0 := by
      refine isOpen_upperHalfPlaneSet.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hdc.locallyIntegrableOn isOpen_upperHalfPlaneSet.measurableSet) fun g hg hgc hgU => ?_
      have hfc : Continuous fun z => (g z : ℂ) := continuous_ofReal.comp hg.continuous
      have hfs : tsupport (fun z => (g z : ℂ)) ⊆ tsupport g :=
        closure_mono fun z (hz : (g z : ℂ) ≠ 0) (hn : g z = 0) => hz (by simp [hn])
      have hfcs : HasCompactSupport fun z => (g z : ℂ) :=
        hgc.of_isClosed_subset (isClosed_tsupport _) hfs
      have e1 := hlim γ _ hfc hfcs (hfs.trans hgU)
      have e2 : Tendsto (fun m => (∫ z, (g z : ℂ)) • (R γ (X m) - X m)) atTop
          (𝓝 ((∫ z, (g z : ℂ)) • L γ)) := by
        simpa [T] using (tendsto_pi_nhds.1 hTX γ).const_smul (∫ z, (g z : ℂ))
      have e3 := tendsto_nhds_unique e1 e2
      simp only [← Complex.coe_smul, smul_sub]
      rw [integral_sub (hint _ _ (hδc γ) hfc hfcs (hfs.trans hgU))
        (hint (fun _ => L γ) _ continuousOn_const hfc hfcs (hfs.trans hgU)), e3,
        integral_smul_const, sub_self]
    intro z hzU
    exact sub_eq_zero.1 (Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' isOpen_upperHalfPlaneSet.measurableSet).2 hz) isOpen_upperHalfPlaneSet hdc
      (continuousOn_const (c := (0 : V))) hzU)
  refine ⟨fun z => Q z + X', fun γ z hz => ?_, hQ.add contDiffOn_const, ?_, fun v => ?_⟩
  · have h1 := hδL γ z hz
    rw [← hX'] at h1
    simp only [hδ, T, LinearMap.pi_apply, LinearMap.sub_apply, LinearEquiv.coe_coe,
      LinearMap.id_coe, id_eq, LinearIsometryEquiv.coe_toLinearEquiv, sub_eq_iff_eq_add] at h1
    simp only [h1, map_add]
    abel
  · rwa [show dz (fun z => Q z + X') = dz Q from funext fun z => by simp [dz, fderiv_add_const]]
  · rw [show dzbar (fun z => Q z + X') = dzbar Q from
      funext fun z => by simp [dzbar, fderiv_add_const]]
    exact hQa v

end LowDimensionalTopology.TwistedHodge
