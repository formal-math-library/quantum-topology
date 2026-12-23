/-
The pairing of two classes of flat connections as an integral over the surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Pairing
import Canon.Lemmas.FurtherTheory.Faithful.Marking.SurfaceGroup
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive

/-!
# The pairing of Atiyah and Bott as an integral over the surface

A point `h` of Teichmüller space makes the surface a quotient of the half-plane, and a measurable
set that contains one point of every orbit is a copy of the surface.  The pairing of two classes
is the integral over such a set of the trace of the wedge product of closed forms that represent
them, divided by `8π²`.

## Main results

* `Supplements.setIntegral_eq_integral_cutoff`: an invariant density has the same integral over a
  fundamental domain as over the half-plane with a cut-off.
* `Supplements.exists_surfaceDomain`: there is a measurable set with one point on every orbit.
* `Supplements.atiyahBottPairing_eq_setIntegral`: the pairing is the integral of the wedge product
  of any closed forms in the classes.
-/

open Complex Matrix MeasureTheory Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real UpperHalfPlane

noncomputable section

namespace Supplements

section Unfold

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- **Unfolding**: the integral of an invariant density over a fundamental domain of a cocompact
group is its integral over the half-plane, weighted with a cut-off function. -/
theorem setIntegral_eq_integral_cutoff (h : IsProperCocompact ι) {χ : ℂ → ℝ} (hχ : IsCutoff ι χ)
    {D : Set ℂ} (hD : MeasurableSet D) (hDU : D ⊆ upperHalfPlaneSet)
    (hfund : ∀ z ∈ upperHalfPlaneSet, ∃! γ, moebius (ι γ) z ∈ D) {η : ℂ → ℂ}
    (hη : ContinuousOn η upperHalfPlaneSet)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      ‖deriv (moebius (ι γ)) z‖ ^ 2 • η (moebius (ι γ) z) = η z) :
    ∫ z in D, η z = ∫ z, χ z • η z := by
  have hc := h.countable
  have hU := isOpen_upperHalfPlaneSet.measurableSet
  have hχ0 : ∀ z ∉ upperHalfPlaneSet, χ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)
  set A : Γ → Set ℂ := fun γ => upperHalfPlaneSet ∩ moebius (ι γ) ⁻¹' D with hA
  have hAm : ∀ γ, MeasurableSet (A γ) := fun γ => hU.inter (measurable_moebius _ hD)
  have hAd : Pairwise (Function.onFun Disjoint A) := fun γ δ hne =>
    disjoint_left.2 fun z hz hz' => hne ((hfund z hz.1).unique hz.2 hz'.2)
  have hAU : ⋃ γ, A γ = upperHalfPlaneSet := subset_antisymm
    (iUnion_subset fun γ => inter_subset_left) fun z hz =>
      mem_iUnion.2 ((hfund z hz).exists.imp fun γ hγ => ⟨hz, hγ⟩)
  -- the part of the half-plane that one element moves into the domain
  have hone : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : ℂ → E),
      (∀ γ, ∀ z ∈ upperHalfPlaneSet,
        ‖deriv (moebius (ι γ)) z‖ ^ 2 • θ (moebius (ι γ) z) = θ z) →
      ∀ γ, ∫ z in A γ, χ z • θ z = ∫ w in D, χ (moebius (ι γ)⁻¹ w) • θ w := by
    intro E _ _ θ hθ γ
    have e := setIntegral_comp_moebius (ι γ)
      (D.indicator fun w => χ (moebius (ι γ)⁻¹ w) • θ w)
    rw [setIntegral_indicator hD, inter_eq_right.2 hDU] at e
    rw [← e, hA, ← setIntegral_indicator (measurable_moebius _ hD)]
    refine setIntegral_congr_fun hU fun z hz => ?_
    by_cases hzD : moebius (ι γ) z ∈ D
    · simp only [indicator_of_mem hzD, indicator_of_mem (show z ∈ moebius (ι γ) ⁻¹' D from hzD),
        moebius_inv_moebius _ hz]
      rw [smul_comm, hθ γ z hz]
    · simp only [indicator_of_notMem hzD,
        indicator_of_notMem (show z ∉ moebius (ι γ) ⁻¹' D from hzD), smul_zero]
  have hint : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℂ → E},
      ContinuousOn θ upperHalfPlaneSet → Integrable fun z => χ z • θ z := fun hθ =>
    Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.smul hθ) isOpen_upperHalfPlaneSet
      ((tsupport_smul_subset_left χ _).trans hχ.tsupport_subset)) hχ.hasCompactSupport.smul_right
  have hsum : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (θ : ℂ → E),
      ContinuousOn θ upperHalfPlaneSet → (∀ γ, ∀ z ∈ upperHalfPlaneSet,
        ‖deriv (moebius (ι γ)) z‖ ^ 2 • θ (moebius (ι γ) z) = θ z) →
      HasSum (fun γ => ∫ w in D, χ (moebius (ι γ)⁻¹ w) • θ w) (∫ z, χ z • θ z) := by
    intro E _ _ _ θ hθ hθ'
    have e := hasSum_integral_iUnion hAm hAd (hint hθ).integrableOn
    rw [hAU, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [hχ0 z hz, zero_smul]] at e
    simpa only [hone θ hθ'] using e
  have hFi : ∀ γ, IntegrableOn (fun w => χ (moebius (ι γ)⁻¹ w) • η w) upperHalfPlaneSet :=
    fun γ => (integrableOn_comp_moebius (ι γ)⁻¹ (hint hη).integrableOn).congr_fun (fun z hz => by
      have e := hinv γ⁻¹ z hz
      rw [map_inv] at e
      simp only [smul_comm _ (χ _), e]) hU
  have hnorm := hsum (fun z => ‖η z‖) hη.norm fun γ z hz => by
    rw [← hinv γ z hz, norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  have hD' := hasSum_integral_of_summable_integral_norm (μ := volume.restrict D)
    (fun γ => (hFi γ).mono_set hDU) (hnorm.summable.congr fun γ => integral_congr_ae
      (Eventually.of_forall fun w => by
        simp only [norm_smul, Real.norm_of_nonneg (hχ.nonneg _), smul_eq_mul]))
  rw [(hsum η hη hinv).unique hD']
  refine (setIntegral_congr_fun hD fun w hw => ?_).symm
  obtain ⟨S, hS⟩ := h.exists_finset (isCompact_singleton (x := w)) (by simpa using hDU hw)
    hχ.hasCompactSupport.isCompact hχ.tsupport_subset
  have e : ∑' γ, χ (moebius (ι γ) w) • η w = η w :=
    (tsum_eq_finsum (S.finite_toSet.subset fun γ hγ => hS w rfl γ (subset_tsupport _ fun hn =>
      hγ (by simp [hn])))).trans (hχ.finsum_smul h (hDU hw) (η w))
  rw [← (Equiv.inv Γ).tsum_eq] at e
  simpa using e

/-- **A fundamental domain**: a group that acts freely, properly discontinuously and cocompactly has
a measurable set with one point on every orbit. -/
theorem exists_fundamentalDomain (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    ∃ D : Set ℂ, MeasurableSet D ∧ D ⊆ upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, ∃! γ, moebius (ι γ) z ∈ D := by
  classical
  have hc := h.countable
  have hU := isOpen_upperHalfPlaneSet
  -- a neighbourhood that is moved off itself
  have hloc : ∀ z : upperHalfPlaneSet, ∃ V : Set ℂ, IsOpen V ∧ z.1 ∈ V ∧ V ⊆ upperHalfPlaneSet ∧
      ∀ w ∈ V, ∀ γ, moebius (ι γ) w ∈ V → γ = 1 := by
    rintro ⟨z, hz⟩
    obtain ⟨L, hL, hzL, hLU⟩ := exists_compact_between (isCompact_singleton (x := z)) hU
      (singleton_subset_iff.2 hz)
    obtain ⟨S, hS⟩ := h.exists_finset hL hLU hL hLU
    have hev : ∀ᶠ p in 𝓝 z ×ˢ 𝓝 z, ∀ γ ∈ S, γ ≠ 1 → moebius (ι γ) p.1 ≠ p.2 := by
      refine (Finset.eventually_all S).2 fun γ _ => ?_
      by_cases hγ : γ = 1
      · exact Eventually.of_forall fun _ h1 => absurd hγ h1
      have h1 : Tendsto (fun p : ℂ × ℂ => (moebius (ι γ) p.1, p.2)) (𝓝 z ×ˢ 𝓝 z)
          (𝓝 (moebius (ι γ) z, z)) := by
        rw [nhds_prod_eq]
        exact (((contDiffOn_moebius (ι γ)).continuousOn.continuousAt
          (hU.mem_nhds hz)).tendsto.comp tendsto_fst).prodMk tendsto_snd
      filter_upwards [h1.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
        fun e => hγ (hfree γ z hz e))] with p hp _ using hp
    obtain ⟨t, ht, h2⟩ := eventually_prod_self_iff'.1 hev
    refine ⟨interior (t ∩ L), isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem ht
      (mem_interior_iff_mem_nhds.1 (hzL rfl))), fun w hw => hLU (interior_subset hw).2,
      fun w hw γ hγ => by_contra fun hne => ?_⟩
    exact h2 w (interior_subset hw).1 _ (interior_subset hγ).1 γ
      (hS w (interior_subset hw).2 γ (interior_subset hγ).2) hne rfl
  choose V hVo hVz hVU hV using hloc
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.countable_cover_nhds (α := upperHalfPlaneSet)
    fun z => (hVo z).preimage continuous_subtype_val |>.mem_nhds (hVz z)
  obtain ⟨u, rfl⟩ := hT.exists_eq_range (by
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ (⟨I, by simp⟩ : upperHalfPlaneSet))
    exact ⟨z, hz⟩)
  have hex : ∀ z ∈ upperHalfPlaneSet, ∃ n, ∃ γ, moebius (ι γ) z ∈ V (u n) := fun z hz => by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ (⟨z, hz⟩ : upperHalfPlaneSet))
    exact ⟨n, 1, by rwa [map_one, moebius_one hz]⟩
  refine ⟨⋃ n, V (u n) ∩ ⋂ m : Fin n, ⋂ γ, (moebius (ι γ) ⁻¹' V (u m))ᶜ,
    MeasurableSet.iUnion fun n => (hVo _).measurableSet.inter (MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun γ => (measurable_moebius _ (hVo _).measurableSet).compl),
    iUnion_subset fun n => inter_subset_left.trans (hVU _), fun z hz => ?_⟩
  obtain ⟨γ, hγ⟩ := Nat.find_spec (hex z hz)
  refine ⟨γ, mem_iUnion.2 ⟨_, hγ, mem_iInter₂.2 fun m δ hδ => Nat.find_min (hex z hz) m.2
    ⟨δ * γ, by rwa [map_mul, moebius_mul _ _ hz]⟩⟩, fun δ hδ => ?_⟩
  obtain ⟨n, hn, hn'⟩ := mem_iUnion.1 hδ
  have hmove : ∀ α β, moebius (ι (α * β⁻¹)) (moebius (ι β) z) = moebius (ι α) z := fun α β => by
    rw [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right]
  obtain rfl : Nat.find (hex z hz) = n := by
    refine (Nat.find_min' (hex z hz) ⟨δ, hn⟩).eq_of_not_lt fun hlt => ?_
    exact mem_iInter₂.1 hn' ⟨_, hlt⟩ (γ * δ⁻¹) (by rwa [mem_preimage, hmove])
  exact mul_inv_eq_one.1 (hV _ _ hγ (δ * γ⁻¹) (by rwa [hmove]))

end Unfold

section Surface

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}

/-- A point of Teichmüller space factors through the surface group. -/
theorem markingHom_toSurfaceGroup (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (y : SurfaceGroupExtension g) :
    markingHom h (SurfaceGroupExtension.toSurfaceGroup g y) = h y := by
  refine DFunLike.congr_fun (f := (markingHom h).comp (SurfaceGroupExtension.toSurfaceGroup g))
    (PresentedGroup.ext fun o => ?_) y
  rcases o with _ | x
  · refine Eq.trans ?_ hh.1.symm
    simp [SurfaceGroupExtension.toSurfaceGroup]
  · simp [SurfaceGroupExtension.toSurfaceGroup, markingHom_of hg hh, markedGenerator]

/-- A set has one point on every orbit of a point of Teichmüller space when one element of the
surface group moves each point into it. -/
theorem existsUnique_smul_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {D : Set ℂ} (z : ℍ) :
    (∃! w : ℍ, (w : ℂ) ∈ D ∧ ∃ y, h y • z = w) ↔ ∃! γ, moebius (markingHom h γ) z ∈ D := by
  have hfree : ∀ γ δ, moebius (markingHom h γ) z = moebius (markingHom h δ) z → γ = δ :=
    fun γ δ e => inv_mul_eq_one.1 (eq_one_of_moebius_eq_self (isProperCocompact_markingHom hg hh)
      (fun _ => isOfFinOrder_relatorGroup hg) z.im_pos (by
        rw [map_mul, moebius_mul _ _ z.im_pos, ← e, map_inv, moebius_inv_moebius _ z.im_pos]))
  have hval : ∀ y, moebius (markingHom h (SurfaceGroupExtension.toSurfaceGroup g y)) z =
      ((h y • z : ℍ) : ℂ) := fun y => by rw [markingHom_toSurfaceGroup hg hh, moebius_coe]
  constructor
  · rintro ⟨_, ⟨hw, y, rfl⟩, huniq⟩
    refine ⟨_, (hval y).symm ▸ hw, fun δ hδ => hfree _ _ ?_⟩
    obtain ⟨y', rfl⟩ := Marking.toSurfaceGroup_surjective g δ
    rw [hval, hval, huniq _ ⟨(hval y') ▸ hδ, y', rfl⟩]
  · rintro ⟨γ, hγ, huniq⟩
    obtain ⟨y, rfl⟩ := Marking.toSurfaceGroup_surjective g γ
    refine ⟨h y • z, ⟨(hval y) ▸ hγ, y, rfl⟩, ?_⟩
    rintro _ ⟨hw, y', rfl⟩
    refine UpperHalfPlane.ext ?_
    rw [← hval, ← hval, huniq (SurfaceGroupExtension.toSurfaceGroup g y') (by
      beta_reduce
      rwa [hval])]

/-- **A copy of the surface in the half-plane**: a measurable set with one point on every orbit of a
point of Teichmüller space. -/
theorem exists_surfaceDomain (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) :
    ∃ D : Set ℂ, MeasurableSet D ∧ D ⊆ {z | 0 < z.im} ∧
      ∀ z : ℍ, ∃! w : ℍ, (w : ℂ) ∈ D ∧ ∃ y, h y • z = w := by
  obtain ⟨D, hD, hDU, hfund⟩ := exists_fundamentalDomain (isProperCocompact_markingHom hg hh)
    fun γ z hz => eq_one_of_moebius_eq_self (isProperCocompact_markingHom hg hh)
      (fun _ => isOfFinOrder_relatorGroup hg) hz
  exact ⟨D, hD, hDU, fun z => (existsUnique_smul_iff hg hh z).2 (hfund z z.im_pos)⟩

/-- **The pairing of Atiyah and Bott is an integral over the surface**: a closed form with values in
the adjoint bundle is the differential of a map of the half-plane that has the periods of a cocycle,
and the pairing of two cocycles is the integral of the trace of the wedge product of such forms,
divided by `8π²`. -/
theorem atiyahBottPairing_eq_setIntegral (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {c c' : ρ.tangentCocycles} {P Q : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hPd : ContDiffOn ℝ 2 P {z | 0 < z.im}) (hQd : ContDiffOn ℝ 2 Q {z | 0 < z.im})
    (hP : ∀ x, ∀ z : ℍ, P (markedGenerator h x • z : ℍ) =
      toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z))
    (hQ : ∀ x, ∀ z : ℍ, Q (markedGenerator h x • z : ℍ) =
      toVec (c'.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (Q z))
    {D : Set ℂ} (hD : MeasurableSet D) (hDU : D ⊆ {z | 0 < z.im})
    (hfund : ∀ z : ℍ, ∃! w : ℍ, (w : ℂ) ∈ D ∧ ∃ y, h y • z = w) :
    atiyahBottPairing c c' = 1 / (8 * π ^ 2) * ∫ z in D,
      (Matrix.trace (toVec.symm (fderiv ℝ P z 1) * toVec.symm (fderiv ℝ Q z I) -
        toVec.symm (fderiv ℝ P z I) * toVec.symm (fderiv ℝ Q z 1))).re := by
  have hpc := isProperCocompact_markingHom hg hh
  have hι := markingHom_of hg hh
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hpc.exists_cutoff
  have hχ : IsCutoff (markingHom h) χ := ⟨h1, h2, h3, h4, h5⟩
  have hmove : ∀ {c : ρ.tangentCocycles} {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)},
      (∀ x, ∀ z : ℍ, P (markedGenerator h x • z : ℍ) =
        toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z)) →
      ∀ x, ∀ z ∈ upperHalfPlaneSet, P (moebius (markingHom h (PresentedGroup.of x)) z) =
        toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z) :=
    fun hP x z hz => by
      rw [hι, show z = ((⟨z, hz⟩ : ℍ) : ℂ) from rfl, moebius_coe, hP]
  have haff : ∀ {c : ρ.tangentCocycles} {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)},
      (∀ x, ∀ z : ℍ, P (markedGenerator h x • z : ℍ) =
        toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z)) →
      IsAffineEquivariant (markingHom h) (adjointRep ρ) (surfaceCocycle c.1) P :=
        fun hP γ z hz => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    rw [surfaceCocycle_mk]
    exact moebius_mk_eq (hmove hP) w z hz
  have key := atiyahBottPairing_eq_integral_crossDensity hg hh hι hpc hχ hPd hQd (hmove hP)
    (hmove hQ)
  have hcast := setIntegral_eq_integral_cutoff hpc hχ hD hDU
    (fun z hz => (existsUnique_smul_iff hg hh ⟨z, hz⟩).1 (hfund ⟨z, hz⟩))
    (contDiffOn_crossDensity (B := vecTracePairing n) hPd hQd).continuousOn fun γ z hz =>
      real_smul.trans (movedDensity_crossDensity (haff hP) (haff hQ) (hPd.of_le one_le_two)
        (hQd.of_le one_le_two) (fun γ x y => congrArg re (trace_adjointRep γ x y)) γ hz)
  simp only [real_smul, ← ofReal_mul, integral_complex_ofReal, ofReal_inj] at hcast
  rw [← hcast] at key
  have e : ∀ z, (Matrix.trace (toVec.symm (fderiv ℝ P z 1) * toVec.symm (fderiv ℝ Q z I) -
      toVec.symm (fderiv ℝ P z I) * toVec.symm (fderiv ℝ Q z 1))).re =
        crossDensity (vecTracePairing n) P Q z := fun z => by
    rw [Matrix.trace_sub, sub_re]
    rfl
  simp only [e]
  field_simp
  linarith

end Surface

end Supplements
