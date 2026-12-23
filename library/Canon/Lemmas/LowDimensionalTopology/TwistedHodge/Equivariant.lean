/-
Maps of the half-plane that are equivariant for an affine action, and their energy.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action

/-!
# Equivariant maps and their energy

For a unitary representation `R` and a cocycle `c` of a cocompact group of Moebius transformations
an equivariant map `P` has `P (γ z) = c γ + R γ (P z)`.  Its differential is an invariant form, the
pairing of two of them is unfolded against test functions, and an equivariant map of zero cocycle
whose differential is of types holomorphic and antiholomorphic is constant.

## Main results

* `LowDimensionalTopology.TwistedHodge.integral_pairing_periodize`: unfolding of the pairing.
* `LowDimensionalTopology.TwistedHodge.harmonic_coboundary_eq_zero`: harmonic forms with exact periods vanish.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal MatrixGroups

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {Γ : Type*} [Group Γ] (ι : Γ →* SL(2, ℝ)) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] (R : Γ →* (V ≃ₗᵢ[ℂ] V))

/-- A map of the half-plane that is equivariant for the affine action of a cocycle. -/
def IsAffineEquivariant (c : Γ → V) (P : ℂ → V) : Prop :=
  ∀ γ, ∀ z ∈ upperHalfPlaneSet, P (moebius (ι γ) z) = c γ + R γ (P z)

/-- The pairing of the differentials of two maps at a point. -/
def formPairing (P P' : ℂ → V) (z : ℂ) : ℂ :=
  inner ℂ (dz P z) (dz P' z) + inner ℂ (dzbar P z) (dzbar P' z)

variable {ι R} {c c' : Γ → V} {P P' : ℂ → V}

/-- A unitary map preserves the inner product of a point with a preimage. -/
theorem inner_symm_apply (γ : Γ) (x y : V) : inner ℂ x (R γ⁻¹ y) = inner ℂ (R γ x) y := by
  conv_rhs => rw [show y = R γ (R γ⁻¹ y) by
    rw [← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.mul_def, ← map_mul,
      mul_inv_cancel, map_one]; rfl]
  rw [LinearIsometryEquiv.inner_map_map]

/-- **The differential of an equivariant map is an invariant form.** -/
theorem IsAffineEquivariant.dz_moebius (hP : IsAffineEquivariant ι R c P)
    (hd : ContDiffOn ℝ 1 P upperHalfPlaneSet) (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    deriv (moebius (ι γ)) z • dz P (moebius (ι γ) z) = R γ (dz P z) ∧
      conj (deriv (moebius (ι γ)) z) • dzbar P (moebius (ι γ) z) = R γ (dzbar P z) := by
  have hdiff : ∀ w ∈ upperHalfPlaneSet, DifferentiableAt ℝ P w := fun w hw =>
    (hd.differentiableOn one_ne_zero).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have e := dz_congr (f := P ∘ moebius (ι γ)) (g := fun w => c γ + R γ (P w)) (z := z)
    (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun w hw => hP γ w hw)
  have h := dz_comp (hdiff _ (moebius_mem _ hz)) (differentiableAt_moebius (ι γ) hz)
  let L : V →L[ℂ] V := (R γ).toLinearIsometry.toContinuousLinearMap
  have h2 := dz_eq_of_hasFDerivAt (f := fun w => c γ + L (P w)) (z := z)
    (((L.restrictScalars ℝ).hasFDerivAt.comp z (hdiff z hz).hasFDerivAt).const_add (c γ))
    (a := L (dz P z)) (b := L (dzbar P z)) fun v => by
      simp [fderiv_apply_eq_dz, map_add, map_smul]
  exact ⟨h.1.symm.trans (e.1.trans h2.1), h.2.symm.trans (e.2.trans h2.2)⟩

/-- The pairing is continuous on the half-plane. -/
theorem continuousOn_formPairing (hd : ContDiffOn ℝ 1 P upperHalfPlaneSet)
    (hd' : ContDiffOn ℝ 1 P' upperHalfPlaneSet) :
      ContinuousOn (formPairing P P') upperHalfPlaneSet :=
  ((continuousOn_dz isOpen_upperHalfPlaneSet hd).1.inner
    (continuousOn_dz isOpen_upperHalfPlaneSet hd').1).add
    ((continuousOn_dz isOpen_upperHalfPlaneSet hd).2.inner
        (continuousOn_dz isOpen_upperHalfPlaneSet hd').2)

/-- The pairing of a map with itself is the square norm of its differential. -/
theorem formPairing_self (P : ℂ → V) (z : ℂ) :
    formPairing P P z = ((‖dz P z‖ ^ 2 + ‖dzbar P z‖ ^ 2 : ℝ) : ℂ) := by
  simp [formPairing, inner_self_eq_norm_sq_to_K]

/-- The pairing over a cut-off is integrable. -/
theorem integrable_formPairing {χ : ℂ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ upperHalfPlaneSet) (hd : ContDiffOn ℝ 1 P upperHalfPlaneSet)
    (hd' : ContDiffOn ℝ 1 P' upperHalfPlaneSet) : Integrable fun z => χ z • formPairing P P' z :=
  Continuous.integrable_of_hasCompactSupport
    (ContinuousOn.continuous_of_tsupport_subset
      (hχ.continuousOn.smul (continuousOn_formPairing hd hd')) isOpen_upperHalfPlaneSet
      ((tsupport_smul_subset_left _ _).trans hχU)) hχc.smul_right

variable [CompleteSpace V]

omit [CompleteSpace V] in
/-- The equivariant sum of the translates of a test function. -/
theorem IsProperCocompact.isAffineEquivariant_periodize (h : IsProperCocompact ι) {φ : ℂ → V}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ upperHalfPlaneSet) :
    IsAffineEquivariant ι R 0 (periodize ι fun γ w => R γ⁻¹ (φ w)) ∧
      ContDiffOn ℝ ∞ (periodize ι fun γ w => R γ⁻¹ (φ w)) upperHalfPlaneSet := by
  refine ⟨fun δ z hz => ?_, h.contDiffOn_periodize hc.isCompact hU le_rfl (fun γ => ?_) fun γ => ?_⟩
  · rw [periodize_moebius _ _ hz, Pi.zero_apply, zero_add, periodize, periodize]
    obtain ⟨S, hS, -⟩ := h.exists_finset_periodize (V := V) hc.isCompact hU hz
    have hsupp : ∀ L : Γ → V →ₗ[ℂ] V,
        Function.support (fun γ => L γ (φ (moebius (ι γ) z))) ⊆ S := fun L γ hγ =>
      hS γ (subset_tsupport _ fun hn => hγ (by simp [hn]))
    refine ((finsum_eq_sum_of_support_subset _
      (hsupp fun γ => (R (γ * δ⁻¹)⁻¹).toLinearEquiv.toLinearMap)).trans ?_).trans (congrArg (R δ)
      (finsum_eq_sum_of_support_subset _ (hsupp fun γ => (R γ⁻¹).toLinearEquiv.toLinearMap)).symm)
    rw [map_sum]
    exact Finset.sum_congr rfl fun γ _ => by simp [mul_inv_rev]
  · exact ((R γ⁻¹).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hφ
  · exact closure_mono fun w hw hn => hw (by simp [hn])

omit [CompleteSpace V] in
/-- **Unfolding of the pairing**: against the sum of the translates of a test function it is the
pairing with the test function over the whole half-plane. -/
theorem integral_pairing_periodize (h : IsProperCocompact ι) {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ upperHalfPlaneSet)
    (hχ1 : ∀ z ∈ upperHalfPlaneSet, periodize ι (fun _ => fun w => (χ w : ℂ)) z = 1)
    (hP : IsAffineEquivariant ι R c P) (hd : ContDiffOn ℝ 1 P upperHalfPlaneSet) {φ : ℂ → V}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ upperHalfPlaneSet) :
    ∫ z, χ z • formPairing P (periodize ι fun γ w => R γ⁻¹ (φ w)) z = ∫ z, formPairing P φ z := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hts : tsupport (fun z => formPairing P φ z) ⊆ tsupport φ :=
    closure_minimal (fun z (hz : formPairing P φ z ≠ 0) => by_contra fun hn => hz (by
      simp [formPairing, dz_of_notMem_tsupport hn])) (isClosed_tsupport φ)
  have hq : Continuous fun z => formPairing P φ z :=
    ContinuousOn.continuous_of_tsupport_subset (continuousOn_formPairing hd h1.contDiffOn)
      isOpen_upperHalfPlaneSet (hts.trans hU)
  rw [← h.integral_cutoff_periodize hχ hχc hχU hχ1 hq
    (hc.of_isClosed_subset (isClosed_tsupport _) hts) (hts.trans hU)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : χ z = 0
  · simp [hz]
  have hzU := hχU (subset_tsupport _ hz)
  simp only
  congr 1
  obtain ⟨S, hS, -⟩ := h.exists_finset_periodize (V := V) hc.isCompact hU hzU
  have hs : ∀ γ, tsupport (fun w => R γ⁻¹ (φ w)) ⊆ tsupport φ := fun γ =>
    closure_mono fun w hw hn => hw (by simp [hn])
  obtain ⟨e1, e2⟩ := h.dz_periodize (Φ := fun γ w => R γ⁻¹ (φ w)) hc.isCompact hU (fun γ =>
    ((R γ⁻¹).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp h1) hs hzU
  have h0 : ∀ γ ∉ S, moebius (ι γ) z ∉ tsupport φ := fun γ hγ hm => hγ (hS γ hm)
  rw [formPairing, e1, e2,
    finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => by_contra fun hn => hγ (by
      simp only [(dz_of_notMem_tsupport fun hm => h0 γ hn (hs γ hm)).1, smul_zero]),
    finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => by_contra fun hn => hγ (by
      simp only [(dz_of_notMem_tsupport fun hm => h0 γ hn (hs γ hm)).2, smul_zero]),
    finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => by_contra fun hn => hγ (by
      simp [formPairing, dz_of_notMem_tsupport (h0 γ hn)]),
    inner_sum, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  obtain ⟨a1, a2⟩ := hP.dz_moebius hd γ hzU
  have hlin := dz_clm (R γ⁻¹).toLinearIsometry.toContinuousLinearMap
    ((h1.differentiable one_ne_zero) (moebius (ι γ) z))
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    at hlin
  rw [hlin.1, hlin.2, ← map_smul, ← map_smul, inner_symm_apply, inner_symm_apply, ← a1, ← a2,
    formPairing, Complex.real_smul, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self]
  simp only [inner_smul_left, inner_smul_right, conj_conj]
  ring

/-- A holomorphic function has no `∂̄`, and is smooth. -/
theorem dzbar_eq_zero_of_differentiableOn {A : ℂ → V}
    (hA : DifferentiableOn ℂ A upperHalfPlaneSet) :
    ContDiffOn ℝ 1 A upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet, dzbar A z = 0 :=
  ⟨((hA.analyticOnNhd isOpen_upperHalfPlaneSet).contDiffOn
    isOpen_upperHalfPlaneSet.uniqueDiffOn).restrict_scalars ℝ,
    fun z hz => (dz_eq_of_hasFDerivAt
      ((hA.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ)
      (a := deriv A z) (b := 0) fun v => by
        rw [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_zero, add_zero]).2⟩

omit [CompleteSpace V] in
/-- A function with holomorphic inner products against constants is antiholomorphic. -/
theorem dz_eq_zero_of_inner [FiniteDimensional ℂ V] {B : ℂ → V}
    (hB : ∀ v, DifferentiableOn ℂ (fun z => inner ℂ (B z) v) upperHalfPlaneSet) :
    ContDiffOn ℝ 1 B upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet, dz B z = 0 := by
  set b := stdOrthonormalBasis ℂ V
  have e : B = fun z => ∑ i, conj (inner ℂ (B z) (b i)) • b i := funext fun z => by
    simp_rw [inner_conj_symm]
    exact (b.sum_repr' (B z)).symm
  have hd : ContDiffOn ℝ 1 B upperHalfPlaneSet := by
    rw [e]
    exact ContDiffOn.sum fun i _ => (Complex.conjCLE.contDiff.comp_contDiffOn
      (((hB (b i)).analyticOnNhd isOpen_upperHalfPlaneSet).contDiffOn
        isOpen_upperHalfPlaneSet.uniqueDiffOn |>.restrict_scalars ℝ)).smul contDiffOn_const
  refine ⟨hd, fun z hz => ext_inner_right ℂ fun v => ?_⟩
  have h := (wirtinger_inner ((hd.differentiableOn one_ne_zero).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)) (differentiableAt_const v (x := z))).2
  rw [(wirtinger_of_differentiableAt
      ((hB v).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz))).2]
    at h
  have h0 : dzbar (fun _ : ℂ => v) z = 0 := by simp [dzbar]
  rw [h0, inner_zero_right, add_zero] at h
  rw [inner_zero_left, h]

/-- **Uniqueness**: if the periods of a harmonic form are a coboundary, the form is zero. -/
theorem harmonic_coboundary_eq_zero [FiniteDimensional ℂ V] (h : IsProperCocompact ι) {X : V}
    (hP : IsAffineEquivariant ι R (fun γ => X - R γ X) P) (hd : ContDiffOn ℝ ∞ P upperHalfPlaneSet)
    (hA : DifferentiableOn ℂ (dz P) upperHalfPlaneSet)
    (hB : ∀ v, DifferentiableOn ℂ (fun z => inner ℂ (dzbar P z) v) upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : dz P z = 0 ∧ dzbar P z = 0 := by
  obtain ⟨χ, hχ, hχc, hχU, hχ0, hχ1⟩ := h.exists_cutoff
  set P₀ : ℂ → V := fun w => P w - X with hP₀
  set φ : ℂ → V := fun w => χ w • P₀ w with hφdef
  have hφU : tsupport φ ⊆ upperHalfPlaneSet := (tsupport_smul_subset_left _ _).trans hχU
  have hφc : HasCompactSupport φ := hχc.smul_right
  have hφ : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ upperHalfPlaneSet
    · exact hχ.contDiffAt.smul ((hd.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).sub
        contDiffAt_const)
    · exact (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun hm => hw (hφU hm))
  have heq : ∀ w ∈ upperHalfPlaneSet, periodize ι (fun γ v => R γ⁻¹ (φ v)) w = P₀ w :=
      fun w hw => by
    obtain ⟨S, hS, -⟩ := h.exists_finset_periodize (V := V) hχc.isCompact hχU hw
    have h1 := hχ1 w hw
    rw [periodize, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
      hS γ (subset_tsupport _ fun hn => hγ (by simp [hn]))] at h1
    rw [periodize, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
      hS γ (subset_tsupport _ fun hn => hγ (by simp [hφdef, hn]))]
    have hterm : ∀ γ, R γ⁻¹ (φ (moebius (ι γ) w)) = (χ (moebius (ι γ) w) : ℂ) • P₀ w := fun γ => by
      simp only [hφdef, hP₀, ← Complex.coe_smul, map_smul, hP γ w hw]
      congr 1
      rw [show X - R γ X + R γ (P w) - X = R γ (P w - X) by rw [map_sub]; abel,
        ← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.mul_def, ← map_mul,
        inv_mul_cancel, map_one]
      rfl
    simp only [hterm, ← Finset.sum_smul, h1, one_smul]
  have hd1 : ContDiffOn ℝ 1 P upperHalfPlaneSet := hd.of_le (by norm_num)
  have key : ∀ w ∈ upperHalfPlaneSet, χ w • formPairing P (periodize ι fun γ v => R γ⁻¹ (φ v)) w =
      χ w • formPairing P P w := fun w hw => by
    have e := dz_congr (z := w) (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hw) heq)
    have e' := dz_eq_of_hasFDerivAt (f := P₀) (z := w)
      (((hd1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasFDerivAt.sub_const X) (fderiv_apply_eq_dz P w)
    simp only [formPairing, e.1, e.2, e'.1, e'.2]
  obtain ⟨hA1, hA0⟩ := dzbar_eq_zero_of_differentiableOn hA
  obtain ⟨hB1, hB0⟩ := dz_eq_zero_of_inner hB
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hint : ∀ (G : ℂ → V), ContDiffOn ℝ 1 G upperHalfPlaneSet → ∀ (D : ℂ → V), Continuous D →
      tsupport D ⊆ tsupport φ → Integrable fun w => inner ℂ (G w) (D w) := fun G hG D hDc hDs => by
    have hs : tsupport (fun w => inner ℂ (G w) (D w)) ⊆ tsupport φ :=
      (closure_mono fun w (hw : inner ℂ (G w) (D w) ≠ 0) (hn : D w = 0) => hw (by
        rw [hn, inner_zero_right])).trans hDs
    exact Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
      (hG.continuousOn.inner hDc.continuousOn) isOpen_upperHalfPlaneSet (hs.trans hφU))
      (hφc.of_isClosed_subset (isClosed_tsupport _) hs)
  have hzero : ∫ w, χ w • formPairing P P w = 0 := by
    have e : ∫ w, χ w • formPairing P P w =
        ∫ w, χ w • formPairing P (periodize ι fun γ v => R γ⁻¹ (φ v)) w := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ upperHalfPlaneSet
      · exact (key w hw).symm
      · simp [image_eq_zero_of_notMem_tsupport fun hm => hw (hχU hm)]
    rw [e, integral_pairing_periodize h hχ.continuous hχc hχU hχ1 hP hd1 hφ hφc hφU]
    have hcont := continuousOn_dz isOpen_univ hφ1.contDiffOn
    simp only [formPairing]
    rw [integral_add
        (hint _ hA1 _ (continuousOn_univ.1 hcont.1) (closure_minimal (fun w (hw : dz φ w ≠ 0) =>
          by_contra fun hn => hw (dz_of_notMem_tsupport hn).1) (isClosed_tsupport φ)))
        (hint _ hB1 _ (continuousOn_univ.1 hcont.2) (closure_minimal (fun w (hw : dzbar φ w ≠ 0) =>
          by_contra fun hn => hw (dz_of_notMem_tsupport hn).2) (isClosed_tsupport φ))),
      (integral_inner_dz_eq_zero isOpen_upperHalfPlaneSet hA1 hφ1 hφc hφU).1 hA0,
      (integral_inner_dz_eq_zero isOpen_upperHalfPlaneSet hB1 hφ1 hφc hφU).2 hB0, add_zero]
  set E : ℂ → ℝ := fun w => χ w * (‖dz P w‖ ^ 2 + ‖dzbar P w‖ ^ 2) with hE
  have hEc : Continuous E := ContinuousOn.continuous_of_tsupport_subset
    (hχ.continuous.continuousOn.mul
        (((continuousOn_dz isOpen_upperHalfPlaneSet hd1).1.norm.pow 2).add
      ((continuousOn_dz isOpen_upperHalfPlaneSet hd1).2.norm.pow 2))) isOpen_upperHalfPlaneSet
    ((tsupport_mul_subset_left (f := χ)).trans hχU)
  have hEz : ∫ w, E w = 0 := by
    have e : (fun w => χ w • formPairing P P w) = fun w => ((E w : ℝ) : ℂ) := funext fun w => by
      simp [hE, formPairing_self, Complex.real_smul, mul_add]
    rw [e, integral_complex_ofReal] at hzero
    exact_mod_cast hzero
  have hE0 : E = 0 := (hEc.ae_eq_iff_eq volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun w => mul_nonneg (hχ0 w) (by positivity))
      (hEc.integrable_of_hasCompactSupport hχc.mul_right)).1 hEz)
  obtain ⟨S, hS, -⟩ := h.exists_finset_periodize (V := V) hχc.isCompact hχU hz
  have h1 := hχ1 z hz
  rw [periodize, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
    hS γ (subset_tsupport _ fun hn => hγ (by simp [hn]))] at h1
  obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  have hχne : χ (moebius (ι γ) z) ≠ 0 := fun hn => hγ (by simp [hn])
  have hm : ‖dz P (moebius (ι γ) z)‖ ^ 2 + ‖dzbar P (moebius (ι γ) z)‖ ^ 2 = 0 :=
    (mul_eq_zero.1 (congrFun hE0 (moebius (ι γ) z))).resolve_left hχne
  have hm1 : dz P (moebius (ι γ) z) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    nlinarith [sq_nonneg ‖dz P (moebius (ι γ) z)‖, sq_nonneg ‖dzbar P (moebius (ι γ) z)‖]
  have hm2 : dzbar P (moebius (ι γ) z) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    nlinarith [sq_nonneg ‖dz P (moebius (ι γ) z)‖, sq_nonneg ‖dzbar P (moebius (ι γ) z)‖]
  obtain ⟨a1, a2⟩ := hP.dz_moebius hd1 γ hz
  rw [hm1, smul_zero] at a1
  rw [hm2, smul_zero] at a2
  exact ⟨(R γ).injective (a1.symm.trans (map_zero _).symm),
    (R γ).injective (a2.symm.trans (map_zero _).symm)⟩

end LowDimensionalTopology.TwistedHodge
