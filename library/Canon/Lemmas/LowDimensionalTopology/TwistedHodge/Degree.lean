/-
A closed polygon of cones gives invariant densities proportional integrals.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Cone
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Translation

/-!
# The degree of a closed polygon

For edges along which every invariant form has integral zero, the sum over the cones on the edges
of an invariant density is proportional to its integral against a cutoff: the degree of the polygon
does not depend on the density.

## Main results

* `LowDimensionalTopology.TwistedHodge.IsProperCocompact.cone_mul_integral_eq`
-/

open Complex Set MeasureTheory Filter
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff MatrixGroups BoundedContinuousFunction

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- A density moved by a transformation, with the Jacobian. -/
def movedDensity (a : SL(2, ℝ)) (q : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((‖deriv (moebius a) z‖ ^ 2 : ℝ) : ℂ) * q (moebius a z)

/-- A density moved by a transformation is continuous. -/
theorem continuousOn_movedDensity (a : SL(2, ℝ)) {q : ℂ → ℂ} (hq : Continuous q) :
    ContinuousOn (movedDensity a q) upperHalfPlaneSet :=
  (continuous_ofReal.comp_continuousOn ((((differentiableOn_halfPlane_moebius a).analyticOnNhd
    isOpen_upperHalfPlaneSet).deriv.continuousOn.norm.pow 2))).mul
    (hq.comp_continuousOn (contDiffOn_moebius a).continuousOn)

/-- The inverse of the derivative of the inverse transformation, continued to the plane. -/
def invDeriv (a : SL(2, ℝ)) (w : ℂ) : ℂ :=
  (((a⁻¹ : SL(2, ℝ)) 1 0 : ℂ) * w + ((a⁻¹ : SL(2, ℝ)) 1 1 : ℂ)) ^ 2

/-- At the image point it is the derivative. -/
theorem invDeriv_moebius (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    invDeriv a (moebius a z) = deriv (moebius a) z := by
  have h := deriv_moebius_mul a⁻¹ a hz
  rw [inv_mul_cancel, (hasDerivAt_moebius a⁻¹ (moebius_mem a hz)).deriv] at h
  have h1 : deriv (moebius (1 : SL(2, ℝ))) z = 1 := by
    rw [(hasDerivAt_moebius 1 hz).deriv]
    simp
  rw [h1] at h
  exact (inv_mul_eq_one₀ (pow_ne_zero 2 (denom_moebius_ne_zero a⁻¹ (moebius_mem a hz)))).1 h.symm

/-- **The invariant form of a test function**: the sum of its translates. -/
def invariantForm (ι : Γ →* SL(2, ℝ)) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  periodize ι (fun γ w => g w * invDeriv (ι γ) w) z

/-- The invariant form is smooth, invariant, and its `∂̄` is the periodised `∂̄` of the test
function. -/
theorem IsProperCocompact.invariantForm_spec (h : IsProperCocompact ι) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ upperHalfPlaneSet) :
    ContDiffOn ℝ 1 (invariantForm ι g) upperHalfPlaneSet ∧
      (∀ δ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι δ)) z * invariantForm ι g (moebius (ι δ) z) =
        invariantForm ι g z) ∧
      ∀ z ∈ upperHalfPlaneSet, dzbar (invariantForm ι g) z =
        ∑ᶠ γ, movedDensity (ι γ) (dzbar g) z := by
  have hs : ∀ γ, tsupport (fun w => g w * invDeriv (ι γ) w) ⊆ tsupport g := fun γ =>
    tsupport_mul_subset_left
  have hd : ∀ γ w, DifferentiableAt ℂ (invDeriv (ι γ)) w := fun γ w => by
    unfold invDeriv
    fun_prop
  have hC : ∀ γ, ContDiff ℝ 1 fun w => g w * invDeriv (ι γ) w := fun γ => by
    refine hg.mul ?_
    unfold invDeriv
    exact ((contDiff_const.mul contDiff_id).add contDiff_const).pow 2
  refine ⟨h.contDiffOn_periodize hgc.isCompact hgU (by exact_mod_cast le_top) hC hs,
    fun δ z hz => ?_,
    fun z hz => ?_⟩
  · simp only [invariantForm, periodize, mul_finsum]
    rw [← finsum_comp_equiv (Equiv.mulRight δ) (f := fun γ =>
      g (moebius (ι γ) z) * invDeriv (ι γ) (moebius (ι γ) z))]
    refine finsum_congr fun γ => ?_
    have hm := moebius_mem (ι δ) hz
    simp only [Equiv.coe_mulRight, map_mul, ← moebius_mul _ _ hz]
    rw [invDeriv_moebius _ hz, deriv_moebius_mul _ _ hz, moebius_mul _ _ hz,
      invDeriv_moebius _ hm]
    ring
  · rw [show invariantForm ι g = periodize ι fun γ w => g w * invDeriv (ι γ) w from rfl,
      (h.dz_periodize hgc.isCompact hgU hC hs hz).2]
    refine finsum_congr fun γ => ?_
    have hgd := (hg.differentiable one_ne_zero (moebius (ι γ) z)).hasFDerivAt
    have e := dz_eq_of_hasFDerivAt (f := fun w => g w * invDeriv (ι γ) w)
      (hgd.mul ((hd γ (moebius (ι γ) z)).restrictScalars ℝ).hasFDerivAt)
      (a := g (moebius (ι γ) z) * deriv (invDeriv (ι γ)) (moebius (ι γ) z) +
        invDeriv (ι γ) (moebius (ι γ) z) * dz g (moebius (ι γ) z))
      (b := invDeriv (ι γ) (moebius (ι γ) z) * dzbar g (moebius (ι γ) z)) fun v => by
        simp only [_root_.add_apply, _root_.smul_apply, fderiv_apply_eq_dz,
          (hd γ (moebius (ι γ) z)).fderiv_restrictScalars ℝ,
          ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul]
        ring
    rw [e.2, invDeriv_moebius _ hz, movedDensity, smul_eq_mul, ← mul_assoc, Complex.ofReal_pow,
      ← Complex.conj_mul', mul_comm (conj _)]

variable {κ : Type*} [Fintype κ] {b : ℂ} {e e' : κ → ℝ → ℂ}

/-- The sum over the cones of a finite part of the periodised density, as a functional. -/
def coneFunctional (ι : Γ →* SL(2, ℝ)) (b : ℂ) (e e' : κ → ℝ → ℂ) (S : Finset Γ)
    (q : ℂ → ℂ) : ℂ :=
  ∑ l, ∑ γ ∈ S, coneIntegral b (e l) (e' l) (movedDensity (ι γ) q)

/-- The functional is a continuous linear functional on bounded functions. -/
theorem exists_coneFunctional_clm (ι : Γ →* SL(2, ℝ)) (he : ∀ l, IsEdge (e l) (e' l))
    (hb : b ∈ upperHalfPlaneSet) (S : Finset Γ) :
    ∃ Λ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ, ∀ q, Λ q = coneFunctional ι b e e' S q := by
  choose C hC0 hC using fun l => (he l).exists_norm_coneIntegral_le (b := b)
  have hM : ∀ (l : κ) (γ : Γ), ∃ M : ℝ, ∀ z ∈ coneSet b (e l),
      ‖deriv (moebius (ι γ)) z‖ ^ 2 ≤ M := fun l γ => by
    obtain ⟨M, hM⟩ := ((he l).isCompact_coneSet (b := b)).exists_bound_of_continuousOn
      ((((differentiableOn_halfPlane_moebius (ι γ)).analyticOnNhd
        isOpen_upperHalfPlaneSet).deriv.continuousOn.norm.pow 2).mono ((he l).coneSet_subset hb))
    exact ⟨M, fun z hz => (le_abs_self _).trans (hM z hz)⟩
  choose M hM using hM
  refine ⟨LinearMap.mkContinuous
    { toFun := fun q => coneFunctional ι b e e' S q
      map_add' := fun q r => by
        simp only [coneFunctional, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun γ _ => ?_
        rw [← (he l).coneIntegral_add hb (continuousOn_movedDensity _ q.continuous)
          (continuousOn_movedDensity _ r.continuous)]
        congr 1
        funext z
        simp [movedDensity, mul_add]
      map_smul' := fun a q => by
        simp only [coneFunctional, RingHom.id_apply, smul_eq_mul, Finset.mul_sum,
          ← coneIntegral_const_mul]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun γ _ => ?_
        congr 1
        funext z
        simp [movedDensity, mul_left_comm] }
    (∑ l, ∑ γ ∈ S, C l * max (M l γ) 0) fun q => ?_, fun q => rfl⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk, coneFunctional, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun γ _ => ?_))
  rw [mul_assoc]
  refine hC l _ _ fun z hz => ?_
  rw [movedDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul ((hM l γ z hz).trans (le_max_left _ _)) (q.norm_coe_le_norm _) (norm_nonneg _)
    (le_max_right _ _)

/-- Where only a finite part of the group counts, the functional is the sum over the cones of the
periodised density. -/
theorem coneFunctional_eq {L : Set ℂ} {S : Finset Γ} (he : ∀ l, IsEdge (e l) (e' l))
    (hb : b ∈ upperHalfPlaneSet)
    (hS : ∀ l, ∀ z ∈ coneSet b (e l), ∀ γ, moebius (ι γ) z ∈ L → γ ∈ S) {q : ℂ → ℂ}
    (hq : Continuous q) (hqL : tsupport q ⊆ L) :
    coneFunctional ι b e e' S q =
      ∑ l, coneIntegral b (e l) (e' l) fun z => ∑ᶠ γ, movedDensity (ι γ) q z := by
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsum : ∀ T : Finset Γ, coneIntegral b (e l) (e' l) (fun z => ∑ γ ∈ T,
      movedDensity (ι γ) q z) = ∑ γ ∈ T, coneIntegral b (e l) (e' l) (movedDensity (ι γ) q) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using coneIntegral_const_mul (b := b) (e := e l) (e' := e' l) 0 fun _ => 1
    | insert γ T hγ ih =>
      simp only [Finset.sum_insert hγ]
      rw [(he l).coneIntegral_add hb (continuousOn_movedDensity _ hq)
        (continuousOn_finsetSum _ fun δ _ => continuousOn_movedDensity _ hq), ih]
  rw [← hsum]
  refine coneIntegral_congr fun z hz => (finsum_eq_sum_of_support_subset _ fun γ hγ => ?_).symm
  refine hS l z hz γ (hqL (subset_tsupport _ fun hn => hγ ?_))
  simp [movedDensity, hn]

/-- **The degree does not depend on the density.**  For edges along which every invariant form has
integral zero, invariant densities have sums over the cones proportional to their integrals against
a cutoff. -/
theorem IsProperCocompact.cone_mul_integral_eq (h : IsProperCocompact ι)
    (he : ∀ l, IsEdge (e l) (e' l)) (hb : b ∈ upperHalfPlaneSet)
    (hclosed : ∀ q : ℂ → ℂ, ContDiffOn ℝ 1 q upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z * q (moebius (ι γ) z) = q z) →
      ∑ l, (edgeIntegral q (e l) (e' l) + rayIntegral b q (e l 0) - rayIntegral b q (e l 1)) = 0)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
        (hχU : tsupport χ ⊆ upperHalfPlaneSet)
    (hχ1 : ∀ z ∈ upperHalfPlaneSet, periodize ι (fun _ w => (χ w : ℂ)) z = 1) {η η' : ℂ → ℂ}
    (hη : ContDiffOn ℝ 1 η upperHalfPlaneSet) (hη' : ContDiffOn ℝ 1 η' upperHalfPlaneSet)
    (hi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, movedDensity (ι γ) η z = η z)
    (hi' : ∀ γ, ∀ z ∈ upperHalfPlaneSet, movedDensity (ι γ) η' z = η' z) :
    (∑ l, coneIntegral b (e l) (e' l) η) * ∫ z, (χ z : ℂ) * η' z =
      (∑ l, coneIntegral b (e l) (e' l) η') * ∫ z, (χ z : ℂ) * η z := by
  set K := tsupport χ with hK
  have hLc : IsCompact (sweep K) := isCompact_sweep hχc.isCompact
  have hLU : sweep K ⊆ upperHalfPlaneSet := sweep_subset hχU
  obtain ⟨S, hS⟩ := h.exists_finset
    (isCompact_iUnion fun l => (he l).isCompact_coneSet (b := b))
    (iUnion_subset fun l => (he l).coneSet_subset hb) hLc hLU
  have hS' : ∀ l, ∀ z ∈ coneSet b (e l), ∀ γ, moebius (ι γ) z ∈ sweep K → γ ∈ S :=
    fun l z hz => hS z (mem_iUnion.2 ⟨l, hz⟩)
  obtain ⟨Λ, hΛ⟩ := exists_coneFunctional_clm ι he hb S
  -- the functional kills derivatives
  have hbar : ∀ g : ℂ → ℂ, ContDiff ℝ 1 g → tsupport g ⊆ sweep K → HasCompactSupport g →
      coneFunctional ι b e e' S (dzbar g) = 0 := by
    intro g hg hgK hgc
    obtain ⟨hr, hri, hrd⟩ := h.invariantForm_spec hg hgc (hgK.trans hLU)
    have hsupp : tsupport (dzbar g) ⊆ tsupport g :=
      closure_minimal (fun x (hx : dzbar g x ≠ 0) => by_contra fun h' =>
        hx (dz_of_notMem_tsupport h').2) (isClosed_tsupport _)
    have hcont : Continuous (dzbar g) :=
      continuousOn_univ.1 (continuousOn_dz isOpen_univ hg.contDiffOn).2
    rw [coneFunctional_eq he hb hS' hcont (hsupp.trans hgK)]
    have h2 : 2 * I * ∑ l, coneIntegral b (e l) (e' l) (dzbar (invariantForm ι g)) = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ => (he l).cone_stokes hb hr]
      exact hclosed _ hr hri
    rw [mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero I_ne_zero)] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun l _ => coneIntegral_congr fun z hz =>
      (hrd z ((he l).coneSet_subset hb hz)).symm
  have h0 : ∀ g : ℂ → ℂ, ContDiff ℝ 1 g → tsupport g ⊆ sweep K → HasCompactSupport g →
      ∀ (v : ℂ) (q : ℂ →ᵇ ℂ), (∀ z, q z = fderiv ℝ g z v) → Λ q = 0 := by
    intro g hg hgK hgc v q hq
    have hcsupp : tsupport (fun z => conj (g z)) ⊆ tsupport g :=
      closure_mono fun z (hz : conj (g z) ≠ 0) (hn : g z = 0) => hz (by simp [hn])
    have hcb : dzbar (fun z => conj (g z)) = fun z => conj (dz g z) := funext fun z => by
      rw [dz_eq_wirtinger, dzbar_eq_wirtingerBar]
      exact (wirtinger_conj (hg.differentiable one_ne_zero z)).2
    have hdz : coneFunctional ι b e e' S (dz g) = 0 := by
      have h1 := congrArg (starRingEnd ℂ) (hbar _ (Complex.conjCLE.contDiff.comp hg)
        (hcsupp.trans hgK) (hgc.of_isClosed_subset (isClosed_tsupport _) hcsupp))
      rw [map_zero, coneFunctional, map_sum] at h1
      rw [← h1]
      simp only [coneFunctional, map_sum, ← coneIntegral_conj]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun γ _ => ?_
      congr 1
      funext z
      show movedDensity (ι γ) (dz g) z = conj (movedDensity (ι γ) (dzbar fun z => conj (g z)) z)
      simp [movedDensity, hcb]
    have hc := continuousOn_dz isOpen_univ hg.contDiffOn
    rw [hΛ, show ⇑q = fun z => v * dz g z + conj v * dzbar g z from funext fun z => by
      rw [hq, fderiv_apply_eq_dz, smul_eq_mul, smul_eq_mul]]
    have : ∀ l γ, coneIntegral b (e l) (e' l)
        (movedDensity (ι γ) fun z => v * dz g z + conj v * dzbar g z) =
        v * coneIntegral b (e l) (e' l) (movedDensity (ι γ) (dz g)) +
          conj v * coneIntegral b (e l) (e' l) (movedDensity (ι γ) (dzbar g)) := fun l γ => by
      rw [← coneIntegral_const_mul, ← coneIntegral_const_mul,
        ← (he l).coneIntegral_add hb (η := fun z => v * movedDensity (ι γ) (dz g) z)
          (η' := fun z => conj v * movedDensity (ι γ) (dzbar g) z)
          (continuousOn_const.mul (continuousOn_movedDensity _ (continuousOn_univ.1 hc.1)))
          (continuousOn_const.mul (continuousOn_movedDensity _ (continuousOn_univ.1 hc.2)))]
      congr 1
      funext z
      simp only [movedDensity]
      ring
    simp only [coneFunctional] at hdz ⊢
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hdz]
    have hz := hbar g hg hgK hgc
    simp only [coneFunctional] at hz
    rw [hz, mul_zero, mul_zero, add_zero]
  -- the test functions of the two densities
  have key : ∀ ζ : ℂ → ℂ, ContDiffOn ℝ 1 ζ upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, movedDensity (ι γ) ζ z = ζ z) →
      ∃ F : ℂ →ᵇ ℂ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ tsupport F ⊆ K ∧
        (∀ z, F z = (χ z : ℂ) * ζ z) ∧ Λ F = ∑ l, coneIntegral b (e l) (e' l) ζ := by
    intro ζ hζ hζi
    set F : ℂ → ℂ := fun z => (χ z : ℂ) * ζ z with hF
    have hFs : tsupport F ⊆ K :=
      closure_mono fun z (hz : (χ z : ℂ) * ζ z ≠ 0) (hn : χ z = 0) => hz (by simp [hn])
    have hFc : HasCompactSupport F := hχc.of_isClosed_subset (isClosed_tsupport _) hFs
    have hFd : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ upperHalfPlaneSet
      · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
          (hχ.of_le (by simp)).contDiffAt).mul
              (hζ.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz))
      · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 fun hm => hz (hχU (hFs hm)))
    obtain ⟨C, hC⟩ := hFc.exists_bound_of_continuous hFd.continuous
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup F hFd.continuous C hC, hFd, hFc, hFs,
      fun z => rfl, ?_⟩
    rw [hΛ]
    refine (coneFunctional_eq he hb hS' hFd.continuous (hFs.trans subset_sweep)).trans
      (Finset.sum_congr rfl fun l _ => coneIntegral_congr fun z hz => ?_)
    have hzU := (he l).coneSet_subset hb hz
    have h1 := hχ1 z hzU
    simp only [periodize] at h1
    rw [finsum_congr (g := fun γ => (χ (moebius (ι γ) z) : ℂ) * ζ z) fun γ => by
      rw [← hζi γ z hzU]
      simp only [movedDensity, hF]
      ring, ← finsum_mul, h1, one_mul]
  obtain ⟨F, hFd, hFc, hFK, hFv, hF⟩ := key η hη hi
  obtain ⟨G, hGd, hGc, hGK, hGv, hG⟩ := key η' hη' hi'
  have := mul_integral_eq_of_forall_fderiv h0 hFd hFc hFK hGd hGc hGK
  rw [hF, hG] at this
  simpa only [hFv, hGv] using this

end LowDimensionalTopology.TwistedHodge
