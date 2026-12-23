/-
The coefficients of fields near ends with many sheets are sections over the cylinder.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoefficientSize
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetCoefficients

/-!
# The coefficients along an end with many sheets

`VortexEnd.Hessian` has the coefficients of a field on a plane. They are integrals of the field
against quotients of polynomials that are cut off near the zeros. We show that these quotients are
smooth along the end, so the coefficients are smooth sections of flat line bundles.

## Main definitions

* `SeibergWitten.VortexEnd.partQuotient`: the quotients.

## Main results

* `SeibergWitten.VortexEnd.coefficientPart_eq`: the coefficients in terms of the quotients.
* `SeibergWitten.VortexEnd.IsSheets.contDiffOn_partQuotient`: the quotients are smooth.
* `SeibergWitten.VortexEnd.IsSheets.coefficientPart_section`: the coefficients along the end.
-/

open Complex Filter MeasureTheory Set Topology Polynomial SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The quotient of `P /ₘ X ^ (deg P - k)` by `P`, cut off near those zeros of `P` that count. -/
def partQuotient (P : ℂ[X]) (g : ℂ → ℝ) (n k : ℕ) (z : ℂ) : ℂ :=
  partCutoff P g n k z *
    if k < n then (P /ₘ X ^ (P.natDegree - k)).eval z / P.eval z else (z ^ (P.natDegree - k))⁻¹

section

variable {κ : ℝ} {n k : ℕ} {P : ℂ[X]} {g : ℂ → ℝ}

/-- A power is smooth if it is cut off near the origin. -/
theorem contDiff_cutoff_mul_inv_pow (l : ℕ) :
    ContDiff ℝ ∞ (fun z => (cutoff z : ℂ) * (z ^ l)⁻¹) ∧ ∀ z,
      wirtingerBar (fun z => (cutoff z : ℂ) * (z ^ l)⁻¹) z =
        wirtingerBar (fun z => (cutoff z : ℂ)) z * (z ^ l)⁻¹ := by
  have hχ : ContDiff ℝ ∞ fun z => (cutoff z : ℂ) := ofRealCLM.contDiff.comp contDiff_cutoff
  have h0 : (fun z : ℂ => (cutoff z : ℂ)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [((continuous_norm.pow 2).tendsto (0 : ℂ)).eventually_le_const (u := 1 / 4)
      (by norm_num)] with w hw
    rw [cutoff_eq_zero hw, ofReal_zero]
  have h1 : (fun z : ℂ => (cutoff z : ℂ) * (z ^ l)⁻¹) =ᶠ[𝓝 0] fun _ => 0 :=
    h0.mono fun w hw => by simp only [hw, zero_mul]
  have h2 {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (fun z : ℂ => (z ^ l)⁻¹) z :=
    (analyticAt_id.pow l).inv (pow_ne_zero l hz)
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun z => ?_⟩ <;> by_cases hz : z = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (hz ▸ h1)
  · exact hχ.contDiffAt.mul ((h2 hz).contDiffAt.restrict_scalars ℝ)
  · rw [hz, (wirtinger_congr h1).2, (wirtinger_congr h0).2, (wirtinger_zero 0).2, zero_mul]
  · have h3 := (h2 hz).differentiableAt
    rw [(wirtinger_mul (hχ.differentiable (by simp) z) (h3.restrictScalars ℝ)).2,
      (wirtinger_of_differentiableAt h3).2, mul_zero, add_zero]

/-- The quotient on a plane. -/
theorem partQuotient_spec (hg : ContDiff ℝ ∞ g) (hn : X ^ (P.natDegree - n) ∣ P) (z : ℂ) :
    P.eval z * partQuotient P g n k z =
        partCutoff P g n k z * (P /ₘ X ^ (P.natDegree - k)).eval z ∧
      ((P /ₘ X ^ (P.natDegree - k)).eval z ≠ 0 → wirtingerBar (partQuotient P g n k) z =
        wirtingerBar (fun w => (partCutoff P g n k w : ℂ)) z *
          ((P /ₘ X ^ (P.natDegree - k)).eval z / P.eval z)) := by
  set Q := P /ₘ X ^ (P.natDegree - k) with hQ
  obtain h | h := lt_or_ge k n
  · have h1 : partQuotient P g n k = fun z =>
        (cutoff (P.eval z * Real.exp (g z)) : ℂ) * (Q.eval z / P.eval z) := by
      funext z
      rw [partQuotient, if_pos h, partCutoff_of_lt h]
    rw [h1, partCutoff_of_lt h]
    refine ⟨?_, fun _ => (contDiff_cutoff_mul_div hg P Q).2 z⟩
    by_cases hz : P.eval z = 0
    · simp [hz, cutoff_eq_zero]
    · field_simp
  · have h1 : partQuotient P g n k = fun z => (cutoff z : ℂ) * (z ^ (P.natDegree - k))⁻¹ := by
      funext z
      rw [partQuotient, if_neg h.not_gt, partCutoff_of_le h]
    have h2 : z ^ (P.natDegree - k) * Q.eval z = P.eval z := by
      have h2 := congrArg (eval z) (modByMonic_add_div P (X ^ (P.natDegree - k)))
      rwa [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2
        ((pow_dvd_pow X (by omega)).trans hn), zero_add, eval_mul, eval_pow, eval_X] at h2
    rw [h1, partCutoff_of_le h]
    refine ⟨?_, fun hz => ?_⟩
    · by_cases hz : z = 0
      · simp [hz, cutoff_eq_zero]
      · rw [← h2]
        field_simp
    · rw [(contDiff_cutoff_mul_inv_pow _).2 z, ← h2, div_mul_cancel_right₀ hz]

/-- **The coefficients** of a field in terms of the quotients. -/
theorem coefficientPart_eq (hg : ContDiff ℝ ∞ g) (hP : P.Monic) (hn : X ^ (P.natDegree - n) ∣ P)
    (x : ℂ → EuclideanSpace ℂ (Fin 2)) : coefficientPart κ P g (partCutoff P g n k) k x =
      ∫ z, (((P /ₘ X ^ (P.natDegree - k)).eval z - P.eval z * partQuotient P g n k z) *
          (I * √(2 * κ) * x z 0) -
        2 * wirtingerBar (partQuotient P g n k) z * (Real.exp (-g z) * x z 1)) := by
  have h1 : P /ₘ X ^ (P.natDegree - k) ≠ 0 := by
    rw [Ne, divByMonic_eq_zero_iff (monic_X_pow _), degree_X_pow, degree_eq_natDegree hP.ne_zero]
    exact_mod_cast (Nat.sub_le _ _).not_gt
  have h2 : ∀ᵐ z : ℂ, (P /ₘ X ^ (P.natDegree - k)).eval z ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 ((finite_setOfPred_isRoot h1).measure_zero volume)
  refine integral_congr_ae (h2.mono fun z hz => ?_)
  obtain ⟨h3, h4⟩ := partQuotient_spec (k := k) hg hn z
  beta_reduce
  rw [h3, h4 hz]
  ring

end

variable {κ ρ τ φ S ε μ : ℝ} {m n k : ℕ} {a : Fin m → ℂ → ℂ} {g : ℂ → ℂ → ℝ} {b : ℂ}
  {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The other sheets give zeros at the origin. -/
theorem HasRate.X_pow_dvd (hr : HasRate μ S a n) (ρ : ℝ) (hb : S < b.re) :
    X ^ (m - n) ∣ sheetPolynomial ρ a b := by
  classical
  obtain ⟨Z, C, hZ, h0, -⟩ := hr
  rw [sheetPolynomial, ← Finset.prod_compl_mul_prod Z, Finset.prod_congr rfl fun i hi => by
      rw [h0 i (Finset.mem_compl.1 hi) b hb, mul_zero, Polynomial.C_0, sub_zero],
    Finset.prod_const, Finset.card_compl, Fintype.card_fin, hZ]
  exact dvd_mul_right _ _

/-- The coefficients of the polynomials are holomorphic. -/
theorem IsSheets.differentiableOn_coeff (ha : IsSheets τ φ S a) (ρ : ℝ) (j : ℕ) :
    DifferentiableOn ℂ (fun b => (sheetPolynomial ρ a b).coeff j) {b | S < b.re} := by
  rcases le_or_gt j m with hj | hj
  · simp only [sheetPolynomial, coeff_prod_X_sub_C _ hj]
    exact DifferentiableOn.fun_sum fun J _ => DifferentiableOn.fun_finsetProd fun i _ =>
      ((ha.differentiableOn i).const_mul _).neg
  · refine (differentiableOn_const 0).congr fun b _ => coeff_eq_zero_of_natDegree_lt ?_
    rwa [(monic_sheetPolynomial ρ a b).2]

theorem eval_sheetPolynomial_divByMonic (ρ : ℝ) (a : Fin m → ℂ → ℂ) (b z : ℂ) (l : ℕ) :
    (sheetPolynomial ρ a b /ₘ X ^ l).eval z =
      ∑ j ∈ Finset.range (m + 1), (sheetPolynomial ρ a b).coeff (j + l) * z ^ j := by
  rw [eval_eq_sum_range' (n := m + 1)]
  · simp only [coeff_divByMonic_X_pow]
  · rw [natDegree_divByMonic _ (monic_X_pow _), (monic_sheetPolynomial ρ a b).2]
    omega

/-- The quotients of the polynomials by powers. -/
theorem IsSheets.eval_divByMonic (ha : IsSheets τ φ S a) (ρ : ℝ) (l : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (sheetPolynomial ρ a p.1 /ₘ X ^ l).eval p.2)
        {p | S < p.1.re} ∧
      ∀ b z, S < b.re → wirtingerBar (fun c => (sheetPolynomial ρ a c /ₘ X ^ l).eval z) b = 0 ∧
        exp (-(φ * I)) ^ l * (sheetPolynomial ρ a (b + τ * I) /ₘ X ^ l).eval (exp (-(φ * I)) * z) =
          exp (-(φ * I)) ^ m * (sheetPolynomial ρ a b /ₘ X ^ l).eval z := by
  have ho : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have hd (j : ℕ) := ha.differentiableOn_coeff ρ j
  simp only [eval_sheetPolynomial_divByMonic]
  refine ⟨ContDiffOn.sum fun j _ => ContDiffOn.mul ((((hd _).contDiffOn ho).restrict_scalars ℝ).comp
    contDiff_fst.contDiffOn fun p hp => hp) (contDiff_snd.pow j).contDiffOn, fun b z hb => ⟨?_, ?_⟩⟩
  · exact (wirtinger_of_differentiableAt (DifferentiableAt.fun_sum fun j _ =>
      ((hd _).differentiableAt (ho.mem_nhds hb)).mul_const _)).2
  · have h1 : (sheetPolynomial ρ a (b + τ * I)).comp (C (exp (-(φ * I))) * X) =
        C (exp (-(φ * I)) ^ m) * sheetPolynomial ρ a b := Polynomial.funext fun z => by
      have h1 := ha.eval_sheetPolynomial_add ρ hb z
      rw [mul_assoc (m : ℂ), ← mul_neg (m : ℂ), exp_nat_mul] at h1
      simpa using h1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := congrArg (coeff · (j + l)) h1
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at h2
    linear_combination z ^ j * h2

/-- **The quotients are smooth** along the end. -/
theorem IsSheets.contDiffOn_partQuotient (ha : IsSheets τ φ S a)
    (hg : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => g p.1 p.2) {p | S < p.1.re}) (n k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => partQuotient (sheetPolynomial ρ a p.1) (g p.1) n k p.2)
        {p | S < p.1.re} ∧
      ∀ b z, S < b.re → wirtingerBar
          (fun c => partQuotient (sheetPolynomial ρ a c) (g c) n k z) b =
        wirtingerBar (fun c => (partCutoff (sheetPolynomial ρ a c) (g c) n k z : ℂ)) b *
          ((sheetPolynomial ρ a b /ₘ X ^ (m - k)).eval z / (sheetPolynomial ρ a b).eval z) := by
  obtain h | h := lt_or_ge k n
  · obtain ⟨h1, h2⟩ := ha.contDiffOn_cutoff_mul_div (ρ := ρ) hg 1
    obtain ⟨h3, h4⟩ := ha.eval_divByMonic ρ (m - k)
    have h5 (b z : ℂ) : partQuotient (sheetPolynomial ρ a b) (g b) n k z =
        (sheetPolynomial ρ a b /ₘ X ^ (m - k)).eval z *
          ((cutoff (endSection (sheetPolynomial ρ a) g b z) : ℂ) *
            ((1 : ℂ[X]).eval z / (sheetPolynomial ρ a b).eval z)) := by
      rw [partQuotient, if_pos h, partCutoff_of_lt h, (monic_sheetPolynomial ρ a b).2, eval_one,
        endSection]
      ring
    simp only [h5, partCutoff_of_lt h]
    refine ⟨h3.mul h1, fun b z hb => ?_⟩
    have h6 := differentiableAt_fiber_base
      (f := fun b z => (sheetPolynomial ρ a b /ₘ X ^ (m - k)).eval z) h3 hb z
    have h7 := differentiableAt_fiber_base (f := fun b z =>
      (cutoff (endSection (sheetPolynomial ρ a) g b z) : ℂ) *
        ((1 : ℂ[X]).eval z / (sheetPolynomial ρ a b).eval z)) h1 hb z
    rw [(wirtinger_mul h6.2 h7.2).2, (h4 b z hb).1, h2 b z hb, eval_one, zero_mul, zero_add]
    simp only [endSection]
    ring
  · have h1 (b z : ℂ) : partQuotient (sheetPolynomial ρ a b) (g b) n k z =
        (cutoff z : ℂ) * (z ^ (m - k))⁻¹ := by
      rw [partQuotient, if_neg h.not_gt, partCutoff_of_le h, (monic_sheetPolynomial ρ a b).2]
    simp only [h1, partCutoff_of_le h]
    refine ⟨((contDiff_cutoff_mul_inv_pow _).1.comp contDiff_snd).contDiffOn, fun b z _ => ?_⟩
    simp [wirtingerBar]

/-- The quotients under the rotation. -/
theorem IsSheets.partQuotient_apply_add (ha : IsSheets τ φ S a)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hb : S < b.re) (n k : ℕ) (z : ℂ) :
    exp (-(φ * I)) ^ (m - k) * partQuotient (sheetPolynomial ρ a (b + τ * I)) (g (b + τ * I)) n k
      (exp (-(φ * I)) * z) = partQuotient (sheetPolynomial ρ a b) (g b) n k z := by
  have h1 := ((ha.eval_divByMonic ρ (m - k)).2 b z hb).2
  have h2 := ha.eval_sheetPolynomial_add ρ hb z
  rw [mul_assoc (m : ℂ), ← mul_neg (m : ℂ), exp_nat_mul] at h2
  have h3 := exp_ne_zero (-(φ * I))
  have h4 : ‖exp (-(φ * I))‖ = 1 := by simp [norm_exp]
  have h6 := hg.apply_add b z hb
  set w := exp (-(φ * I))
  have h5 (v : ℂ) (j : ℕ) : cutoff (w ^ j * v) = cutoff v := by
    rw [cutoff, cutoff, norm_mul, norm_pow, h4, one_pow, one_mul]
  simp only [partQuotient, (monic_sheetPolynomial ρ a _).2]
  obtain h | h := lt_or_ge k n
  · simp only [if_pos h, partCutoff_of_lt h, h2, h6, mul_assoc, h5]
    rw [mul_left_comm, ← mul_div_assoc, h1, mul_div_mul_left _ _ (pow_ne_zero m h3)]
  · simp only [if_neg h.not_gt, partCutoff_of_le h]
    have h7 := h5 z 1
    rw [pow_one] at h7
    rw [h7, mul_pow, mul_inv, mul_left_comm, mul_inv_cancel_left₀ (pow_ne_zero _ h3)]

/-- The function under the integral of a coefficient. -/
theorem IsSheets.coefficientPart_integrand (ha : IsSheets τ φ S a)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hx : IsEndField τ φ S 1 m x)
    (hr : HasRate μ S a n) (k : ℕ) : ∃ F : ℂ × ℂ → ℂ, ContDiff ℝ ∞ F ∧ HasEndSupport S F ∧
      (∀ b z, F (b, z) = ((sheetPolynomial ρ a b /ₘ X ^ (m - k)).eval z -
          (sheetPolynomial ρ a b).eval z * partQuotient (sheetPolynomial ρ a b) (g b) n k z) *
          (I * √(2 * κ) * x b z 0) -
        2 * wirtingerBar (partQuotient (sheetPolynomial ρ a b) (g b) n k) z *
          (Real.exp (-g b z) * x b z 1)) ∧
      ∀ b, coefficientPart κ (sheetPolynomial ρ a b) (g b)
        (partCutoff (sheetPolynomial ρ a b) (g b) n k) k (x b) = ∫ z, F (b, z) := by
  obtain ⟨S', N, hS, h0⟩ := hx.eq_zero
  set F : ℂ × ℂ → ℂ := fun p => ((sheetPolynomial ρ a p.1 /ₘ X ^ (m - k)).eval p.2 -
      (sheetPolynomial ρ a p.1).eval p.2 *
        partQuotient (sheetPolynomial ρ a p.1) (g p.1) n k p.2) * (I * √(2 * κ) * x p.1 p.2 0) -
    2 * wirtingerBar (partQuotient (sheetPolynomial ρ a p.1) (g p.1) n k) p.2 *
      (Real.exp (-g p.1 p.2) * x p.1 p.2 1) with hF
  have s1 : HasEndSupport S F := ⟨S', N, hS, fun p hp => by simp [hF, h0 p.1 p.2 hp]⟩
  obtain ⟨h1, -⟩ := ha.contDiffOn_partQuotient (ρ := ρ) hg.contDiffOn n k
  have h2 := (contDiffOn_wirtinger_fiber (f := fun b =>
    partQuotient (sheetPolynomial ρ a b) (g b) n k) (isOpen_end S) h1).1.2
  have hc (i : Fin 2) := (contDiff_component hx.contDiff i).contDiffOn (s := {p | S < p.1.re})
  have h3 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (Real.exp (-g p.1 p.2) : ℂ)) {p | S < p.1.re} :=
    ofRealCLM.contDiff.comp_contDiffOn hg.contDiffOn.neg.exp
  refine ⟨F, s1.contDiff ?_, s1, fun b z => rfl, fun b => ?_⟩
  · exact (((ha.eval_divByMonic ρ (m - k)).1.sub ((ha.eval_sheetPolynomial ρ).1.mul h1)).mul
      (contDiffOn_const.mul (hc 0))).sub ((contDiffOn_const.mul h2).mul (h3.mul (hc 1)))
  · obtain hb | hb := lt_or_ge S b.re
    · obtain ⟨hP, hd⟩ := monic_sheetPolynomial ρ a b
      rw [coefficientPart_eq (contDiff_fiber hg.contDiffOn hb) hP (hd.symm ▸ hr.X_pow_dvd ρ hb), hd]
    · simp [coefficientPart, hF, h0 b _ (.inl (hb.trans hS.le))]

/-- **The coefficients of a field** are smooth sections of flat line bundles over the cylinder. -/
theorem IsSheets.coefficientPart_section (ha : IsSheets τ φ S a)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hx : IsEndField τ φ S 1 m x)
    (hr : HasRate μ S a n) (hk : k ≤ m) :
    ContDiff ℝ ∞ (fun b => coefficientPart κ (sheetPolynomial ρ a b) (g b)
        (partCutoff (sheetPolynomial ρ a b) (g b) n k) k (x b)) ∧
      (∀ b, coefficientPart κ (sheetPolynomial ρ a (b + τ * I)) (g (b + τ * I))
          (partCutoff (sheetPolynomial ρ a (b + τ * I)) (g (b + τ * I)) n k) k (x (b + τ * I)) =
        exp (-((k + 1) * φ * I)) * coefficientPart κ (sheetPolynomial ρ a b) (g b)
          (partCutoff (sheetPolynomial ρ a b) (g b) n k) k (x b)) ∧
      ∃ R : ℝ, ∀ b : ℂ, R ≤ |b.re| → coefficientPart κ (sheetPolynomial ρ a b) (g b)
        (partCutoff (sheetPolynomial ρ a b) (g b) n k) k (x b) = 0 := by
  obtain ⟨F, c1, s1, hF, h1⟩ := ha.coefficientPart_integrand hg hx hr k
  simp only [h1]
  refine ⟨(s1.contDiff_integral c1).1, fun b => ?_, ?_⟩
  · rw [← integral_comp_rotation φ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    obtain hb | hb := lt_or_ge S b.re
    · have h2 := ((ha.eval_divByMonic ρ (m - k)).2 b z hb).2
      have h3 (b : ℂ) (hb : S < b.re) := ha.partQuotient_apply_add hg hb n k
      have h4 := exp_ne_zero (-(φ * I))
      have h5 (j : ℕ) : exp (-(j * φ * I)) = exp (-(φ * I)) ^ j := by
        rw [← exp_nat_mul]
        ring_nf
      have h6 := (wirtinger_apply_add (φ := φ) (c := (exp (-(φ * I)) ^ (m - k))⁻¹)
        (f := fun b => partQuotient (sheetPolynomial ρ a b) (g b) n k)
        (ha.contDiffOn_partQuotient hg.contDiffOn n k).1 (fun b z hb => by
          rw [← h3 b hb z, inv_mul_cancel_left₀ (pow_ne_zero _ h4)]) hb z).1.2
      have h7 := h5 (k + 1)
      push_cast at h7
      rw [hF, hF, h6, hg.apply_add b z hb, ha.eval_sheetPolynomial_add ρ hb z,
        (hx.component_apply_add b z).1, (hx.component_apply_add b z).2, h7, Int.cast_natCast, h5,
        Int.cast_one, one_mul]
      set w := exp (-(φ * I))
      have h8 : w ^ (m - k) * w ^ (k + 1) = w ^ m * w := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      have h9 := mul_inv_cancel₀ (pow_ne_zero (m - k) h4)
      set f := partQuotient (sheetPolynomial ρ a b) (g b) n k
      refine mul_left_cancel₀ (pow_ne_zero (m - k) h4) ?_
      linear_combination (I * √(2 * κ) * w * x b z 0) * h2 -
        (w ^ m * (sheetPolynomial ρ a b).eval z * I * √(2 * κ) * w * x b z 0) * h3 b hb z -
        (2 * w * wirtingerBar f z * Real.exp (-g b z) * w ^ m * x b z 1) * h9 -
        (((sheetPolynomial ρ a b /ₘ X ^ (m - k)).eval z - (sheetPolynomial ρ a b).eval z * f z) *
          (I * √(2 * κ) * x b z 0) - 2 * wirtingerBar f z * (Real.exp (-g b z) * x b z 1)) * h8
    · obtain ⟨S', N, hS, h0⟩ := s1
      rw [h0 (b, z) (.inl (hb.trans hS.le)),
        h0 (b + τ * I, _) (.inl (by simpa using hb.trans hS.le)), mul_zero]
  · obtain ⟨R, hR⟩ := s1.exists_eq_zero
    exact ⟨R, fun b hb => by simp only [hR b hb, integral_zero]⟩

end SeibergWitten.VortexEnd
