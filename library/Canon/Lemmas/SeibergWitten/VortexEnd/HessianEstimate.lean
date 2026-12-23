/-
The linear estimate near an end with many sheets, for the linearised equation itself.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoefficientDerivative
import Canon.Lemmas.SeibergWitten.VortexEnd.CoefficientPart
import Canon.Lemmas.SeibergWitten.VortexEnd.Estimate
import Canon.Lemmas.SeibergWitten.VortexEnd.InverseWeight

/-!
# The linearised equation near an end with many sheets

`VortexEnd.Estimate` has the estimate for the adjoint of the linearised equation. Here is the one
for the equation itself. It needs that all sheets that are not zero decay at one rate, and that this
rate is small: then no weight of a coefficient crosses the spectrum of the circle.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_endIntegral_linearised_le_hessian`: the equations along
  the planes.
* `SeibergWitten.VortexEnd.IsSheets.exists_integral_coefficientPart_le`: the coefficients.
* `SeibergWitten.VortexEnd.IsSheets.exists_endIntegral_le_hessian`: the estimate.
-/

open Complex Filter MeasureTheory Set Metric Topology Polynomial SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ φ S μ : ℝ} {m n : ℕ} {a : Fin m → ℂ → ℂ} {g : ℂ → ℂ → ℝ} {α : ℂ → ℂ → ℂ} {b : ℂ}
  {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The mixed term in the square of the linearised equation is smooth. -/
private theorem contDiff_mixed_hessian {m : ℤ} (h : IsEndPair τ φ S m g α)
    (hx : IsEndField τ φ S 1 m x) (hy : IsEndField τ φ S 0 (m + 1) y) :
    Continuous (fun p : ℂ × ℂ => inner ℂ (y p.1 p.2 0) (I * √(2 * κ) * conj (del
        (realConnection fun c => g c p.2) (fun c => α c p.2) p.1) * x p.1 p.2 1)) ∧
      HasEndSupport S fun p : ℂ × ℂ => inner ℂ (y p.1 p.2 0) (I * √(2 * κ) * conj (del
        (realConnection fun c => g c p.2) (fun c => α c p.2) p.1) * x p.1 p.2 1) := by
  obtain ⟨S', N, hS, h0⟩ := hy.eq_zero
  have s1 : HasEndSupport S fun p : ℂ × ℂ => inner ℂ (y p.1 p.2 0) (I * √(2 * κ) * conj (del
      (realConnection fun c => g c p.2) (fun c => α c p.2) p.1) * x p.1 p.2 1) :=
    ⟨S', N, hS, fun p hp => by simp [h0 p.1 p.2 hp]⟩
  exact ⟨(s1.contDiff ((contDiff_component hy.contDiff 0).contDiffOn.inner ℂ ((contDiffOn_const.mul
    (conjCLE.contDiff.comp_contDiffOn h.contDiffOn_del_base)).mul
      (contDiff_component hx.contDiff 1).contDiffOn))).continuous, s1⟩

/-- **The equations along the plane** are bounded by the linearised equation and a small multiple of
the fields. -/
theorem IsSheets.exists_endIntegral_linearised_le_hessian (ha : IsSheets τ φ S a) (hκ : 0 < κ)
    (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ) : ∃ ε S' : ℝ, 0 < ε ∧ S ≤ S' ∧ ∀ (ρ R : ℝ) (g : ℂ → ℂ → ℝ)
      (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ ρ → S' ≤ R →
      IsNearPotential κ ρ τ φ R ε (sheetPolynomial ρ a) g → IsEndField τ φ R 1 m x →
      IsEndField τ φ R 0 (m + 1) y → endIntegral τ (fun b z =>
          ‖adjointLinearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
            (y b) z‖ ^ 2 +
          ‖linearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
            (x b) z‖ ^ 2) ≤
        endIntegral τ (fun b z => ‖hessianFirst κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 +
          ‖hessianSecond κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2) +
        δ * endIntegral τ fun b z => ‖x b z‖ ^ 2 + ‖y b z‖ ^ 2 := by
  obtain ⟨D, hD⟩ := ha.exists_forall_slow hκ
  obtain ⟨ε, S', hε, hS, h⟩ := hD (min (1 / 8) (δ / (6 * √(2 * κ)))) (by positivity)
  refine ⟨ε, S', hε, hS, fun ρ R g x y hρ hR hg hx hy => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have ha' := ha.mono (hS.trans hR)
  have hp := ha'.isEndPair hg
  set d := min (1 / 8) (δ / (6 * √(2 * κ)))
  have hd0 : 0 < d := by positivity
  have hd8 : d ≤ 1 / 8 := min_le_left _ _
  have hdδ : 6 * √(2 * κ) * d ≤ δ := by
    rw [← le_div_iff₀' (by positivity)]
    exact min_le_right _ _
  refine endIntegral_le_add hτ.le hρ ((hp.isEndField_base hx).2.norm_sq_add
    (hp.isEndField_base hy).1) ((hp.isEndField_adjointLinearised (κ := κ) hy).norm_sq_add
      (hp.isEndField_linearised (κ := κ) hx)) (hx.norm_sq_add hy)
    (contDiff_mixed_hessian (κ := κ) hp hx hy) (fun p => by positivity) (fun p => ?_)
    (integral_nonneg fun s => intervalIntegral.integral_nonneg hτ.le fun t _ =>
      integral_nonneg fun z => by positivity) (endIntegral_hessian ha' hτ hg hx hy)
  obtain hb | hb := lt_or_ge R p.1.re
  · obtain ⟨⟨h1, -⟩, -, h2, h3, h4⟩ := h ρ R g p.1 p.2 hρ hR hg hb
    have h5 : ‖endSection (sheetPolynomial ρ a) g p.1 p.2‖ ≤ 2 := by
      have h6 := (potential_spec hκ (monic_sheetPolynomial ρ a p.1).1).2.norm_le_one p.2
      have h7 := (norm_sub_norm_le_of_abs_sub_le (sheetPolynomial ρ a p.1) (h1.trans hd8)).1
      rw [endSection]
      linarith
    have h6 := norm_del_le (differentiableAt_fiber_base hg.contDiffOn hb p.2).2 h3 h2 h5
    set w := del (realConnection fun c => g c p.2)
      (fun c => endSection (sheetPolynomial ρ a) g c p.2) p.1
    have h7 : ‖inner ℂ (y p.1 p.2 0) (I * √(2 * κ) * conj w * x p.1 p.2 1)‖ ≤
        ‖y p.1 p.2‖ * (√(2 * κ) * (6 * (d * ρ)) * ‖x p.1 p.2‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul (PiLp.norm_apply_le _ 0) ?_ (norm_nonneg _)
        (norm_nonneg _))
      rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_conj]
      gcongr
      exact PiLp.norm_apply_le _ 1
    refine (mul_le_mul_of_nonneg_left ((re_le_norm _).trans h7) (by positivity)).trans ?_
    calc _ = ρ ^ 2 * (6 * √(2 * κ) * d * (2 * ‖x p.1 p.2‖ * ‖y p.1 p.2‖)) := by ring
      _ ≤ _ := by
        gcongr
        exact two_mul_le_add_sq _ _
  · obtain ⟨S₃, N, hS₃, h0⟩ := hy.eq_zero
    simp only [h0 p.1 p.2 (.inl (hb.trans hS₃.le)), PiLp.zero_apply, inner_zero_left, zero_re,
      mul_zero]
    positivity

/-- The linearised equation takes fields to fields. -/
theorem IsSheets.isEndField_hessian {ρ ε : ℝ} (ha : IsSheets τ φ S a)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hx : IsEndField τ φ S 1 m x)
    (hy : IsEndField τ φ S 0 (m + 1) y) :
    IsEndField τ φ S 1 m (hessianFirst κ ρ (sheetPolynomial ρ a) g x y) ∧
      IsEndField τ φ S 0 (m + 1) (hessianSecond κ ρ (sheetPolynomial ρ a) g x y) := by
  have h := ha.isEndPair hg
  have h1 := (h.isEndField_adjointLinearised (κ := κ) hy).smul_sub
    ((h.isEndField_base hx).2.smul_sub (h.isEndField_base hx).2 0) ρ
  have h2 := (h.isEndField_linearised (κ := κ) hx).smul_sub
    ((h.isEndField_base hy).1.smul_sub (h.isEndField_base hy).1 0) ρ
  simp only [zero_smul, zero_sub, sub_neg_eq_add] at h1 h2
  exact ⟨h1, h2⟩

/-- **The coefficients** of a field are bounded by the linearised equation. -/
theorem IsSheets.exists_integral_coefficientPart_le (ha : IsSheets τ φ S a) (hκ : 0 < κ)
    (hτ : 0 < τ) (hr : HasRate μ S a n) {k : ℕ} (hk : k < m)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ N : ℤ, τ * (min k n * μ * x) ≠ (k + 1) * φ + 2 * π * N) :
    ∃ K ε S' : ℝ, 0 ≤ K ∧ 0 < ε ∧ S ≤ S' ∧ ∀ (ρ R : ℝ) (g : ℂ → ℂ → ℝ)
      (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ ρ → S' ≤ R →
      IsNearPotential κ ρ τ φ R ε (sheetPolynomial ρ a) g → IsEndField τ φ R 1 m x →
      IsEndField τ φ R 0 (m + 1) y →
      Integrable (fun p : ℝ × ℝ => (‖coefficientPart κ (sheetPolynomial ρ a ⟨p.1, p.2⟩)
        (g ⟨p.1, p.2⟩) (partCutoff (sheetPolynomial ρ a ⟨p.1, p.2⟩) (g ⟨p.1, p.2⟩) n k) k
          (x ⟨p.1, p.2⟩)‖ / (1 + ρ * Real.exp (-(μ * p.1))) ^ min k n) ^ 2) (periodMeasure τ) ∧
      ∫ p : ℝ × ℝ, (‖coefficientPart κ (sheetPolynomial ρ a ⟨p.1, p.2⟩) (g ⟨p.1, p.2⟩)
        (partCutoff (sheetPolynomial ρ a ⟨p.1, p.2⟩) (g ⟨p.1, p.2⟩) n k) k (x ⟨p.1, p.2⟩)‖ /
          (1 + ρ * Real.exp (-(μ * p.1))) ^ min k n) ^ 2 ∂periodMeasure τ ≤
        K * endIntegral τ fun b z => ‖hessianFirst κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 +
          ‖hessianSecond κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 := by
  obtain ⟨K₁, h1⟩ := exists_integral_div_pow_le (θ := (k + 1) * φ) hτ h
  obtain ⟨K₂, ε, S', hε, hS, h2⟩ := ha.exists_norm_wirtingerBar_le hκ hr
  refine ⟨|K₁| * |K₂|, ε, S', by positivity, hε, hS, fun ρ R g x y hρ hR hg hx hy => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have ha' := ha.mono (hS.trans hR)
  have hr' : HasRate μ R a n := by
    obtain ⟨Z, C, hZ, h3, h4⟩ := hr
    exact ⟨Z, C, hZ, fun i hi b hb => h3 i hi b ((hS.trans hR).trans_lt hb),
      fun i hi b hb => h4 i hi b ((hS.trans hR).trans_lt hb)⟩
  obtain ⟨l1, l2, N, l3⟩ := ha'.coefficientPart_section hg hx hr' hk.le
  set l : ℂ → ℂ := fun b => coefficientPart κ (sheetPolynomial ρ a b) (g b)
    (partCutoff (sheetPolynomial ρ a b) (g b) n k) k (x b) with hl
  have h1 := h1 ρ l hρ0 l1 (fun b => (l2 b).trans (by push_cast; rfl)) ⟨N, l3⟩
  set W : ℝ → ℝ := fun s => (1 + ρ * Real.exp (-(μ * s))) ^ min k n with hW'
  have hW (s : ℝ) : 0 < W s := by positivity
  have hW0 : Continuous W := by fun_prop
  have hc {f : ℂ → ℂ} (hf : Continuous f) : Continuous fun b : ℂ => (‖f b‖ / W b.re) ^ 2 :=
    (hf.norm.div (hW0.comp continuous_re) fun b => (hW _).ne').pow 2
  have hl0 := hc l1.continuous
  have hl1 (b : ℂ) (hb : N ≤ |b.re|) : (‖l b‖ / W b.re) ^ 2 = 0 := by
    rw [show l b = 0 from l3 b hb]
    simp
  refine ⟨integrable_period hl0 hl1, (integral_period hτ.le hl0 hl1).symm.trans_le (h1.trans ?_)⟩
  have hy' := hy.component.1
  obtain ⟨hF, hG⟩ := ha'.isEndField_hessian hg hx hy'
  obtain ⟨c1, s1⟩ := hF.norm_sq_add hG
  obtain ⟨i1, e1⟩ := s1.endIntegral_eq_integral c1 hτ.le
  have h3 := endIntegral_hessian_le ha' hτ hg hx hy
  rw [e1] at h3
  set G : ℂ → ℝ := fun b => ∫ z, (‖hessianFirst κ ρ (sheetPolynomial ρ a) g x
    (fun b z => !₂[y b z 0, 0]) b z‖ ^ 2 + ‖hessianSecond κ ρ (sheetPolynomial ρ a) g x
      (fun b z => !₂[y b z 0, 0]) b z‖ ^ 2)
  have hG (b : ℂ) : 0 ≤ G b := integral_nonneg fun z => by positivity
  have hK : Continuous fun b : ℂ => (‖2 * wirtingerBar l b‖ / W b.re) ^ 2 :=
    hc (continuous_const.mul (contDiff_wirtinger l1).2.continuous)
  have hK0 (b : ℂ) (hb : N + 1 ≤ |b.re|) : (‖2 * wirtingerBar l b‖ / W b.re) ^ 2 = 0 := by
    rw [wirtingerBar, fderiv_eq_zero_of_lt l3 hb]
    simp
  have h4 (b : ℂ) : (‖2 * wirtingerBar l b‖ / W b.re) ^ 2 ≤ |K₂| * G b := by
    obtain hb | hb := lt_or_ge R b.re
    · exact (h2 ρ R g x _ b k hρ hR hg hx hy' (fun b z => rfl) hb hk).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K₂) (hG b))
    · obtain ⟨S₃, N', hS₃, h0⟩ := hx.eq_zero
      have h5 : l =ᶠ[𝓝 b] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds
          (hb.trans_lt hS₃)] with c hc
        simp [hl, coefficientPart, h0 c _ (.inl (le_of_lt hc))]
      rw [(wirtinger_congr h5).2, (wirtinger_zero b).2, mul_zero, norm_zero, zero_div,
        zero_pow two_ne_zero]
      exact mul_nonneg (abs_nonneg _) (hG b)
  rw [integral_period hτ.le hK hK0]
  have h5 : ∫ p, (‖2 * wirtingerBar l ⟨p.1, p.2⟩‖ / W (⟨p.1, p.2⟩ : ℂ).re) ^ 2 ∂periodMeasure τ ≤
      |K₂| * endIntegral τ fun b z =>
        ‖hessianFirst κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 +
          ‖hessianSecond κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 := by
    refine (integral_mono (integrable_period hK hK0) (i1.const_mul _) fun p => h4 _).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self K₁) (integral_nonneg fun p => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h5 (abs_nonneg K₁))

/-- The sizes of small polynomials if all sheets that are not zero decay at one rate. -/
theorem IsSheets.exists_pow_mul_le_of_hasRate (ha : IsSheets τ φ S a) (hκ : 0 < κ)
    (hr : HasRate μ S a n) : ∃ M : ℝ, ∀ (ρ : ℝ) (b : ℂ), 0 < ρ → S < b.re →
      (∀ z, (sheetPolynomial ρ a b).eval z = 0 → ‖z‖ ≤ M * (ρ * Real.exp (-(μ * b.re)))) ∧
      ∀ k < m, ∀ z, (1 + ρ * Real.exp (-(μ * b.re))) ^ min k n *
        (‖z‖ ^ (m - 1 - k) * Real.exp (potential κ (sheetPolynomial ρ a b) z)) ≤ M := by
  classical
  obtain ⟨Z, C, hZ, h0, h1⟩ := hr
  have hn : n ≤ m := hZ.symm.le.trans (Z.card_le_univ.trans_eq (Fintype.card_fin m))
  obtain ⟨M, hM⟩ := ha.exists_coeff_le hκ (abs_nonneg C)
  have h2 : (Finset.univ.filter fun i : Fin m => (i : ℕ) < n).card = Z.card := by
    rw [hZ, Fin.card_filter_val_lt, min_eq_right hn]
  set σ : Equiv.Perm (Fin m) := (Finset.equivOfCardEq h2).extendSubtype
  have h3 (i : Fin m) : ((i : ℕ) < n → σ i ∈ Z) ∧ (¬ (i : ℕ) < n → σ i ∉ Z) :=
    ⟨fun hi => Equiv.extendSubtype_mem _ i (by simpa using hi),
      fun hi => Equiv.extendSubtype_not_mem _ i (by simpa using hi)⟩
  refine ⟨max |C| M, fun ρ b hρ hb => ?_⟩
  set D := ρ * Real.exp (-(μ * b.re))
  have hD : 0 < D := by positivity
  have h4 (i : Fin m) : i ∈ Z → D ≤ |C| * ‖ρ * a i b‖ ∧ ‖ρ * a i b‖ ≤ |C| * D := fun hi => by
    obtain ⟨h4, h5⟩ := h1 i hi b hb
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (a i b))
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos (-(μ * b.re))).le
    exact ⟨(mul_le_mul_of_nonneg_left (h4.trans h6) hρ.le).trans_eq (by ring),
      (mul_le_mul_of_nonneg_left (h5.trans h7) hρ.le).trans_eq (by ring)⟩
  refine ⟨fun z hz => ?_, fun k hk z => ?_⟩
  · simp only [sheetPolynomial, eval_prod, Finset.prod_eq_zero_iff, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hz
    obtain ⟨i, -, rfl⟩ := hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le)
    by_cases hi : i ∈ Z
    · exact (h4 i hi).2
    · rw [h0 i hi b hb, mul_zero, norm_zero]
      positivity
  · have h5 := (hM ρ b σ (fun i => if (i : ℕ) < n then D else 0) hρ hb (fun i j hij => ?_)
      (fun i => ?_) fun i => ?_).1 ⟨k, hk⟩ z
    · have h6 : ∏ i ∈ Finset.Iio (⟨k, hk⟩ : Fin m), (1 + if (i : ℕ) < n then D else 0) =
          (1 + D) ^ min k n := by
        have h6 : (Finset.Iio (⟨k, hk⟩ : Fin m)).filter (fun i : Fin m => (i : ℕ) < n) =
            Finset.univ.filter fun i : Fin m => (i : ℕ) < min k n := by
          ext i
          simp [Fin.lt_def]
        simp only [add_ite, add_zero]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, h6,
          Fin.card_filter_val_lt, min_eq_right (by omega)]
      rw [h6] at h5
      exact h5.trans (le_max_right _ _)
    · have h6 : (i : ℕ) ≤ j := hij
      beta_reduce
      split_ifs <;> first | exact le_rfl | exact hD.le | omega
    · split_ifs <;> first | exact le_rfl | exact hD.le
    · split_ifs with hi
      · exact h4 _ ((h3 i).1 hi)
      · simp [h0 _ ((h3 i).2 hi) b hb]

/-- The fields on a plane are bounded by the equations along it and the coefficients. -/
theorem IsSheets.exists_integral_plane_le_hessian (ha : IsSheets τ φ S a) (hκ : 0 < κ)
    (hr : HasRate μ S a n) : ∃ K ε S' : ℝ, 0 ≤ K ∧ 0 < ε ∧ S ≤ S' ∧
      ∀ (ρ R : ℝ) (g : ℂ → ℂ → ℝ) (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (b : ℂ), 1 ≤ ρ →
        S' ≤ R → IsNearPotential κ ρ τ φ R ε (sheetPolynomial ρ a) g → IsEndField τ φ R 1 m x →
          IsEndField τ φ R 0 (m + 1) y → ∫ z, (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) ≤
            K * ((∫ z, (‖adjointLinearised κ (realConnection (g b))
                (endSection (sheetPolynomial ρ a) g b) (y b) z‖ ^ 2 +
              ‖linearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
                (x b) z‖ ^ 2)) +
              ∑ k ∈ Finset.range m, (‖coefficientPart κ (sheetPolynomial ρ a b) (g b)
                (partCutoff (sheetPolynomial ρ a b) (g b) n k) k (x b)‖ /
                  (1 + ρ * Real.exp (-(μ * b.re))) ^ min k n) ^ 2) := by
  obtain ⟨M, hM⟩ := ha.exists_pow_mul_le_of_hasRate hκ hr
  obtain ⟨K₁, ε₁, hε₁, h1⟩ := exists_integral_norm_sq_le hκ m
  obtain ⟨K₂, ε₂, hε₂, h2⟩ := exists_integral_norm_sq_le_of_parts hκ m n M
  obtain ⟨D, hD⟩ := ha.exists_forall_slow hκ
  obtain ⟨ε, S', hε, hS, h3⟩ := hD (min ε₁ ε₂) (lt_min hε₁ hε₂)
  refine ⟨|K₁| + |K₂|, ε, S', by positivity, hε, hS, fun ρ R g x y b hρ hR hg hx hy => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hp := (ha.mono (hS.trans hR)).isEndPair hg
  have hi {k l : ℤ} {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsEndField τ φ R k l x) :
      Integrable fun z => ‖x b z‖ ^ 2 :=
    (hx.hasEndSupport.map₂ hx.hasEndSupport (F := fun x _ => ‖x‖ ^ 2) (by simp)).integrable
      (hx.contDiff.continuous.norm.pow 2) b
  rw [integral_add (hi hx) (hi hy), integral_add
    (hi (hp.isEndField_adjointLinearised (κ := κ) hy)) (hi (hp.isEndField_linearised (κ := κ) hx))]
  set I₁ := ∫ z, ‖adjointLinearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
    (y b) z‖ ^ 2
  set I₂ := ∫ z, ‖linearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
    (x b) z‖ ^ 2
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun z => sq_nonneg _
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun z => sq_nonneg _
  set L := ∑ k ∈ Finset.range m, (‖coefficientPart κ (sheetPolynomial ρ a b) (g b)
    (partCutoff (sheetPolynomial ρ a b) (g b) n k) k (x b)‖ /
      (1 + ρ * Real.exp (-(μ * b.re))) ^ min k n) ^ 2
  have hL : 0 ≤ L := Finset.sum_nonneg fun k _ => sq_nonneg _
  obtain hb | hb := lt_or_ge R b.re
  · obtain ⟨hPm, hPd⟩ := monic_sheetPolynomial ρ a b
    have hb' := (hS.trans hR).trans_lt hb
    have hg' : ContDiff ℝ ∞ (g b) := contDiff_fiber hg.contDiffOn hb
    have h4 (z : ℂ) := (h3 ρ R g b z hρ hR hg hb).1
    have h5 := (h1 hPm hPd hg' (fun z => ⟨(h4 z).1.trans (min_le_left _ _),
      (h4 z).2.trans (min_le_left _ _)⟩) (y b) (contDiff_fiber hy.contDiff.contDiffOn hb)
        (hy.hasEndSupport.hasCompactSupport b)).1
    have h6 := h2 hPm hPd (hr.X_pow_dvd ρ hb') (by positivity) (hM ρ b hρ0 hb').1
      (hM ρ b hρ0 hb').2 hg' (fun z => ⟨(h4 z).1.trans (min_le_right _ _),
        (h4 z).2.trans (min_le_right _ _)⟩) (x b) (contDiff_fiber hx.contDiff.contDiffOn hb)
          (hx.hasEndSupport.hasCompactSupport b)
    have h7 : ∫ z, ‖y b z‖ ^ 2 ≤ |K₁| * I₁ :=
      h5.trans (mul_le_mul_of_nonneg_right (le_abs_self K₁) hI₁)
    have h8 : ∫ z, ‖x b z‖ ^ 2 ≤ |K₂| * (I₂ + L) :=
      h6.trans (mul_le_mul_of_nonneg_right (le_abs_self K₂) (add_nonneg hI₂ hL))
    have h9 := mul_nonneg (abs_nonneg K₁) (add_nonneg hI₂ hL)
    have h10 := mul_nonneg (abs_nonneg K₂) hI₁
    linarith
  · obtain ⟨S₃, N, hS₃, h3⟩ := hx.eq_zero
    obtain ⟨S₄, N', hS₄, h4⟩ := hy.eq_zero
    simp only [h3 b _ (.inl (hb.trans hS₃.le)), h4 b _ (.inl (hb.trans hS₄.le)), norm_zero,
      zero_pow two_ne_zero, integral_zero, add_zero]
    positivity

/-- **The linear estimate near an end with many sheets**, for the linearised equation itself. -/
theorem IsSheets.exists_endIntegral_le_hessian (ha : IsSheets τ φ S a) (hκ : 0 < κ) (hτ : 0 < τ)
    (hr : HasRate μ S a n) (h : ∀ k < m, ∀ x ∈ Icc (0 : ℝ) 1, ∀ N : ℤ,
      τ * (min k n * μ * x) ≠ (k + 1) * φ + 2 * π * N) : ∃ K ε S' : ℝ, 0 < ε ∧ S ≤ S' ∧
      ∀ (ρ R : ℝ) (g : ℂ → ℂ → ℝ) (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ ρ → S' ≤ R →
        IsNearPotential κ ρ τ φ R ε (sheetPolynomial ρ a) g → IsEndField τ φ R 1 m x →
          IsEndField τ φ R 0 (m + 1) y →
            endIntegral τ (fun b z => ‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) ≤
              K * endIntegral τ fun b z => ‖hessianFirst κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 +
                ‖hessianSecond κ ρ (sheetPolynomial ρ a) g x y b z‖ ^ 2 := by
  have h1 (k : Fin m) := ha.exists_integral_coefficientPart_le hκ hτ hr k.2 (h k k.2)
  choose K₁ ε₁ S₂ hK₁ hε₁ hS₂ h1 using h1
  obtain ⟨K₃, ε₃, S₃, hK₃, hε₃, hS₃, h3⟩ := ha.exists_integral_plane_le_hessian hκ hr
  obtain ⟨ε₄, S₄, hε₄, hS₄, h4⟩ := ha.exists_endIntegral_linearised_le_hessian hκ hτ
    (δ := 1 / (2 * K₃ + 1)) (by positivity)
  obtain ⟨ε, hε₁, hε₃, hε₄, hε⟩ : ∃ ε, (∀ k, ε ≤ ε₁ k) ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ 0 < ε := by
    have h5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, ε ∈ Ioc 0 (ε₁ k) :=
      eventually_all.2 fun k => Ioc_mem_nhdsGT (hε₁ k)
    obtain ⟨ε, h6, h7, h8⟩ := (h5.and ((eventually_mem_set.2 (Ioc_mem_nhdsGT hε₃)).and
      (Ioc_mem_nhdsGT hε₄))).exists
    exact ⟨ε, fun k => (h6 k).2, h7.2, h8.2, h7.1⟩
  obtain ⟨S', hS'₂, hS'₃, hS'₄⟩ := ((eventually_all.2 fun k => eventually_ge_atTop (S₂ k)).and
    ((eventually_ge_atTop S₃).and (eventually_ge_atTop S₄))).exists
  refine ⟨2 * K₃ * (1 + ∑ k, K₁ k), ε, S', hε, hS₃.trans hS'₃, fun ρ R g x y hρ hR hg hx hy => ?_⟩
  have hR₃ := hS'₃.trans hR
  have hR₄ := hS'₄.trans hR
  have hp := (ha.mono (hS₃.trans hR₃)).isEndPair hg
  exact endIntegral_le_of_parts hτ.le hK₃ (hx.norm_sq_add hy)
    ((hp.isEndField_adjointLinearised (κ := κ) hy).norm_sq_add
      (hp.isEndField_linearised (κ := κ) hx)) (fun p => by positivity)
    (fun k => h1 k ρ R g x y hρ ((hS'₂ k).trans hR) (hg.mono (hε₁ k)) hx hy)
    (fun p => (h3 ρ R g x y ⟨p.1, p.2⟩ hρ hR₃ (hg.mono hε₃) hx hy).trans_eq
      (by rw [Finset.sum_range])) (h4 ρ R g x y hρ hR₄ (hg.mono hε₄) hx hy)

end SeibergWitten.VortexEnd
