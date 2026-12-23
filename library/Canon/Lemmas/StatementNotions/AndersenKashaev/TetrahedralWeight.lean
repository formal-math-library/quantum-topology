import Canon.Lemmas.AndersenKashaev.ComplexDilogarithm
import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.AndersenKashaev.KernelMeasure
import Canon.Lemmas.AndersenKashaev.Tempered
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.Lemmas.QuantumTeichmuller.DeltaFactor
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Tetrahedral weights and the closed partition function

The weight of a shaped tetrahedron is made from one value of Faddeev's quantum dilogarithm.  Its
growth makes it a tempered distribution, and the partition function of an admissible closed shaped
triangulation converges absolutely.

## Main statements

* `StatementNotions.tetrahedralWeight_partition_converges`: the bounds on the weight, its
  temperedness, and the convergence of the partition function.
-/

open AndersenKashaev MeasureTheory Complex QuantumTeichmuller
open scoped SchwartzMap

namespace StatementNotions

/-- The exponential of `κ x` divided by the quantum dilogarithm on the line `Im z = -h` decays
exponentially with the rates `κ` on the left and `2 π h - κ` on the right, and is analytic. -/
theorem exists_norm_exp_div_le {b : ℂ} {d : ℝ} (hb : 0 < b.re) (hd : IsHeight b d) (h0 : 0 < d)
    (κ : ℝ) {h : ℝ} (H : |h| < width b / 2) :
    (∀ x : ℝ, AnalyticAt ℝ (fun x : ℝ => exp (κ * x) / exp (logPhi b d (x - h * I))) x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖exp (κ * x) / exp (logPhi b d (x - h * I))‖ ≤
        C * Real.exp (-rate κ (2 * Real.pi * h - κ) x) := by
  refine ⟨fun x => ?_, ?_⟩
  · have hL : AnalyticAt ℂ (fun z : ℂ => logPhi b d (z - h * I)) x := by
      have ho : IsOpen {z : ℂ | |z.im - h| < width b / 2} :=
        isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
          continuous_const
      refine DifferentiableOn.analyticAt (s := {z : ℂ | |z.im - h| < width b / 2})
        (fun z hz => ?_) (ho.mem_nhds (by simpa using H))
      refine DifferentiableAt.differentiableWithinAt ?_
      exact DifferentiableAt.comp (g := logPhi b d) (f := fun z : ℂ => z - h * I) z
        (hasDerivAt_logPhi hb hd (z₀ := z - h * I) (by simpa using hz)).differentiableAt
        (by fun_prop)
    have hF : AnalyticAt ℂ (fun z : ℂ => exp (κ * z) / exp (logPhi b d (z - h * I))) x :=
      (analyticAt_const.mul analyticAt_id).cexp.div hL.cexp (exp_ne_zero _)
    exact hF.restrictScalars.comp (ofRealCLM.analyticAt x)
  · obtain ⟨C, hC⟩ := exists_abs_re_logPhi_add_le hb hd h0 H
    refine ⟨Real.exp C, Real.exp_pos _, fun x => ?_⟩
    have p := abs_le.1 (hC (x - h * I) (by simp))
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
      sub_zero, add_zero, mul_one, zero_sub] at p
    rw [norm_div, norm_exp, norm_exp, ← Real.exp_sub, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    unfold rate
    split_ifs with hx
    · rw [max_eq_right hx] at p
      linarith
    · rw [max_eq_left (le_of_not_ge hx)] at p
      linarith

/-- **Andersen–Kashaev tetrahedral weights and the closed partition function.**  Let `0 < ℏ`,
`Q = ℏ ^ (-1/2)`, `b + b⁻¹ = Q` and `c_b = iQ/2`; the pairs of opposite edges of a tetrahedron are
indexed `0`, `1`, `2`.  Replacing `b` by `b⁻¹` does not change `Φ_b` on its strip.

1. For `0 < a`, `0 < c`, `a + c < 1/2` the function
   `g_{a,c}(x) = exp (2πQcx) exp (iπφ/(4ℏ)) / Φ_b(x - c_b + 2c_b a)`, where
   `φ = 4ac + 2(a - c)/3 - (2ℏ + 1)/6`, is real analytic, and for some `C`
   it is at most `C exp (2πQcx)` for `x ≤ 0` and at most `C exp (-πQ(1 - 2a - 2c)x)` for `0 ≤ x`.
2. The weight `QuantumTeichmuller.tetrahedralWeight` of a shaped tetrahedron of either sign is a
   tempered distribution: its kernel against the delta factor of `y₀ - y₁ + y₂` is
   `exp (2πi y₀(y₃ - y₂)) g(y₃ - y₂)`, or the complex conjugate of this.
3. For a closed shaped triangulation with `ℓ` surjective and `Λ` positive on the non-zero vectors of
   `ker ℓ`, the product `f` of the weights without their delta factors is continuous and decays
   exponentially on `ker ℓ`, and is integrable against the constraint measure, the normalised Haar
   measure of `ker ℓ`.  The partition function is its integral.

`QuantumTeichmuller.tetrahedralWeight_partition_converges` adds to this that the partition function
of every admissible triangulation converges. -/
theorem tetrahedralWeight_partition_converges (ħ : ℝ) (hħ : 0 < ħ) (b : ℂ)
    (hb : b + b⁻¹ = (((Real.sqrt ħ)⁻¹ : ℝ) : ℂ)) :
    let Q : ℝ := (Real.sqrt ħ)⁻¹
    let cb : ℂ := I * Q / 2
    let g : ℝ → ℝ → ℝ → ℂ := fun a c x =>
      let φ : ℝ := 4 * a * c + 2 * (a - c) / 3 - (2 * ħ + 1) / 6
      exp (2 * Real.pi * Q * c * x) * exp (I * Real.pi * φ / (4 * ħ)) /
        faddeevPhiC b (x - cb + 2 * cb * a)
    let w : ℤˣ → (Fin 3 → ℝ) → (Fin 4 → ℝ) → ℂ := fun ε α y =>
      let k : ℂ := exp (2 * Real.pi * I * y 0 * (y 3 - y 2)) *
        g (α 0 / (2 * Real.pi)) (α 2 / (2 * Real.pi)) (y 3 - y 2)
      if ε = 1 then k else starRingEnd ℂ k
    (∀ z : ℂ, |z.im| < Q / 2 → faddeevPhiC b⁻¹ z = faddeevPhiC b z) ∧
    (∀ a c : ℝ, 0 < a → 0 < c → a + c < 1 / 2 →
      AnalyticOnNhd ℝ (g a c) Set.univ ∧
      ∃ C : ℝ, (∀ x ≤ 0, ‖g a c x‖ ≤ C * Real.exp (2 * Real.pi * Q * c * x)) ∧
        ∀ x ≥ 0, ‖g a c x‖ ≤ C * Real.exp (-(Real.pi * Q * (1 - 2 * a - 2 * c) * x))) ∧
    (∀ (ε : ℤˣ) (α : Fin 3 → ℝ), (∀ j, 0 < α j) → ∑ j, α j = Real.pi →
      ∃ Z : 𝓢'(Fin 4 → ℝ, ℂ), ∀ φ : 𝓢(Fin 4 → ℝ, ℂ),
        Integrable (fun y => w ε α y * φ y) deltaFactor ∧
        Z φ = ∫ y, w ε α y * φ y ∂deltaFactor ∧
        Z φ = tetrahedralWeight b ε (α 0 / Real.pi) (α 2 / Real.pi) φ) ∧
    ∀ (X : OrderedTriangulation) (α : X.Shape), X.IsClosed →
      let ℓ : (X.Face → ℝ) →ₗ[ℝ] (X.Tet → ℝ) := LinearMap.pi fun t =>
        (LinearMap.proj (X.face t 0) : (X.Face → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (X.face t 1) +
          LinearMap.proj (X.face t 2)
      let f : (X.Face → ℝ) → ℂ := fun x =>
        ∏ t, w (X.sign t) (α.angle t) fun i => x (X.face t i)
      let Λ : (X.Face → ℝ) → ℝ := fun x => ∑ t,
        let a := α.angle t 0 / (2 * Real.pi)
        let c := α.angle t 2 / (2 * Real.pi)
        let u := x (X.face t 3) - x (X.face t 2)
        if u ≤ 0 then -(2 * Real.pi * Q * c * u) else Real.pi * Q * (1 - 2 * a - 2 * c) * u
      Function.Surjective ℓ → (∀ x ∈ LinearMap.ker ℓ, x ≠ 0 → 0 < Λ x) →
        ContinuousOn f (LinearMap.ker ℓ : Set (X.Face → ℝ)) ∧
        (∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧
          ∀ x ∈ LinearMap.ker ℓ, ‖f x‖ ≤ K * Real.exp (-(κ * ‖x‖))) ∧
        Integrable f X.constraintMeasure ∧
        α.partitionFunction b (fun _ => 1) = ∫ x, f x ∂X.constraintMeasure := by
  intro Q cb g w
  have hQ : 0 < Q := inv_pos.2 (Real.sqrt_pos.2 hħ)
  obtain ⟨hb0, hw0, hr⟩ := parameter_cases hQ hb
  obtain ⟨d, d0, hd⟩ := exists_isHeight hb0
  have hwid : width b / 2 = Q / 2 := by rw [hw0]
  have hH : ∀ a c : ℝ, 0 < a → 0 < c → a + c < 1 / 2 →
      |Q * (1 - 2 * a) / 2| < width b / 2 := fun a c ha hc hac => by
    rw [hwid, abs_lt]
    constructor <;> nlinarith
  have hi : ∀ a c : ℝ, 0 < a → 0 < c → a + c < 1 / 2 →
      AnalyticOnNhd ℝ (g a c) Set.univ ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖g a c x‖ ≤ C * Real.exp
        (-rate (2 * Real.pi * Q * c)
          (Real.pi * Q * (1 - 2 * a - 2 * c)) x) := by
    intro a c ha hc hac
    have H := hH a c ha hc hac
    obtain ⟨h1, C, hC0, hC⟩ := exists_norm_exp_div_le hb0 hd d0
      (2 * Real.pi * Q * c) H
    have hg : g a c = fun x : ℝ =>
        exp (I * Real.pi * (4 * a * c + 2 * (a - c) / 3 - (2 * ħ + 1) / 6 : ℝ) / (4 * ħ)) *
          (exp ((2 * Real.pi * Q * c : ℝ) * x) /
            exp (logPhi b d (x - (Q * (1 - 2 * a) / 2 : ℝ) * I))) := by
      funext x
      simp only [g, cb]
      rw [show (x : ℂ) - I * Q / 2 + 2 * (I * Q / 2) * a =
          x - ((Q * (1 - 2 * a) / 2 : ℝ) : ℂ) * I by push_cast; ring,
        faddeevPhiC_eq_exp_logPhi hb0 hr hd d0 (by simpa using H)]
      push_cast
      ring
    rw [hg]
    refine ⟨fun x _ => analyticAt_const.mul (h1 x), C, hC0, fun x => ?_⟩
    rw [norm_mul, norm_exp]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((hC x).trans_eq ?_)
    · rw [show I * Real.pi * (4 * a * c + 2 * (a - c) / 3 - (2 * ħ + 1) / 6 : ℝ) / (4 * ħ) =
        ((Real.pi * (4 * a * c + 2 * (a - c) / 3 - (2 * ħ + 1) / 6) / (4 * ħ) : ℝ) : ℂ) * I by
          push_cast; ring, re_ofReal_mul, I_re, mul_zero, Real.exp_zero]
    · rw [show 2 * Real.pi * (Q * (1 - 2 * a) / 2) - 2 * Real.pi * Q * c =
        Real.pi * Q * (1 - 2 * a - 2 * c) by ring]
  have hfac : ∀ (ε : ℤˣ) (α : Fin 3 → ℝ) (y : Fin 4 → ℝ),
      w ε α y = tetrahedralFactor b ε (α 0 / Real.pi) (α 2 / Real.pi) y := by
    intro ε α y
    have hħQ : (((Q : ℝ) : ℂ) ^ 2)⁻¹ = ħ := by
      rw [← ofReal_pow, ← ofReal_inv, inv_pow, inv_inv, Real.sq_sqrt hħ.le]
    have hI (z : ℂ) : z / (2 * I) = -(I * z / 2) := by
      rw [div_eq_iff (by simp)]
      linear_combination z * I_mul_I
    have hk : exp (2 * Real.pi * I * y 0 * (y 3 - y 2)) *
        g (α 0 / (2 * Real.pi)) (α 2 / (2 * Real.pi)) (y 3 - y 2) =
          tetrahedralFactor b 1 (α 0 / Real.pi) (α 2 / Real.pi) y := by
      simp only [g, cb, tetrahedralFactor, if_true, show b + b⁻¹ = Q from hb, hI]
      rw [hħQ, ← mul_div_assoc, ← mul_assoc, ← exp_add, ← exp_add]
      congr 2
      · push_cast
        field_simp
        ring_nf
        simp only [I_sq]
        ring
      · push_cast
        field_simp
        ring
    by_cases h : ε = 1
    · simpa [w, h] using hk
    · simpa [w, h, tetrahedralFactor] using congrArg (starRingEnd ℂ) hk
  have hang : ∀ α : Fin 3 → ℝ, (∀ j, 0 < α j) → ∑ j, α j = Real.pi →
      0 < α 0 / (2 * Real.pi) ∧ 0 < α 2 / (2 * Real.pi) ∧
        α 0 / (2 * Real.pi) + α 2 / (2 * Real.pi) < 1 / 2 := fun α hα hs => by
    rw [Fin.sum_univ_three] at hs
    refine ⟨div_pos (hα 0) Real.two_pi_pos, div_pos (hα 2) Real.two_pi_pos, ?_⟩
    rw [← add_div, div_lt_iff₀ Real.two_pi_pos]
    linarith [hα 1]
  have hw : ∀ (ε : ℤˣ) (α : Fin 3 → ℝ), (∀ j, 0 < α j) → ∑ j, α j = Real.pi →
      Continuous (w ε α) ∧ ∃ C : ℝ, 0 < C ∧ ∀ y : Fin 4 → ℝ, ‖w ε α y‖ ≤ C * Real.exp
        (-rate (2 * Real.pi * Q * (α 2 / (2 * Real.pi)))
          (Real.pi * Q * (1 - 2 * (α 0 / (2 * Real.pi)) - 2 * (α 2 / (2 * Real.pi))))
          (y 3 - y 2)) := by
    intro ε α hα hs
    obtain ⟨ha, hc, hac⟩ := hang α hα hs
    obtain ⟨han, C, hC0, hC⟩ := hi _ _ ha hc hac
    have hgc : Continuous (g (α 0 / (2 * Real.pi)) (α 2 / (2 * Real.pi))) :=
      continuous_iff_continuousAt.2 fun x => (han x trivial).continuousAt
    have hk : Continuous fun y : Fin 4 → ℝ => exp (2 * Real.pi * I * y 0 * (y 3 - y 2)) *
        g (α 0 / (2 * Real.pi)) (α 2 / (2 * Real.pi)) (y 3 - y 2) :=
      (by fun_prop : Continuous fun y : Fin 4 → ℝ =>
        exp (2 * Real.pi * I * y 0 * (y 3 - y 2))).mul (hgc.comp (by fun_prop))
    refine ⟨?_, C, hC0, fun y => ?_⟩
    · by_cases h : ε = 1
      · simpa [w, h] using hk
      · simpa [w, h, Function.comp_def] using continuous_conj.comp hk
    · have hn : ‖exp (2 * Real.pi * I * y 0 * (y 3 - y 2)) *
          g (α 0 / (2 * Real.pi)) (α 2 / (2 * Real.pi)) (y 3 - y 2)‖ =
          ‖g (α 0 / (2 * Real.pi)) (α 2 / (2 * Real.pi)) (y 3 - y 2)‖ := by
        rw [norm_mul, norm_exp]
        simp
      refine le_of_eq_of_le ?_ (hC (y 3 - y 2))
      rw [← hn]
      by_cases h : ε = 1 <;> simp [w, h]
  clear_value w g
  refine ⟨fun z hz => faddeevPhiC_inv hb0 hr (by rwa [hwid]), ?_, ?_, ?_⟩
  · intro a c ha hc hac
    obtain ⟨han, C, -, hC⟩ := hi a c ha hc hac
    refine ⟨han, C, fun x hx => (hC x).trans_eq ?_, fun x hx => (hC x).trans_eq ?_⟩
    · simp [rate, hx]
    · rcases hx.eq_or_lt with rfl | hx
      · simp [rate]
      · simp [rate, hx.not_ge]
  · intro ε α hα hs
    obtain ⟨hcont, C, hC0, hC⟩ := hw ε α hα hs
    obtain ⟨ha, hc, hac⟩ := hang α hα hs
    let E : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun u => ![u 0, u 0 + u 1, u 1, u 2]
        map_add' := fun u v => by funext i; fin_cases i <;> simp; ring
        map_smul' := fun r u => by funext i; fin_cases i <;> simp; ring }
    have hE : ∀ u, E u = ![u 0, u 0 + u 1, u 1, u 2] := fun u => rfl
    have hinj : Function.Injective E := fun u v huv => by
      rw [hE, hE] at huv
      funext i
      fin_cases i
      · simpa using congrFun huv 0
      · simpa using congrFun huv 2
      · simpa using congrFun huv 3
    have hbd : ∀ u : Fin 3 → ℝ, ‖w ε α (E u)‖ ≤ C := fun u => by
      refine (hC (E u)).trans (mul_le_of_le_one_right hC0.le (Real.exp_le_one_iff.2 ?_))
      rw [neg_nonpos]
      unfold rate
      have h1 := mul_pos (mul_pos Real.two_pi_pos hQ) hc
      have h2 : 0 < Real.pi * Q *
          (1 - 2 * (α 0 / (2 * Real.pi)) - 2 * (α 2 / (2 * Real.pi))) :=
        mul_pos (mul_pos Real.pi_pos hQ) (by linarith)
      split_ifs with h <;> nlinarith
    obtain ⟨T, hT⟩ := exists_clm_eq_integral_comp volume E hinj
      (hcont.comp E.continuous) hbd
    refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ T, fun φ => ?_⟩
    have h3 : Integrable (fun y => w ε α y * φ y) deltaFactor ∧
        T φ = ∫ y, w ε α y * φ y ∂deltaFactor := by
      rw [integrable_deltaFactor_iff, integral_deltaFactor]
      simpa only [hE, Function.comp_apply] using hT φ
    exact ⟨h3.1, h3.2, h3.2.trans (by simp only [tetrahedralWeight, hfac])⟩
  · intro X α _ ℓ f Λ hℓ hpos
    have hbt : ∀ t : X.Tet, Continuous (w (X.sign t) (α.angle t)) ∧ _ :=
      fun t => hw _ _ (α.angle_pos t) (α.sum_angle t)
    have hfc : Continuous f :=
      continuous_finsetProd _ fun t _ => (hbt t).1.comp
        (continuous_pi fun i => continuous_apply (X.face t i))
    choose C hC0 hC using fun t => (hbt t).2
    obtain ⟨K, κ, hK, hκ, hdec⟩ := exists_norm_prod_le
      (E := LinearMap.ker ℓ)
      (f := fun t x => w (X.sign t) (α.angle t) fun i => (x : X.Face → ℝ) (X.face t i))
      (fun t => ((LinearMap.proj (X.face t 3) : (X.Face → ℝ) →ₗ[ℝ] ℝ) -
        LinearMap.proj (X.face t 2)) ∘ₗ (LinearMap.ker ℓ).subtype)
      _ _ C (fun t x => hC t _)
      (fun x hx => by
        have h := hpos x x.2 (by simpa using hx)
        refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun t _ => ?_)
        simp only [rate, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.proj_apply, Submodule.subtype_apply, neg_mul])
    have hfi : Integrable f X.constraintMeasure := by
      obtain ⟨μ, hμ, hmap⟩ :=
        OrderedTriangulation.exists_map_subtype_eq_constraintMeasure (X := X) hℓ
      rw [← hmap]
      refine (integrable_map_measure hfc.aestronglyMeasurable
        measurable_subtype_coe.aemeasurable).2 ?_
      exact integrable_of_norm_le_exp μ (hfc.comp continuous_subtype_val) hκ
        (fun x => hdec x)
    have hf : f = α.integrand b := funext fun x => Finset.prod_congr rfl fun t _ => hfac _ _ _
    refine ⟨hfc.continuousOn, ⟨K, κ, hK, hκ, fun x hx => ?_⟩, hfi, ?_⟩
    · simpa [f] using hdec ⟨x, hx⟩
    · simpa [hf] using α.partitionFunction_eq_integral (b := b) (φ := fun _ => 1)
        (by simpa [hf] using hfi)

end StatementNotions
