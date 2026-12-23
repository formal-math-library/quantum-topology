/-
Static solutions near a line of zeros have no component in time.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.PotentialBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticField

/-!
# The component in time

Let `U` be a static solution near a line of zeros, for a closed perturbation. We show that the real
part `h` of the component in time solves `Δ h = 2 κ (|x₁|² + |y₁|²) h`, with the parts `x₁` and `y₁`
of the spinor. If `U` is near the solutions on the planes then `x₁` or `y₁` is large except near the
line, and `h` grows slowly. So it vanishes by a maximum principle.

## Main results

* `SeibergWitten.ZeroLine.fderiv_fderiv_re_eq`: the equation for `h`.
* `SeibergWitten.ZeroLine.exists_re_eq_zero`
-/

open Complex Filter InnerProductSpace Laplacian SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

/-- The derivatives of the first derivatives. -/
private theorem hasFDerivAt_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) (p v : E) :
    HasFDerivAt (fun q => fderiv ℝ f q v) ((fderiv ℝ (fderiv ℝ f) p).flip v) p := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const v p)

/-- The equation for the real part of the component in time, in terms of the four parts of the
pair. -/
private theorem fderiv_fderiv_re_eq_of_parts {s : ℝ} {c : ℝ → ℝ} {w x₀ x₁ y₀ y₁ : ℝ × ℂ → ℂ}
    {p : ℝ × ℂ} (hc : DifferentiableAt ℝ c p.1) (hw : DifferentiableAt ℝ w p)
    (hx₀ : ContDiff ℝ 2 x₀) (hx₁ : ContDiff ℝ 2 x₁) (hy₀ : ContDiff ℝ 2 y₀)
    (hy₁ : ContDiff ℝ 2 y₁)
    (hcw : (fderiv ℝ w p (0, 1) - I * fderiv ℝ w p (0, I)).im = deriv c p.1 / 2)
    (h1 : ∀ q, I * fderiv ℝ x₀ q (1, 0) - fderiv ℝ y₀ q (0, 1) - I * fderiv ℝ y₀ q (0, I) +
      s * I * (conj (x₁ q) * y₁ q) = s * I * w q)
    (h2 : I * fderiv ℝ x₁ p (1, 0) - fderiv ℝ y₁ p (0, 1) + I * fderiv ℝ y₁ p (0, I) +
      s * I * (conj (x₀ p) * y₁ p - y₀ p * x₁ p) = 0)
    (h3 : ∀ q, (fderiv ℝ x₀ q (0, 1)).im - (fderiv ℝ x₀ q (0, I)).re - (fderiv ℝ y₀ q (1, 0)).re +
      s / 2 * (‖x₁ q‖ ^ 2 - ‖y₁ q‖ ^ 2) = s / 2 * c q.1)
    (h4 : fderiv ℝ x₁ p (0, 1) + I * fderiv ℝ x₁ p (0, I) - I * fderiv ℝ y₁ p (1, 0) -
      s * I * (x₀ p * x₁ p + conj (y₀ p) * y₁ p) = 0) :
    fderiv ℝ (fderiv ℝ fun q => (y₀ q).re) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ fun q => (y₀ q).re) p (0, 1) (0, 1) +
      fderiv ℝ (fderiv ℝ fun q => (y₀ q).re) p (0, I) (0, I) =
        s ^ 2 * (‖x₁ p‖ ^ 2 + ‖y₁ p‖ ^ 2) * (y₀ p).re := by
  have hd {f : ℝ × ℂ → ℂ} (hf : ContDiff ℝ 2 f) : HasFDerivAt f (fderiv ℝ f p) p :=
    (hf.differentiable two_ne_zero p).hasFDerivAt
  have hs {f : ℝ × ℂ → ℂ} (hf : ContDiff ℝ 2 f) (v u : ℝ × ℂ) :
      fderiv ℝ (fderiv ℝ f) p v u = fderiv ℝ (fderiv ℝ f) p u v :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v u
  have h5 : HasFDerivAt _ _ p := (((((hasFDerivAt_fderiv hx₀ p (1, 0)).const_mul I).sub
    (hasFDerivAt_fderiv hy₀ p (0, 1))).sub ((hasFDerivAt_fderiv hy₀ p (0, I)).const_mul I)).add
      (((conjCLE.toContinuousLinearMap.hasFDerivAt.comp p (hd hx₁)).mul
        (hd hy₁)).const_mul (s * I))).congr_of_eventuallyEq (.of_forall fun q => (h1 q).symm)
  have h6 (v : ℝ × ℂ) := congrArg (fun L => L v) (h5.unique (hw.hasFDerivAt.const_mul (s * I)))
  have h7 : HasFDerivAt _ _ p :=
    ((((imCLM.hasFDerivAt.comp p (hasFDerivAt_fderiv hx₀ p (0, 1))).sub
      (reCLM.hasFDerivAt.comp p (hasFDerivAt_fderiv hx₀ p (0, I)))).sub
        (reCLM.hasFDerivAt.comp p (hasFDerivAt_fderiv hy₀ p (1, 0)))).add
          (((hd hx₁).norm_sq.sub (hd hy₁).norm_sq).const_mul (s / 2))).congr_of_eventuallyEq
            (.of_forall fun q => (h3 q).symm)
  have h8 := (hc.hasDerivAt.comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt).const_mul (s / 2)
  have h9 := congrArg (fun L => L (1, 0)) (h7.unique h8)
  have h10 (v : ℝ × ℂ) : fderiv ℝ (fderiv ℝ fun q => (y₀ q).re) p v v =
      (fderiv ℝ (fderiv ℝ y₀) p v v).re := by
    have h : (fun q => fderiv ℝ (fun q => (y₀ q).re) q v) = fun q => (fderiv ℝ y₀ q v).re :=
      funext fun q => congrArg (fun L => L v)
        (reCLM.hasFDerivAt.comp q (hy₀.differentiable two_ne_zero q).hasFDerivAt).fderiv
    have h' := hasFDerivAt_fderiv (reCLM.contDiff.comp hy₀) p v
    exact congrArg (fun L => L v) ((h ▸ h').unique
      (reCLM.hasFDerivAt.comp p (hasFDerivAt_fderiv hy₀ p v)))
  have h11 := h6 (0, 1)
  have h12 := h6 (0, I)
  simp [Complex.ext_iff, Complex.inner] at h9 h11 h12 h2 h4 hcw
  simp only [h10, ← normSq_eq_norm_sq, normSq_apply]
  rw [hs hx₀ (0, 1) (1, 0)] at h11
  rw [hs hx₀ (0, I) (1, 0), hs hy₀ (0, I) (0, 1)] at h12
  linear_combination -h11.1 - h12.2 - h9 + s * ((x₁ p).re * h2.2 - (x₁ p).im * h2.1) -
    s * ((y₁ p).im * h4.1 - (y₁ p).re * h4.2) + s * hcw

/-- **The equation for the component in time** of a static solution. -/
theorem fderiv_fderiv_re_eq (hκ : 0 < κ) {m : ℂ} {c : ℝ → ℝ}
    {U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    (hc : ContDiff ℝ ∞ c) (hU : ContDiff ℝ ∞ U)
    (h : ∀ p, staticValue κ c (acrossField c m) U p = 0) (p : ℝ × ℂ) :
    fderiv ℝ (fderiv ℝ fun q => ((U q).snd 0).re) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ fun q => ((U q).snd 0).re) p (0, 1) (0, 1) +
      fderiv ℝ (fderiv ℝ fun q => ((U q).snd 0).re) p (0, I) (0, I) =
        2 * κ * (‖(U p).fst 1‖ ^ 2 + ‖(U p).snd 1‖ ^ 2) * ((U p).snd 0).re := by
  obtain ⟨h0, h1, h2⟩ := staticBasis_apply
  have h3 (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ) :
      ContDiff ℝ 2 (fun q => L (U q)) ∧
        ∀ q v, fderiv ℝ (fun q => L (U q)) q v = L (fderiv ℝ U q v) :=
    ⟨L.contDiff.comp (contDiff_infty.1 hU 2), fun q v => congrArg (· v)
      (L.hasFDerivAt.comp q (hU.differentiable (by simp) q).hasFDerivAt).fderiv⟩
  have h4 (i : Fin 2) : (ContDiff ℝ 2 fun q => (U q).fst i) ∧
      ∀ q v, fderiv ℝ (fun q => (U q).fst i) q v = (fderiv ℝ U q v).fst i :=
    h3 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.fstL 2 ℝ _ _))
  have h5 (i : Fin 2) : (ContDiff ℝ 2 fun q => (U q).snd i) ∧
      ∀ q v, fderiv ℝ (fun q => (U q).snd i) q v = (fderiv ℝ U q v).snd i :=
    h3 (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.sndL 2 ℝ _ _))
  have h6 (q : ℝ × ℂ) := congrArg (fun a => (a.fst 0, a.fst 1, a.snd 0, a.snd 1)) (h q)
  simp only [staticValue, Fin.sum_univ_three, h0, h1, h2] at h6
  simp [-Prod.forall, -Real.sqrt_mul, staticSymbol, bracket, bracketFirst, bracketSecond] at h6
  have hc' := ((contDiff_infty_iff_deriv.1 hc).2.differentiable (by simp) p.1).hasDerivAt
  have hw : HasFDerivAt (acrossField c m) _ p :=
    ((conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.const_mul
      m).add ((ofRealCLM.hasFDerivAt.comp p
        ((hc'.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt).mul
          (reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt)).const_mul (I / 2))
  have h7 := fderiv_fderiv_re_eq_of_parts (s := √(2 * κ)) (hc.differentiable (by simp) p.1)
    hw.differentiableAt (h4 0).1 (h4 1).1 (h5 0).1 (h5 1).1 ?_ (fun q => ?_) ?_ (fun q => ?_) ?_
  · rw [h7, Real.sq_sqrt (by positivity)]
  · rw [hw.fderiv]
    simp
    ring
  · rw [(h4 0).2, (h5 0).2, (h5 0).2]
    linear_combination (h6 q).1
  · rw [(h4 1).2, (h5 1).2, (h5 1).2]
    linear_combination (h6 p).2.1
  · rw [(h4 0).2, (h4 0).2, (h5 0).2]
    have h8 := congrArg re (h6 q).2.2.1
    simp [-Real.sqrt_mul, ← ofReal_ofNat] at h8
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    linear_combination h8
  · rw [(h4 1).2, (h4 1).2, (h5 1).2]
    linear_combination (h6 p).2.2.2

/-- A function on the product of the line and the plane which grows and has a negative Laplacian
near the line. -/
private theorem exists_barrier {R : ℝ} (hR : 0 < R) (v : ℝ) : ∃ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ ∧
    (∀ z, Δ ψ z ≤ 4) ∧ (∀ z, ‖z‖ ≤ R → Δ ψ z ≤ -3) ∧ ∀ z, v + ‖z‖ ^ 2 / 2 ≤ ψ z := by
  have hL : ContDiff ℝ 2 fun z : ℂ => Real.log (R ^ 2 + ‖z‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun z => by positivity
  set L := v + R ^ 2 / 2 + 7 * R ^ 2 * (Real.log (14 * R ^ 2) - 1)
  let ψ : ℂ → ℝ := fun z => L + ‖z‖ ^ 2 - 7 * R ^ 2 * Real.log (R ^ 2 + ‖z‖ ^ 2)
  have h1 (z : ℂ) : Δ ψ z =
      4 - 7 * R ^ 2 * (4 * R ^ 2 / (R ^ 2 + ‖z‖ ^ 2) ^ 2) := by
    have h2 (b : ℝ) : Δ (fun z : ℂ => b * Real.log (R ^ 2 + ‖z‖ ^ 2)) z =
        b * (4 * R ^ 2 / (R ^ 2 + ‖z‖ ^ 2) ^ 2) := (laplacian_smul b hL.contDiffAt).trans
      (congrArg (b * ·) (laplacian_log_add_norm_sq (by positivity) z))
    have h3 : Δ (fun z : ℂ => L + ‖z‖ ^ 2) z = 4 := by
      refine (contDiffAt_const.laplacian_add (contDiff_norm_sq ℝ).contDiffAt).trans ?_
      rw [laplacian_norm_sq_self, congrFun laplacian_const z, Pi.zero_apply, zero_add]
    rw [← h2, ← h3]
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt.laplacian_sub
      (contDiff_const.mul hL).contDiffAt
  refine ⟨ψ, (contDiff_const.add (contDiff_norm_sq ℝ)).sub (contDiff_const.mul hL),
    fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · rw [h1]
    have : 0 ≤ 7 * R ^ 2 * (4 * R ^ 2 / (R ^ 2 + ‖z‖ ^ 2) ^ 2) := by positivity
    linarith
  · rw [h1]
    have h2 : (R ^ 2 + ‖z‖ ^ 2) ^ 2 ≤ (2 * R ^ 2) ^ 2 := by
      gcongr
      linarith [pow_le_pow_left₀ (norm_nonneg z) hz 2]
    have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * R ^ 2) (by positivity) h2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 7 * R ^ 2)
    have h5 : 7 * R ^ 2 * (4 * R ^ 2 / (2 * R ^ 2) ^ 2) = 7 := by
      field_simp
      norm_num
    linarith
  · have h2 := Real.log_le_sub_one_of_pos (x := (R ^ 2 + ‖z‖ ^ 2) / (14 * R ^ 2)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 7 * R ^ 2)
    have h4 : 7 * R ^ 2 * ((R ^ 2 + ‖z‖ ^ 2) / (14 * R ^ 2)) = (R ^ 2 + ‖z‖ ^ 2) / 2 := by
      field_simp
      norm_num
    simp only [ψ, L]
    linarith

/-- **A maximum principle** for the product of a line and the plane. The function `V` may vanish
near the line. -/
private theorem nonpos_of_laplacian_eq {h V : ℝ × ℂ → ℝ} (hh : ContDiff ℝ 2 h) {R v B : ℝ}
    (hR : 0 < R) (hv : 0 < v) (h1 : ∀ p, fderiv ℝ (fderiv ℝ h) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ h) p (0, 1) (0, 1) + fderiv ℝ (fderiv ℝ h) p (0, I) (0, I) = V p * h p)
    (hV : ∀ p, 0 ≤ V p) (hVv : ∀ p, R ≤ ‖p.2‖ → v ≤ V p) (hB : ∀ p, h p ≤ B * (1 + ‖p‖))
    (p : ℝ × ℂ) : h p ≤ 0 := by
  by_contra! hp
  obtain ⟨ψ, hψ, hψ4, hψR, hψv⟩ := exists_barrier hR (7 / v)
  have hψ0 (z : ℂ) : 0 < ψ z := lt_of_lt_of_le (by positivity) (hψv z)
  have hψp := hψ0 p.2
  obtain ⟨η, hη, hηp⟩ : ∃ η > 0, η * (p.1 ^ 2 + ψ p.2) < h p :=
    ⟨h p / (2 * (p.1 ^ 2 + ψ p.2)), by positivity, by
      field_simp
      linarith⟩
  set f : ℝ × ℂ → ℝ := fun q => h q - η * (q.1 ^ 2 + ψ q.2)
  have hf : ContDiff ℝ 2 f :=
    hh.sub (contDiff_const.mul ((contDiff_fst.pow 2).add (hψ.comp contDiff_snd)))
  have h2 : ∀ᶠ q in cocompact (ℝ × ℂ), f q ≤ 0 := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 + 4 * |B| / η)] with q hq
    have h3 : ‖q‖ ^ 2 ≤ 2 * q.1 ^ 2 + ‖q.2‖ ^ 2 := by
      rcases max_choice ‖q.1‖ ‖q.2‖ with h | h
      · rw [Prod.norm_def, h, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg q.1, sq_nonneg ‖q.2‖]
      · rw [Prod.norm_def, h]
        linarith [sq_nonneg q.1]
    have h4 : 0 ≤ 4 * |B| / η := by positivity
    have h5 : 4 * |B| ≤ η * ‖q‖ := by
      have h5 : 4 * |B| / η ≤ ‖q‖ := by linarith
      rwa [div_le_iff₀' hη] at h5
    have h6 : h q ≤ |B| * (2 * ‖q‖) := (hB q).trans (mul_le_mul (le_abs_self B) (by linarith)
      (by positivity) (abs_nonneg B))
    have h7 := mul_le_mul_of_nonneg_right h5 (norm_nonneg q)
    have h8 := mul_le_mul_of_nonneg_left (hψv q.2) hη.le
    have h9 := mul_le_mul_of_nonneg_left h3 hη.le
    have h10 : 0 < η * (7 / v) := by positivity
    simp only [f]
    linarith
  obtain ⟨w, hw⟩ := hf.continuous.exists_forall_ge' p (h2.mono fun q hq =>
    hq.trans (sub_nonneg.2 hηp.le))
  have h3 : 0 < f w := (sub_pos.2 hηp).trans_le (hw p)
  have h4 (v : ℝ × ℂ) : fderiv ℝ (fderiv ℝ h) w v v ≤
      η * (2 * v.1 ^ 2 + fderiv ℝ (fderiv ℝ ψ) w.2 v.2 v.2) := by
    have h4 : (fun q => fderiv ℝ f q v) =
        fun q => fderiv ℝ h q v - η * (2 * q.1 * v.1 + fderiv ℝ ψ q.2 v.2) := funext fun q => by
      have h4 : HasFDerivAt f _ q := (hh.differentiable two_ne_zero q).hasFDerivAt.sub
        ((((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.pow 2).add
          ((hψ.differentiable two_ne_zero q.2).hasFDerivAt.comp q
            (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt)).const_mul η)
      rw [h4.fderiv]
      simp
      ring
    have h5 := hasFDerivAt_fderiv hf w v
    rw [h4] at h5
    have h6 := h5.unique ((hasFDerivAt_fderiv hh w v).sub
      ((((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.const_mul 2).mul_const v.1).add
        ((hasFDerivAt_fderiv hψ w.2 v.2).comp w
          (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt) |>.const_mul η))
    have h7 := congrArg (fun L => L v) h6
    have h8 := StatementNotions.fderiv_fderiv_nonpos_of_isLocalMax hf.contDiffAt (.of_forall hw) v
    simp at h7
    linarith
  have h5 := h4 (1, 0)
  have h6 := h4 (0, 1)
  have h7 := h4 (0, I)
  have h8 := congrFun (laplacian_eq_iteratedFDeriv_complexPlane ψ) w.2
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h8
  have h9 : V w * h w ≤ η * (2 + Δ ψ w.2) := by
    rw [← h1, h8]
    simp at h5 h6 h7
    linarith
  have h10 : η * (7 / v) ≤ h w := by
    have h10 := mul_le_mul_of_nonneg_left (hψv w.2) hη.le
    have h11 : 0 ≤ η * (w.1 ^ 2 + ‖w.2‖ ^ 2 / 2) := by positivity
    simp only [f] at h3
    linarith
  have h11 : 0 < h w := lt_of_lt_of_le (by positivity) h10
  rcases le_total R ‖w.2‖ with h12 | h12
  · have h13 := mul_le_mul (hVv w h12) h10 (by positivity) (hV w)
    have h14 : v * (η * (7 / v)) = 7 * η := by field_simp
    linarith [mul_le_mul_of_nonneg_left (hψ4 w.2) hη.le]
  · linarith [mul_nonneg (hV w) h11.le, mul_le_mul_of_nonneg_left (hψR w.2 h12) hη.le]

/-- Away from the line the spinor is large. -/
private theorem exists_le_norm_sections_sq (hκ : 0 < κ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → ∀ z,
      4 / κ ≤ ‖m‖ ^ (2 / 3 : ℝ) * ‖z‖ ^ 2 →
        δ * fieldSize c m z ≤ ‖profileSection g z‖ ^ 2 + ‖betaSection m g z‖ ^ 2 := by
  set b : ℝ := 1 + 2 / κ
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb3 : 2 ≤ κ * b ^ 3 := by
    have h2 : b ≤ b ^ 3 := le_self_pow₀ hb three_ne_zero
    have h3 : κ * b = κ + 2 := by
      simp only [b]
      field_simp
    linarith [mul_le_mul_of_nonneg_left h2 hκ.le]
  refine ⟨(48 * κ * b ^ 3)⁻¹, by positivity, fun {c m g} hm h z hz => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  set a : ℝ := ‖m‖ ^ (2 / 3 : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have ha3 : (b * a) ^ 3 = b ^ 3 * ‖m‖ ^ 2 := by
    rw [mul_pow, ha, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hm0.le]
    norm_num
  have hl : 2 * ‖m‖ ^ 2 ≤ κ * (b * a) ^ 3 := by
    rw [ha3, ← mul_assoc]
    gcongr
  have hab : a ≤ b * a := le_mul_of_one_le_left ha0.le hb
  -- the size of the field in terms of the growth
  have h1 {l k : ℝ} (hl0 : 0 ≤ l) (hc : |c| ≤ l) (hal : a ≤ l) (hk : 0 < k)
      (hkb : k ≤ 16 * κ * b ^ 3) : (48 * κ * b ^ 3)⁻¹ * fieldSize c m z ≤ growth l m z / k := by
    have h1 := le_growth l m z
    have h2 : ‖m‖ * ‖z‖ ≤ growth l m z :=
      Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact le_add_of_nonneg_left (sq_nonneg l))
    have h3 : fieldSize c m z ≤ 3 * growth l m z := by
      rw [fieldSize]
      linarith
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans
      (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (hl0.trans h1) hk hkb))
    field_simp
    ring
  rcases le_or_gt |c| (b * a) with hc | hc
  · exact (h1 (by positivity) hc hab (k := 16 * κ * b ^ 3) (by positivity) le_rfl).trans
      ((h.le_norm_betaSection_sq hκ hm (by positivity) hc hl (by linarith) ha3.le z).trans
        (le_add_of_nonneg_left (sq_nonneg _)))
  · have hl' : 2 * ‖m‖ ^ 2 ≤ κ * |c| ^ 3 := hl.trans (by gcongr)
    rcases le_total c 0 with h0 | h0
    · rw [abs_of_nonpos h0] at hc hl'
      exact (h1 (by linarith) (abs_of_nonpos h0).le (hab.trans hc.le) (by norm_num)
        (by linarith)).trans ((h.le_norm_betaSection_sq_of_neg hκ hm (by linarith) hl' z).trans
          (le_add_of_nonneg_left (sq_nonneg _)))
    · rw [abs_of_nonneg h0] at hc hl'
      have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
      have h3 : 4 / (κ * c) ≤ ‖z‖ ^ 2 := by
        rw [← div_div, div_le_iff₀' hc0]
        exact hz.trans (by gcongr; exact hab.trans hc.le)
      have hz0 : 0 < ‖z‖ ^ 2 := lt_of_lt_of_le (by positivity) h3
      refine (h1 h0 (abs_of_nonneg h0).le (hab.trans hc.le) (k := 4) (by norm_num)
        (by linarith)).trans (le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _)))
      rw [(norm_sections_sq m g z).1]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.le_exp hκ hm hc0 z) hz0.le)
      have h4 := h0.trans (le_growth c m z)
      rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h3 h4]

/-- **Static solutions near the solutions on the planes** have no component in time. -/
theorem exists_re_eq_zero (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ∀ {m : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ},
    m ≠ 0 → ContDiff ℝ ∞ c → (∀ t, IsPotential κ (c t) m (g t)) → (∀ t, |deriv c t| ≤ ε * ‖m‖) →
    ∀ {U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))},
      ContDiff ℝ ∞ U → (∀ p, staticValue κ c (acrossField c m) U p = 0) →
      (∀ p, ‖U p - planePair κ m g p‖ ≤ ε * √(fieldSize (c p.1) m p.2)) → ∀ p,
        ((U p).snd 0).re = 0 := by
  obtain ⟨δ, hδ, h1⟩ := exists_le_norm_sections_sq hκ
  refine ⟨√δ / 2, by positivity, fun {m c g} hm hc hg hcm {U} hU h hUg p => ?_⟩
  set ε := √δ / 2
  have hε : ε ^ 2 = δ / 4 := by
    rw [div_pow, Real.sq_sqrt hδ.le]
    norm_num
  have hm0 := norm_pos_iff.2 hm
  set a : ℝ := ‖m‖ ^ (2 / 3 : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have hF (q : ℝ × ℂ) : a ≤ fieldSize (c q.1) m q.2 := le_add_of_nonneg_left (by positivity)
  have hd (q : ℝ × ℂ) : ‖(U q).fst 1 - profileSection (g q.1) q.2‖ ^ 2 + ‖(U q).snd 0‖ ^ 2 +
      ‖(U q).snd 1 - betaSection m (g q.1) q.2‖ ^ 2 ≤ ε ^ 2 * fieldSize (c q.1) m q.2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hUg q) 2
    rw [mul_pow, Real.sq_sqrt (ha0.le.trans (hF q)), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h2
    simp [-Real.sqrt_mul, planePair] at h2
    linarith [sq_nonneg ‖(U q).fst 0 - realConnection (g q.1) q.2 / √(2 * κ)‖]
  -- the spinor is large away from the line
  have h2 (q : ℝ × ℂ) (hq : √(4 / (κ * a)) ≤ ‖q.2‖) :
      κ * δ * a / 2 ≤ 2 * κ * (‖(U q).fst 1‖ ^ 2 + ‖(U q).snd 1‖ ^ 2) := by
    have h3 := (Real.sqrt_le_left (norm_nonneg _)).1 hq
    rw [← div_div, div_le_iff₀' ha0] at h3
    have h4 := h1 hm (hg q.1) q.2 h3
    have h5 (z w : ℂ) : ‖w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖z - w‖ ^ 2 := by
      have h5 := pow_le_pow_left₀ (norm_nonneg w) (norm_le_norm_add_norm_sub z w) 2
      linarith [sq_nonneg (‖z‖ - ‖z - w‖)]
    have h6 := h5 ((U q).fst 1) (profileSection (g q.1) q.2)
    have h7 := h5 ((U q).snd 1) (betaSection m (g q.1) q.2)
    have h8 := hd q
    rw [hε] at h8
    have h9 : δ * a ≤ 4 * (‖(U q).fst 1‖ ^ 2 + ‖(U q).snd 1‖ ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left (hF q) hδ.le, sq_nonneg ‖(U q).snd 0‖]
    linarith [mul_le_mul_of_nonneg_left h9 hκ.le]
  -- the component grows slowly
  have h3 (q : ℝ × ℂ) : |((U q).snd 0).re| ≤
      ε * (1 + |c 0| + a + (ε + 1) * ‖m‖) * (1 + ‖q‖) := by
    have h3 : fieldSize (c q.1) m q.2 ≤ |c 0| + a + (ε + 1) * ‖m‖ * ‖q‖ := by
      have h3 := convex_univ.norm_image_sub_le_of_norm_deriv_le (x := 0) (y := q.1)
        (fun t _ => hc.differentiable (by simp) t) (fun t _ => hcm t) trivial trivial
      rw [sub_zero] at h3
      have h4 := mul_le_mul_of_nonneg_left (norm_fst_le q) (by positivity : 0 ≤ ε * ‖m‖)
      have h5 := mul_le_mul_of_nonneg_left (norm_snd_le q) hm0.le
      have h6 := norm_le_norm_add_norm_sub' (c q.1) (c 0)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h6
      rw [fieldSize]
      linarith
    have h4 : |((U q).snd 0).re| ≤ ε * √(fieldSize (c q.1) m q.2) := by
      refine (abs_re_le_norm _).trans (le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, Real.sq_sqrt (ha0.le.trans (hF q))]
      linarith [hd q, sq_nonneg ‖(U q).fst 1 - profileSection (g q.1) q.2‖,
        sq_nonneg ‖(U q).snd 1 - betaSection m (g q.1) q.2‖]
    have h5 : √(fieldSize (c q.1) m q.2) ≤ 1 + fieldSize (c q.1) m q.2 := by
      have h5 := ha0.le.trans (hF q)
      exact Real.sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (fieldSize (c q.1) m q.2)]⟩
    refine h4.trans ?_
    rw [mul_assoc]
    gcongr
    have h6 : 0 ≤ (1 + |c 0| + a) * ‖q‖ + (ε + 1) * ‖m‖ := by positivity
    linarith
  have h4 := fderiv_fderiv_re_eq hκ hc hU h
  have h5 (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℝ) :
      ContDiff ℝ 2 fun q => L (U q) := L.contDiff.comp (contDiff_infty.1 hU 2)
  have h6 : ContDiff ℝ 2 fun q => ((U q).snd 0).re := h5 (reCLM.comp
    (((EuclideanSpace.proj 0).restrictScalars ℝ).comp (WithLp.sndL 2 ℝ _ _)))
  refine le_antisymm ?_ (neg_nonpos.1 ?_)
  · exact nonpos_of_laplacian_eq h6 (by positivity) (by positivity) h4 (fun q => by positivity) h2
      (fun q => (le_abs_self _).trans (h3 q)) p
  · refine nonpos_of_laplacian_eq h6.neg (by positivity) (by positivity) (fun q => ?_)
      (fun q => by positivity) h2 (fun q => (neg_le_abs _).trans (h3 q)) p
    have h7 : fderiv ℝ (fun q => -((U q).snd 0).re) =
        fun q => -fderiv ℝ (fun q => ((U q).snd 0).re) q := funext fun q => fderiv_fun_neg
    rw [h7, fderiv_fun_neg]
    simp only [neg_apply]
    linear_combination -h4 q

end SeibergWitten.ZeroLine
