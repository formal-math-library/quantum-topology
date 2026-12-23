/-
The linearised equations near a line of zeros change slowly with the constant.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Family
import Canon.Lemmas.SeibergWitten.ZeroLine.Coercive
import Canon.Lemmas.SeibergWitten.ZeroLine.Variation

/-!
# The derivative of the linearised equations in the constant

The coefficients of the linearised equations change with the constant `c` by products with the
derivative `f` of the potential, and the connection changes by derivatives of `f`. In the pairing
with a second pair we move these derivatives to the pairs, where the linearised equations bound
them. As `f` is small, the pairing is bounded by the linearised equations of both pairs.

## Main result

* `SeibergWitten.ZeroLine.exists_abs_integral_deriv_le`: the bound of the pairing.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c : ℝ} {m : ℂ} {G : ℝ → ℂ → ℝ} {x y x' y' : ℂ → EuclideanSpace ℂ (Fin 2)}

private theorem hasDerivAt_pair {f g : ℝ → ℂ} {f' g' : ℂ} (hf : HasDerivAt f f' c)
    (hg : HasDerivAt g g' c) : HasDerivAt (fun t => !₂[f t, g t]) !₂[f', g'] c := by
  have h : HasDerivAt (fun t => ![f t, g t]) ![f', g'] c := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.hasFDerivAt.comp_hasDerivAt c h

private theorem re_pairing (s f : ℝ) (a b p q x₀ x₁ y₀ y₁ X₀ X₁ Y₀ Y₁ dx dy dX dY : ℂ) :
    (conj X₀ * (I * s * conj (f * a) * y₁ + s * (I * conj x₁ * (-f * b))) +
      conj X₁ * (-(2 * conj p * y₁) - I * s * (f * a) * y₀ + s * (I * conj x₀ * (-f * b))) +
      (conj Y₀ * (I * s * conj (f * a) * x₁ - s * (I * (-f * b) * conj y₁)) +
      conj Y₁ * (-(2 * p * x₁) - I * s * (f * a) * x₀ - s * (I * (-f * b) * conj y₀)))).re =
    (f * (conj y₁ * (dX - I * q * X₁ - I * s * a * X₀ - s * (I * b * conj Y₀)) -
        X₁ * conj (-(dy - I * conj q * y₁) - I * s * a * y₀ + s * (I * conj x₀ * b)) +
        (conj Y₁ * (dx - I * q * x₁ - I * s * a * x₀ - s * (I * b * conj y₀)) -
          x₁ * conj (-(dY - I * conj q * Y₁) - I * s * a * Y₀ + s * (I * conj X₀ * b)))) +
      2 * I * s * f * (conj y₀ * (conj a * X₁ + b * conj Y₁) +
        conj Y₀ * (conj a * x₁ + b * conj y₁))).re -
      (2 * p * (X₁ * conj y₁ + x₁ * conj Y₁) +
        f * (dX * conj y₁ + X₁ * conj dy + (dx * conj Y₁ + x₁ * conj dY))).re := by
  simp
  ring

section Derivative

variable (hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2) {f : ℂ → ℝ}
  (hf : ∀ w, HasDerivAt (fun c => G c w) (f w) c) (z : ℂ)
include hG hf

/-- The derivative of the linearised equations in the constant. -/
private theorem deriv_hessian :
    deriv (fun c => (hessian κ m (G c) x y z).fst) c =
        !₂[I * √(2 * κ) * conj (f z * profileSection (G c) z) * y z 1 +
            √(2 * κ) * (I * conj (x z 1) * (-f z * betaSection m (G c) z)),
          -(2 * conj (wirtingerBar (fun w => (f w : ℂ)) z) * y z 1) -
              I * √(2 * κ) * (f z * profileSection (G c) z) * y z 0 +
            √(2 * κ) * (I * conj (x z 0) * (-f z * betaSection m (G c) z))] ∧
      deriv (fun c => (hessian κ m (G c) x y z).snd) c =
        !₂[I * √(2 * κ) * conj (f z * profileSection (G c) z) * x z 1 -
            √(2 * κ) * (I * (-f z * betaSection m (G c) z) * conj (y z 1)),
          -(2 * wirtingerBar (fun w => (f w : ℂ)) z * x z 1) -
              I * √(2 * κ) * (f z * profileSection (G c) z) * x z 0 -
            √(2 * κ) * (I * (-f z * betaSection m (G c) z) * conj (y z 0))] := by
  have hα : HasDerivAt (fun c => profileSection (G c) z) (f z * profileSection (G c) z) c := by
    refine ((hf z).exp.ofReal_comp.const_mul z).congr_deriv ?_
    rw [profileSection]
    push_cast
    ring
  have hβ : HasDerivAt (fun c => betaSection m (G c) z) (-f z * betaSection m (G c) z) c := by
    refine ((hf z).fun_neg.exp.ofReal_comp.const_mul m).congr_deriv ?_
    rw [betaSection]
    push_cast
    ring
  have hq : HasDerivAt (fun c => realConnection (G c) z)
      (-(2 * I * wirtingerBar (fun w => (f w : ℂ)) z)) c := by
    have h2 := (hasDerivAt_wirtinger (η := fun c z => (G c z : ℂ))
      (ofRealCLM.contDiff.comp hG) c z).2
    simp only [fun w => (hf w).ofReal_comp.deriv] at h2
    exact (h2.const_mul (2 * I)).fun_neg
  have hc {h : ℝ → ℂ} {h' : ℂ} (hh : HasDerivAt h h' c) :
      HasDerivAt (fun c => conj (h c)) (conj h') c :=
    conjCLE.hasFDerivAt.comp_hasDerivAt c hh
  constructor
  · have h1 : (fun c => (hessian κ m (G c) x y z).fst) = fun c =>
        !₂[-(2 * wirtingerBar (fun w => y w 0) z) +
              I * √(2 * κ) * conj (profileSection (G c) z) * y z 1 +
            √(2 * κ) * (I * conj (x z 1) * betaSection m (G c) z),
          -(2 * wirtinger (fun w => y w 1) z - I * conj (realConnection (G c) z) * y z 1) -
              I * √(2 * κ) * profileSection (G c) z * y z 0 +
            √(2 * κ) * (I * conj (x z 0) * betaSection m (G c) z)] := by
      funext c
      ext i
      fin_cases i <;> simp [hessian, hessianFirst, adjointLinearised, bracketFirst, del]
    rw [h1]
    refine (hasDerivAt_pair (((((hc hα).const_mul _).mul_const _).const_add _).add
      ((hβ.const_mul _).const_mul _)) ((((((((hc hq).const_mul I).mul_const _).const_sub _).neg.sub
        ((hα.const_mul _).mul_const _))).add ((hβ.const_mul _).const_mul _)).congr_deriv ?_)).deriv
    simp only [map_neg, map_mul, conj_I, conj_ofNat]
    linear_combination 2 * conj (wirtingerBar (fun w => (f w : ℂ)) z) * y z 1 * I_sq
  · have h1 : (fun c => (hessian κ m (G c) x y z).snd) = fun c =>
        !₂[2 * wirtinger (fun w => x w 0) z + I * √(2 * κ) * conj (profileSection (G c) z) * x z 1 -
            √(2 * κ) * (I * betaSection m (G c) z * conj (y z 1)),
          2 * wirtingerBar (fun w => x w 1) z - I * realConnection (G c) z * x z 1 -
              I * √(2 * κ) * profileSection (G c) z * x z 0 -
            √(2 * κ) * (I * betaSection m (G c) z * conj (y z 0))] := by
      funext c
      ext i
      fin_cases i <;> simp [hessian, hessianSecond, linearised, dbar]
    rw [h1]
    refine (hasDerivAt_pair (((((hc hα).const_mul _).mul_const _).const_add _).sub
      (((hβ.const_mul _).mul_const _).const_mul _)) ((((((hq.const_mul I).mul_const _).const_sub
        _).sub ((hα.const_mul _).mul_const _)).sub
          (((hβ.const_mul _).mul_const _).const_mul _)).congr_deriv ?_)).deriv
    linear_combination 2 * wirtingerBar (fun w => (f w : ℂ)) z * x z 1 * I_sq

/-- The pairing of the derivative with a second pair. -/
private theorem re_inner_deriv (hx : DifferentiableAt ℝ x z) (hy : DifferentiableAt ℝ y z)
    (hx' : DifferentiableAt ℝ x' z) (hy' : DifferentiableAt ℝ y' z) (hfd : DifferentiableAt ℝ f z) :
    (inner ℂ (x' z) (deriv (fun c => (hessian κ m (G c) x y z).fst) c) +
        inner ℂ (y' z) (deriv (fun c => (hessian κ m (G c) x y z).snd) c)).re =
      (f z * (conj (y z 1) * (hessian κ m (G c) x' y' z).snd 1 -
          x' z 1 * conj ((hessian κ m (G c) x y z).fst 1) +
          (conj (y' z 1) * (hessian κ m (G c) x y z).snd 1 -
            x z 1 * conj ((hessian κ m (G c) x' y' z).fst 1))) +
        2 * I * √(2 * κ) * f z * (conj (y z 0) * (conj (profileSection (G c) z) * x' z 1 +
            betaSection m (G c) z * conj (y' z 1)) +
          conj (y' z 0) * (conj (profileSection (G c) z) * x z 1 +
            betaSection m (G c) z * conj (y z 1)))).re -
      (2 * wirtingerBar
        (fun w => (f w : ℂ) * (x' w 1 * conj (y w 1) + x w 1 * conj (y' w 1))) z).re := by
  have hc {y : ℂ → EuclideanSpace ℂ (Fin 2)} (hy : DifferentiableAt ℝ y z) :
      DifferentiableAt ℝ (fun w => conj (y w 1)) z :=
    conjCLE.differentiableAt.comp z (differentiableAt_apply hy 1)
  have h1 := differentiableAt_apply hx 1
  have h1' := differentiableAt_apply hx' 1
  obtain ⟨h2, h3⟩ := deriv_hessian (κ := κ) (m := m) (x := x) (y := y) hG hf z
  have h4 : DifferentiableAt ℝ (fun w => (f w : ℂ)) z := ofRealCLM.differentiableAt.comp z hfd
  have h5 := (wirtinger_mul h4 ((h1'.fun_mul (hc hy)).fun_add (h1.fun_mul (hc hy')))).2
  rw [(wirtinger_add (h1'.fun_mul (hc hy)) (h1.fun_mul (hc hy'))).2, (wirtinger_mul h1' (hc hy)).2,
    (wirtinger_mul h1 (hc hy')).2, (wirtinger_conj (differentiableAt_apply hy 1)).2,
      (wirtinger_conj (differentiableAt_apply hy' 1)).2] at h5
  have h6 := re_pairing √(2 * κ) (f z) (profileSection (G c) z) (betaSection m (G c) z)
    (wirtingerBar (fun w => (f w : ℂ)) z) (realConnection (G c) z) (x z 0) (x z 1) (y z 0) (y z 1)
    (x' z 0) (x' z 1) (y' z 0) (y' z 1) (2 * wirtingerBar (fun w => x w 1) z)
    (2 * wirtinger (fun w => y w 1) z) (2 * wirtingerBar (fun w => x' w 1) z)
    (2 * wirtinger (fun w => y' w 1) z)
  have h7 (v : EuclideanSpace ℂ (Fin 2)) (a b : ℂ) :
      inner ℂ v !₂[a, b] = conj (v 0) * a + conj (v 1) * b := by
    simp [PiLp.inner_apply, mul_comm]
  rw [h2, h3, h5, h7, h7]
  refine h6.trans (congrArg₂ (fun a b : ℂ => a.re - b.re) ?_ ?_)
  · simp [hessian, hessianFirst, hessianSecond, adjointLinearised, linearised, bracketFirst, dbar,
      del]
  · simp only [map_mul, conj_ofNat]
    ring

end Derivative

section Bound

private theorem norm_mul_add_mul_le {a b c d : ℂ} {n k : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (h1 : ‖a‖ ^ 2 + ‖c‖ ^ 2 ≤ n ^ 2) (h2 : ‖b‖ ^ 2 + ‖d‖ ^ 2 ≤ k ^ 2) :
    ‖a * b + c * d‖ ≤ n * k := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hn hk) |>.2
  rw [mul_pow]
  exact (norm_mul_add_mul_sq_le a b c d).trans (mul_le_mul h1 h2 (by positivity) (sq_nonneg n))

private theorem norm_pairing_le {s f n n' k k' D : ℝ} {a b x₁ y₀ y₁ X₁ Y₀ Y₁ S₁ S₂ T₁ T₂ : ℂ}
    (hs : 0 ≤ s) (hn : 0 ≤ n) (hn' : 0 ≤ n') (hk : 0 ≤ k) (hk' : 0 ≤ k') (hD : 0 ≤ D)
    (hx : ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2 ≤ n ^ 2) (hX : ‖X₁‖ ^ 2 + ‖Y₁‖ ^ 2 ≤ n' ^ 2)
    (hS : ‖S₁‖ ^ 2 + ‖S₂‖ ^ 2 ≤ k ^ 2) (hT : ‖T₁‖ ^ 2 + ‖T₂‖ ^ 2 ≤ k' ^ 2)
    (ha : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ D ^ 2) :
    ‖f * (conj y₁ * T₂ - X₁ * conj S₁ + (conj Y₁ * S₂ - x₁ * conj T₁)) +
        2 * I * s * f * (conj y₀ * (conj a * X₁ + b * conj Y₁) +
          conj Y₀ * (conj a * x₁ + b * conj y₁))‖ ≤
      |f| * (n * (k' + 2 * s * (D * ‖Y₀‖)) + n' * (k + 2 * s * (D * ‖y₀‖))) := by
  have h1 : ‖conj y₁ * T₂ + -x₁ * conj T₁‖ ≤ n * k' :=
    norm_mul_add_mul_le hn hk' (by rwa [norm_neg, norm_conj, add_comm])
      (by rwa [norm_conj, add_comm])
  have h2 : ‖conj Y₁ * S₂ + -X₁ * conj S₁‖ ≤ n' * k :=
    norm_mul_add_mul_le hn' hk (by rwa [norm_neg, norm_conj, add_comm])
      (by rwa [norm_conj, add_comm])
  have h3 : ‖conj a * X₁ + b * conj Y₁‖ ≤ D * n' :=
    norm_mul_add_mul_le hD hn' (by rwa [norm_conj]) (by rwa [norm_conj])
  have h4 : ‖conj a * x₁ + b * conj y₁‖ ≤ D * n :=
    norm_mul_add_mul_le hD hn (by rwa [norm_conj]) (by rwa [norm_conj])
  have h5 : f * (conj y₁ * T₂ - X₁ * conj S₁ + (conj Y₁ * S₂ - x₁ * conj T₁)) +
      2 * I * s * f * (conj y₀ * (conj a * X₁ + b * conj Y₁) +
        conj Y₀ * (conj a * x₁ + b * conj y₁)) =
      f * ((conj y₁ * T₂ + -x₁ * conj T₁) + (conj Y₁ * S₂ + -X₁ * conj S₁) +
        (2 * s : ℝ) * (I * (conj y₀ * (conj a * X₁ + b * conj Y₁) +
          conj Y₀ * (conj a * x₁ + b * conj y₁)))) := by
    push_cast
    ring
  rw [h5, norm_mul, norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add₃_le).trans ?_) (abs_nonneg f)
  have h6 : ‖conj y₀ * (conj a * X₁ + b * conj Y₁) + conj Y₀ * (conj a * x₁ + b * conj y₁)‖ ≤
      ‖y₀‖ * (D * n') + ‖Y₀‖ * (D * n) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_conj, norm_conj]
    gcongr
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_I, one_mul]
  linarith [mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * s by positivity)]

private theorem integral_mul_le {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hf0 : ∀ z, 0 ≤ f z)
    (hg0 : ∀ z, 0 ≤ g z) : ∫ z, f z * g z ≤ √(∫ z, f z ^ 2) * √(∫ z, g z ^ 2) := by
  have := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hf0) (.of_forall hg0) (hf.memLp_of_hasCompactSupport hfc (μ := volume))
    (hg.memLp_of_hasCompactSupport hgc)
  simpa [Real.sqrt_eq_rpow] using this

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
  (hxc : HasCompactSupport x) (hyc : HasCompactSupport y)
include hg hx hy hxc hyc

private theorem integral_size_sq_le (hκ : 0 ≤ κ) :
    Continuous (fun z => ‖hessian κ m g x y z‖ + 2 * √(2 * κ) * (√(density m g z) * ‖y z 0‖)) ∧
      HasCompactSupport (fun z => ‖hessian κ m g x y z‖ +
        2 * √(2 * κ) * (√(density m g z) * ‖y z 0‖)) ∧
      ∫ z, (‖hessian κ m g x y z‖ + 2 * √(2 * κ) * (√(density m g z) * ‖y z 0‖)) ^ 2 ≤
        10 * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  have h0 := hasCompactSupport_apply hyc 0
  refine ⟨(contDiff_hessian hg hx hy).continuous.norm.add (continuous_const.mul
    ((continuous_density hg).sqrt.mul (contDiff_apply hy 0).continuous.norm)),
    (hasCompactSupport_hessian hxc hyc).norm.add h0.norm.mul_left.mul_left, ?_⟩
  obtain ⟨hi1, hi2⟩ := integrable_productVariation (m := m) hg hx hy hxc hyc
  have hi3 := integrable_comp_hessian (κ := κ) (m := m) hg hx hy hxc hyc (f := fun a => ‖a‖ ^ 2)
    (by fun_prop) (by simp)
  have h1 := integral_mono_of_nonneg (μ := volume)
    (f := fun z => (‖hessian κ m g x y z‖ + 2 * √(2 * κ) * (√(density m g z) * ‖y z 0‖)) ^ 2)
    (.of_forall fun z => sq_nonneg _)
    ((hi3.const_mul 2).fun_add ((hi1.fun_add hi2).const_mul (8 * (2 * κ)))) (.of_forall fun z => ?_)
  · rw [integral_add (hi3.const_mul _) ((hi1.fun_add hi2).const_mul _), integral_const_mul,
      integral_const_mul, mul_assoc 8] at h1
    linarith [integral_productVariation_le (m := m) hg hx hy hxc hyc hκ]
  · have h2 : (2 * √(2 * κ) * (√(density m g z) * ‖y z 0‖)) ^ 2 =
        4 * (2 * κ) * (density m g z * ‖y z 0‖ ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (density_nonneg m g z)]
      ring
    have h3 : 0 ≤ 8 * (2 * κ) * ‖productVariation m g x y z‖ ^ 2 := by positivity
    dsimp only
    linarith [sq_nonneg (‖hessian κ m g x y z‖ - 2 * √(2 * κ) * (√(density m g z) * ‖y z 0‖))]

end Bound

/-- **The linearised equations change slowly** with the constant. -/
theorem exists_abs_integral_deriv_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {G : ℝ → ℂ → ℝ},
    m ≠ 0 → (∀ c, IsPotential κ c m (G c)) → ∀ (c : ℝ) (x y x' y' : ℂ → EuclideanSpace ℂ (Fin 2)),
      ContDiff ℝ ∞ x → ContDiff ℝ ∞ y → HasCompactSupport x → HasCompactSupport y →
      ContDiff ℝ ∞ x' → ContDiff ℝ ∞ y' → HasCompactSupport x' → HasCompactSupport y' →
        ‖m‖ * |∫ z, (inner ℂ (x' z) (deriv (fun c => (hessian κ m (G c) x y z).fst) c) +
            inner ℂ (y' z) (deriv (fun c => (hessian κ m (G c) x y z).snd) c)).re| ≤
          C * (√(∫ z, ‖hessian κ m (G c) x y z‖ ^ 2) *
            √(∫ z, ‖hessian κ m (G c) x' y' z‖ ^ 2)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_le_hessian hκ
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_deriv_le hκ
  refine ⟨2 * C₂ * √(10 * C₁), by positivity, fun {m G} hm hG c x y x' y' hx hy hxc hyc hx' hy' hxc'
    hyc' => ?_⟩
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hGs := contDiff_of_isPotential hκ hm hG
  set f : ℂ → ℝ := fun w => deriv (fun c => G c w) c with hf
  have hfd (w : ℂ) : HasDerivAt (fun c => G c w) (f w) c :=
    (hasDerivAt_time hGs c w).differentiableAt.hasDerivAt
  have hfs : ContDiff ℝ ∞ f := contDiff_slice (x := fun c w => deriv (fun c => G c w) c)
    (contDiff_deriv hGs) c
  have hg := (hG c).contDiff
  set l := √(‖m‖ ^ (4 / 3 : ℝ) + c ^ 2) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  -- the size of a pair
  set N : (ℂ → EuclideanSpace ℂ (Fin 2)) → (ℂ → EuclideanSpace ℂ (Fin 2)) → ℂ → ℝ :=
    fun x y z => √(‖x z‖ ^ 2 + ‖y z‖ ^ 2) with hN
  set M : (ℂ → EuclideanSpace ℂ (Fin 2)) → (ℂ → EuclideanSpace ℂ (Fin 2)) → ℂ → ℝ :=
    fun x y z => ‖hessian κ m (G c) x y z‖ +
      2 * √(2 * κ) * (√(density m (G c) z) * ‖y z 0‖) with hM
  have key {x y x' y' : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
      (hxc : HasCompactSupport x) (hyc : HasCompactSupport y) (hx' : ContDiff ℝ ∞ x')
      (hy' : ContDiff ℝ ∞ y') (hxc' : HasCompactSupport x') (hyc' : HasCompactSupport y') :
      Integrable (fun z => N x y z * M x' y' z) ∧ ‖m‖ * ∫ z, N x y z * M x' y' z ≤
        l * √(10 * C₁) * (√(∫ z, ‖hessian κ m (G c) x y z‖ ^ 2) *
          √(∫ z, ‖hessian κ m (G c) x' y' z‖ ^ 2)) := by
    have h3 : Continuous (N x y) :=
      ((hx.continuous.norm.pow 2).add (hy.continuous.norm.pow 2)).sqrt
    have h4 : HasCompactSupport (N x y) :=
      hxc.comp₂_left hyc (m := fun a b => √(‖a‖ ^ 2 + ‖b‖ ^ 2)) (by simp)
    obtain ⟨h5, h6, h7⟩ := integral_size_sq_le (m := m) hg hx' hy' hxc' hyc' hκ.le
    refine ⟨(h3.mul h5).integrable_of_hasCompactSupport h4.mul_right, ?_⟩
    have h8 := h1 hm (hG c) x y hx hy hxc hyc
    have h9 : ∫ z, N x y z ^ 2 = ∫ z, (‖x z‖ ^ 2 + ‖y z‖ ^ 2) :=
      integral_congr_ae (.of_forall fun z => Real.sq_sqrt (by positivity))
    rw [← h9, ← Real.sq_sqrt (show 0 ≤ ‖m‖ ^ (4 / 3 : ℝ) + c ^ 2 by positivity), ← hl] at h8
    have h10 := integral_mul_le h3 h5 h4 h6 (fun z => Real.sqrt_nonneg _) fun z => by positivity
    have h11 := Real.sqrt_le_sqrt h8
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm0.le, Real.sqrt_mul (by positivity),
      Real.sqrt_mul hC₁.le, Real.sqrt_sq hl0.le] at h11
    have h12 := Real.sqrt_le_sqrt h7
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 10 by norm_num)] at h12
    refine (mul_le_mul_of_nonneg_left h10 hm0.le).trans ?_
    rw [← mul_assoc, Real.sqrt_mul (by norm_num) C₁]
    refine (mul_le_mul h11 h12 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    ring
  obtain ⟨h3, h4⟩ := key hx hy hxc hyc hx' hy' hxc' hyc'
  obtain ⟨h5, h6⟩ := key hx' hy' hxc' hyc' hx hy hxc hyc
  set P : ℂ → ℝ := fun z => (inner ℂ (x' z) (deriv (fun c => (hessian κ m (G c) x y z).fst) c) +
    inner ℂ (y' z) (deriv (fun c => (hessian κ m (G c) x y z).snd) c)).re with hP
  have h7 : |∫ z, P z| ≤ C₂ / l * ((∫ z, N x y z * M x' y' z) + ∫ z, N x' y' z * M x y z) := by
    have hcs {y : ℂ → EuclideanSpace ℂ (Fin 2)} (hy : ContDiff ℝ ∞ y) :
        ContDiff ℝ ∞ fun w => conj (y w 1) := conjCLE.contDiff.comp (contDiff_apply hy 1)
    have hW : ContDiff ℝ ∞ fun w => (f w : ℂ) * (x' w 1 * conj (y w 1) + x w 1 * conj (y' w 1)) :=
      (ofRealCLM.contDiff.comp hfs).mul
        (((contDiff_apply hx' 1).mul (hcs hy)).add ((contDiff_apply hx 1).mul (hcs hy')))
    have hWc : HasCompactSupport fun w =>
        (f w : ℂ) * (x' w 1 * conj (y w 1) + x w 1 * conj (y' w 1)) :=
      ((hasCompactSupport_apply hxc' 1).mul_right.add
        (hasCompactSupport_apply hxc 1).mul_right).mul_left
    have hWi := ((contDiff_wirtinger hW).2.continuous.integrable_of_hasCompactSupport
      (μ := volume) (hasCompactSupport_wirtinger hWc).2).const_mul 2
    have h0 := integral_re hWi
    rw [integral_const_mul, (integral_wirtinger_eq_zero (hW.of_le (by simp)) hWc).2, mul_zero,
      map_zero] at h0
    by_cases hPi : Integrable P
    · have h8 := integral_add hPi hWi.re
      rw [h0, add_zero] at h8
      rw [← h8, ← integral_add h3 h5, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((h3.fun_add h5).const_mul _) (.of_forall fun z => ?_)
      have h9 := re_inner_deriv (κ := κ) (m := m) hGs hfd z (hx.differentiable (by simp) z)
        (hy.differentiable (by simp) z) (hx'.differentiable (by simp) z)
        (hy'.differentiable (by simp) z) (hfs.differentiable (by simp) z)
      have hle (x y : ℂ → EuclideanSpace ℂ (Fin 2)) : ‖x z 1‖ ^ 2 + ‖y z 1‖ ^ 2 ≤ N x y z ^ 2 := by
        rw [hN, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        linarith [sq_nonneg ‖x z 0‖, sq_nonneg ‖y z 0‖]
      have hle' (x y : ℂ → EuclideanSpace ℂ (Fin 2)) : ‖(hessian κ m (G c) x y z).fst 1‖ ^ 2 +
          ‖(hessian κ m (G c) x y z).snd 1‖ ^ 2 ≤ ‖hessian κ m (G c) x y z‖ ^ 2 := by
        rw [norm_hessian_sq]
        linarith [sq_nonneg ‖(hessian κ m (G c) x y z).fst 0‖,
          sq_nonneg ‖(hessian κ m (G c) x y z).snd 0‖]
      refine (congrArg norm (eq_sub_iff_add_eq.1 h9)).trans_le ((abs_re_le_norm _).trans
        ((norm_pairing_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) (hle x y) (hle x' y') (hle' x y)
            (hle' x' y') (Real.sq_sqrt (density_nonneg m (G c) z)).ge).trans ?_))
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [le_div_iff₀ hl0]
      exact h2 hm hG c z
    · rw [integral_undef hPi, abs_zero]
      exact mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun z => by positivity)
        (integral_nonneg fun z => by positivity))
  refine (mul_le_mul_of_nonneg_left h7 hm0.le).trans ?_
  have h8 := mul_le_mul_of_nonneg_left (add_le_add h4 h6) (show 0 ≤ C₂ / l by positivity)
  refine (le_of_eq ?_).trans (h8.trans_eq ?_)
  · ring
  · field_simp
    ring

end SeibergWitten.ZeroLine
