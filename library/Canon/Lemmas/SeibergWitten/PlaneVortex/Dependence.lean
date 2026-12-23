/-
The potential of a vortex depends smoothly on its zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.BoundedResolvent
import Canon.Lemmas.SeibergWitten.PlaneVortex.Potential
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Smooth families of vortices

The potential of the vortex with the zeros of `P` is a smooth function of the coefficients of `P`
and of the point. Its derivatives are bounded with constants that depend on the degree only: the
equations for all vortices of one degree are one equation in the space of bounded functions on the
union of all planes, and the implicit function theorem applies to it.

## Main results

* `SeibergWitten.PlaneVortex.contDiffAt_potential`: the potential is smooth.
* `SeibergWitten.PlaneVortex.exists_norm_iteratedFDeriv_potential_le`: bounds of its derivatives.
-/

open Complex Filter InnerProductSpace Laplacian Polynomial Topology
open scoped ContDiff ENNReal

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ}

/-- Solutions of the equation of the potential depend smoothly on the section, in a Banach algebra
with an operator that inverts the Laplacian. -/
private theorem exists_implicit {E : Type*} [NormedCommRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (κ : ℝ) (T : E →L[ℝ] E) (a b : E)
    (hT : ((1 : E →L[ℝ] E) - T ∘L
      ContinuousLinearMap.mul ℝ E ((2 * κ) • (1 - (a ^ 2 + b ^ 2)))).IsInvertible) :
    ∃ φ : E × E → E, ContDiffAt ℝ ∞ φ 0 ∧ ∀ᶠ p in 𝓝 (0 : (E × E) × E),
      p.2 = T ((2 * κ) • p.2 - κ • (((a + p.1.1) ^ 2 + (b + p.1.2) ^ 2) *
        NormedSpace.exp (2 * p.2) - (a ^ 2 + b ^ 2))) → φ p.1 = p.2 := by
  let F (p : (E × E) × E) : E := p.2 - T ((2 * κ) • p.2 -
    κ • (((a + p.1.1) ^ 2 + (b + p.1.2) ^ 2) * NormedSpace.exp (2 * p.2) - (a ^ 2 + b ^ 2)))
  have he : ContDiff ℝ ∞ (NormedSpace.exp : E → E) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hF : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ fun p : (E × E) × E => NormedSpace.exp (2 * p.2) :=
      he.comp (contDiff_const.mul contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun p : (E × E) × E => (a + p.1.1) ^ 2 + (b + p.1.2) ^ 2 :=
      ((contDiff_const.add (contDiff_fst.comp contDiff_fst)).pow 2).add
        ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).pow 2)
    exact contDiff_snd.sub (T.contDiff.comp ((contDiff_snd.const_smul _).sub
      (((h2.mul h1).sub contDiff_const).const_smul _)))
  have hF0 : F 0 = 0 := by simp [F]
  have h2 : HasFDerivAt (fun v : E => F (0, v)) ((1 : E →L[ℝ] E) - T ∘L
      ContinuousLinearMap.mul ℝ E ((2 * κ) • (1 - (a ^ 2 + b ^ 2)))) 0 := by
    have h1 : HasFDerivAt (fun v : E => NormedSpace.exp (2 * v)) (ContinuousLinearMap.mul ℝ E 2)
        0 := by
      have h2 : HasFDerivAt (NormedSpace.exp : E → E) (1 : E →L[ℝ] E)
          (ContinuousLinearMap.mul ℝ E 2 0) := by
        rw [map_zero]
        exact hasFDerivAt_exp_zero
      exact h2.comp (0 : E) (ContinuousLinearMap.mul ℝ E 2).hasFDerivAt
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).sub (T.hasFDerivAt.comp (0 : E)
      (((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_smul (2 * κ)).sub
        (((h1.const_mul (a ^ 2 + b ^ 2)).sub_const (a ^ 2 + b ^ 2)).const_smul κ)))
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · ext v
      have h3 : (a ^ 2 + b ^ 2) * (2 * v) = (2 : ℝ) • (a ^ 2 * v + b ^ 2 * v) := by
        rw [two_smul]
        ring
      simp [h3]
      module
    · simp [F]
  have h3 : fderiv ℝ F 0 ∘L .inr ℝ (E × E) E = (1 : E →L[ℝ] E) - T ∘L
      ContinuousLinearMap.mul ℝ E ((2 * κ) • (1 - (a ^ 2 + b ^ 2))) := by
    refine HasFDerivAt.unique ?_ h2
    exact (hF.differentiable (by simp) (0 : (E × E) × E)).hasFDerivAt.comp (0 : E)
      (ContinuousLinearMap.inr ℝ (E × E) E).hasFDerivAt
  have h4 := hF.contDiffAt (x := (0 : (E × E) × E))
  refine ⟨h4.implicitFunction (by simp) (h3 ▸ hT), h4.contDiffAt_implicitFunction (by simp) _, ?_⟩
  filter_upwards [h4.eventually_apply_eq_iff_implicitFunction (by simp) (h3 ▸ hT)] with p hp h
  exact hp.1 (by rw [hF0]; exact sub_eq_zero.2 h)

/-- The Neumann series of a positive operator on bounded functions, with a weight. -/
private theorem isInvertible_one_sub {X : Type*}
    {T : lp (fun _ : X => ℝ) ∞ →L[ℝ] lp (fun _ : X => ℝ) ∞}
    (hT : ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T f x) {M b : lp (fun _ : X => ℝ) ∞} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hM : ∀ x, 0 ≤ M x) (hb : ∀ x, δ ≤ b x)
    (h : ∀ x, T (M * b) x ≤ b x - ε) :
    ((1 : lp (fun _ : X => ℝ) ∞ →L[ℝ] lp (fun _ : X => ℝ) ∞) -
      T ∘L ContinuousLinearMap.mul ℝ _ M).IsInvertible := by
  have hb0 (x : X) : 0 < b x := hδ.trans_le (hb x)
  let b' : lp (fun _ : X => ℝ) ∞ := ⟨fun x => (b x)⁻¹, memℓp_infty ⟨δ⁻¹, by
    rintro _ ⟨x, rfl⟩
    change ‖(b x)⁻¹‖ ≤ δ⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hb0 x).le)]
    exact inv_anti₀ hδ (hb x)⟩⟩
  have hbb : b * b' = 1 := Subtype.ext (funext fun x => by
    rw [lp.infty_coeFn_mul, lp.infty_coeFn_one]
    exact mul_inv_cancel₀ (hb0 x).ne')
  have hu {c d : lp (fun _ : X => ℝ) ∞} (h : c * d = 1) :
      (ContinuousLinearMap.mul ℝ _ c).IsInvertible :=
    .of_inverse (g := ContinuousLinearMap.mul ℝ _ d)
      (ContinuousLinearMap.ext fun f => by
        change c * (d * f) = f
        rw [← mul_assoc, h, one_mul])
      (ContinuousLinearMap.ext fun f => by
        change d * (c * f) = f
        rw [← mul_assoc, mul_comm d, h, one_mul])
  let S := ContinuousLinearMap.mul ℝ _ b' ∘L T ∘L ContinuousLinearMap.mul ℝ _ (M * b)
  have hS : ‖S‖ < 1 := by
    refine (S.opNorm_le_bound (M := ‖b‖ / (‖b‖ + ε)) (by positivity) fun f => ?_).trans_lt
      ((div_lt_one (by positivity)).2 (by linarith))
    refine lp.norm_le_of_forall_le (by positivity) fun x => ?_
    have h1 (s : ℝ) (hs : |s| = 1) : s * T (M * b * f) x ≤ ‖f‖ * (b x - ε) := by
      have h2 := hT (‖f‖ • (M * b) - s • (M * b * f)) (fun y => by
        have h3 := lp.norm_apply_le_norm (by simp) f y
        have h4 : s * f y ≤ ‖f‖ := by
          refine (le_abs_self _).trans ?_
          rwa [abs_mul, hs, one_mul]
        have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (hM y) (hb0 y).le)
        rw [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul, lp.infty_coeFn_mul, lp.infty_coeFn_mul]
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        rw [lp.infty_coeFn_mul]
        simp only [Pi.mul_apply]
        linarith) x
      rw [map_sub, map_smul, map_smul, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul] at h2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
      linarith [mul_le_mul_of_nonneg_left (h x) (norm_nonneg f)]
    have h2 : |T (M * b * f) x| ≤ ‖f‖ * (b x - ε) :=
      abs_le'.2 ⟨by simpa using h1 1 abs_one, by simpa using h1 (-1) (by simp)⟩
    change ‖(b' * T (M * b * f)) x‖ ≤ _
    rw [lp.infty_coeFn_mul, Pi.mul_apply, norm_mul, Real.norm_eq_abs (T _ x)]
    have h3 := (le_abs_self _).trans (lp.norm_apply_le_norm (by simp) b x)
    have h4 : ‖b' x‖ = (b x)⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 (hb0 x).le)
    have h5 : (b x)⁻¹ * (b x - ε) ≤ ‖b‖ / (‖b‖ + ε) := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (hb0 x) (by positivity)]
      nlinarith
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hb0 x).le)).trans ?_
    rw [mul_left_comm, mul_comm]
    gcongr
  have h1 : (1 : lp (fun _ : X => ℝ) ∞ →L[ℝ] lp (fun _ : X => ℝ) ∞) -
      T ∘L ContinuousLinearMap.mul ℝ _ M = ContinuousLinearMap.mul ℝ _ b ∘L (1 - S) ∘L
        ContinuousLinearMap.mul ℝ _ b' := by
    refine ContinuousLinearMap.ext fun f => ?_
    have h2 : M * b * (b' * f) = M * f := by
      rw [mul_assoc, ← mul_assoc b, hbb, one_mul]
    simp [S, ← mul_assoc b, hbb, h2]
  obtain ⟨u, hu1⟩ := isUnit_one_sub_of_norm_lt_one hS
  rw [h1, ← hu1]
  exact (hu hbb).comp (.comp (.of_inverse u.mul_inv u.inv_mul) (hu (by rw [mul_comm, hbb])))

/-- The exponential of a bounded function. -/
private theorem exp_apply {X : Type*} (f : lp (fun _ : X => ℝ) ∞) (x : X) :
    (NormedSpace.exp f : lp (fun _ : X => ℝ) ∞) x = Real.exp (f x) := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) f).mapL
    (lp.evalCLM ℝ (fun _ : X => ℝ) ∞ x)
  rw [Real.exp_eq_exp_ℝ]
  exact h1.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (f x))

/-- The monic polynomials of degree `m`. -/
private abbrev Monics (m : ℕ) : Type := {P : ℂ[X] // P.Monic ∧ P.natDegree = m}

/-- All vortices of degree `m` at once: the potential is a smooth function of the section, in the
space of bounded functions on the union of all planes. -/
private theorem exists_potential_add_eq (hκ : 0 < κ) (m : ℕ) :
    ∃ (φ : lp (fun _ : Monics m × ℂ => ℝ) ∞ × lp (fun _ : Monics m × ℂ => ℝ) ∞ →
        lp (fun _ : Monics m × ℂ => ℝ) ∞) (δ : ℝ), ContDiffAt ℝ ∞ φ 0 ∧ 0 < δ ∧
      ∀ (P Q : Monics m) (x), ‖x‖ ≤ δ → (∀ z,
        (Q.1 - P.1).eval z * Real.exp (potential κ P.1 z) = x.1 (P, z) + x.2 (P, z) * I) →
          (∀ i z, i ≠ P → x.1 (i, z) = 0 ∧ x.2 (i, z) = 0) →
            ∀ z, φ x (P, z) = potential κ Q.1 z - potential κ P.1 z := by
  obtain ⟨T, hT, hTu⟩ := exists_resolvent (Monics m) (c := 2 * κ) (by positivity)
  obtain ⟨B, hB⟩ := exists_barrier hκ m
  obtain ⟨C, hC, hCP⟩ := exists_abs_potential_sub_le hκ m
  let α (x : Monics m × ℂ) : ℂ := x.1.1.eval x.2 * Real.exp (potential κ x.1.1 x.2)
  have hα (x : Monics m × ℂ) : ‖α x‖ ≤ 1 := (potential_spec hκ x.1.2.1).2.norm_le_one x.2
  let a : lp (fun _ : Monics m × ℂ => ℝ) ∞ := ⟨fun x => (α x).re, memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    exact (abs_re_le_norm _).trans (hα x)⟩⟩
  let b : lp (fun _ : Monics m × ℂ => ℝ) ∞ := ⟨fun x => (α x).im, memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    exact (abs_im_le_norm _).trans (hα x)⟩⟩
  have hL : ((1 : lp (fun _ : Monics m × ℂ => ℝ) ∞ →L[ℝ] lp (fun _ : Monics m × ℂ => ℝ) ∞) - T ∘L
      ContinuousLinearMap.mul ℝ _ ((2 * κ) • (1 - (a ^ 2 + b ^ 2)))).IsInvertible := by
    choose β hβ hβB using fun i : Monics m => hB (potential_spec hκ i.2.1).2 i.2.1 i.2.2
      (u := fun z => potential κ i.1 z) (ofRealCLM.contDiff.comp (potential_spec hκ i.2.1).1)
      fun z => by rw [ofReal_exp]
    have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
    have hβ0 (x : Monics m × ℂ) : |β x.1 x.2| ≤ B := by
      rw [abs_of_nonneg (hκ'.le.trans (hβB x.1 x.2).1.1)]
      exact (hβB x.1 x.2).1.2
    let f : lp (fun _ : Monics m × ℂ => ℝ) ∞ := ⟨fun x => β x.1 x.2, memℓp_infty ⟨B, by
      rintro _ ⟨x, rfl⟩
      exact hβ0 x⟩⟩
    let g : lp (fun _ : Monics m × ℂ => ℝ) ∞ := ⟨fun x => 2 * κ * β x.1 x.2 - Δ (β x.1) x.2,
      memℓp_infty ⟨2 * κ * B + B, by
        rintro _ ⟨x, rfl⟩
        refine (norm_sub_le _ _).trans (add_le_add ?_ (hβB x.1 x.2).2.1)
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hβ0 x) (by positivity)⟩⟩
    have hM (x : Monics m × ℂ) : ((2 * κ) • (1 - (a ^ 2 + b ^ 2)) : lp (fun _ => ℝ) ∞) x =
        2 * κ * (1 - ‖α x‖ ^ 2) := by
      change 2 * κ * (1 - ((α x).re ^ 2 + (α x).im ^ 2)) = _
      rw [← normSq_eq_norm_sq, normSq_apply]
      ring
    refine isInvertible_one_sub hT hκ' (ε := (2 * κ)⁻¹) (b := f) (by positivity) (fun x => ?_)
      (fun x => (hβB x.1 x.2).1.1) fun x => ?_
    · rw [hM]
      exact mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hα x)))
    · have h1 : T g x = f x := hTu g x.1 (β x.1) (contDiff_infty.1 (hβ x.1) 2)
        ⟨B, fun z => hβ0 (x.1, z)⟩ (fun z => rfl) x.2
      have h2 : T 1 x = (2 * κ)⁻¹ := hTu 1 x.1 (fun _ => (2 * κ)⁻¹) contDiff_const
        ⟨_, fun z => le_rfl⟩ (fun z => by
          rw [show Δ (fun _ : ℂ => (2 * κ)⁻¹) z = 0 from congrFun laplacian_const z, sub_zero,
            mul_inv_cancel₀ (by positivity)]
          rfl) x.2
      have h3 := hT (g - (2 * κ) • (1 - (a ^ 2 + b ^ 2)) * f - 1) (fun x => by
        have h4 := (hβB x.1 x.2).2.2
        change 0 ≤ 2 * κ * β x.1 x.2 - Δ (β x.1) x.2 -
          ((2 * κ) • (1 - (a ^ 2 + b ^ 2)) : lp (fun _ => ℝ) ∞) x * β x.1 x.2 - 1
        rw [hM]
        linarith) x
      rw [map_sub, map_sub, lp.coeFn_sub, lp.coeFn_sub] at h3
      simp only [Pi.sub_apply] at h3
      linarith
  obtain ⟨φ, hφ, hφ'⟩ := exists_implicit κ T a b hL
  obtain ⟨ε, hε, hεφ⟩ := Metric.eventually_nhds_iff.1 hφ'
  set η := min (ε / 2) 1 / C
  have hη : 0 < η := by positivity
  have hCη : C * η = min (ε / 2) 1 := by simp [η, mul_div_cancel₀ _ hC.ne']
  refine ⟨φ, min (min 1 (ε / 2)) (η / 8), hφ, by positivity, fun P Q x hx hPQ hx0 z => ?_⟩
  obtain ⟨⟨hx1, hxε⟩, hxη⟩ := (le_min_iff.trans (and_congr_left' le_min_iff)).1 hx
  have hxz (y : Monics m × ℂ) : ‖(x.1 y + x.2 y * I : ℂ)‖ ≤ 2 * ‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, two_mul]
    exact add_le_add ((lp.norm_apply_le_norm (by simp) x.1 y).trans (norm_fst_le x))
      ((lp.norm_apply_le_norm (by simp) x.2 y).trans (norm_snd_le x))
  have hQ (z : ℂ) : Q.1.eval z * Real.exp (potential κ P.1 z) =
      α (P, z) + (x.1 (P, z) + x.2 (P, z) * I) := by
    rw [← hPQ, eval_sub]
    ring
  have hd (z : ℂ) : |potential κ Q.1 z - potential κ P.1 z| ≤ C * η := by
    refine hCP P.2.1 Q.2.1 P.2.2 Q.2.2 hη (by rw [hCη]; exact min_le_right _ _) (fun z => ?_) z
    have h1 := hxz (P, z)
    have h2 := hα (P, z)
    set ρ : ℂ := x.1 (P, z) + x.2 (P, z) * I
    have h3 : |‖Q.1.eval z‖ ^ 2 - ‖P.1.eval z‖ ^ 2| * Real.exp (2 * potential κ P.1 z) =
        |‖α (P, z) + ρ‖ ^ 2 - ‖α (P, z)‖ ^ 2| := by
      rw [← hQ, norm_mul_exp_sq, norm_mul_exp_sq, ← sub_mul, abs_mul, Real.abs_exp]
    have h4 := abs_norm_sub_norm_le (α (P, z) + ρ) (α (P, z))
    have h5 := norm_add_le (α (P, z)) ρ
    rw [add_sub_cancel_left] at h4
    rw [h3, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 4 * (2 * ‖x‖) := mul_le_mul (by linarith) (h4.trans h1) (abs_nonneg _) (by norm_num)
      _ ≤ η := by linarith
  classical
  let u (z : ℂ) : ℝ := potential κ Q.1 z - potential κ P.1 z
  let v : lp (fun _ : Monics m × ℂ => ℝ) ∞ := ⟨fun y => if y.1 = P then u y.2 else 0,
    memℓp_infty ⟨C * η, by
      rintro _ ⟨y, rfl⟩
      dsimp only
      split_ifs
      · exact hd y.2
      · rw [norm_zero]
        positivity⟩⟩
  have hv : ‖v‖ ≤ ε / 2 := lp.norm_le_of_forall_le (by positivity) fun y => by
    refine le_trans ?_ (hCη.trans_le (min_le_left _ _))
    change ‖if y.1 = P then u y.2 else 0‖ ≤ _
    split_ifs
    · exact hd y.2
    · rw [norm_zero]
      positivity
  have h1 := hεφ (y := (x, v)) (by
    rw [dist_zero_right]
    exact (max_le hxε hv).trans_lt (half_lt_self hε)) (by
    have h2 (y : Monics m × ℂ) : ((2 * κ) • v - κ • (((a + x.1) ^ 2 + (b + x.2) ^ 2) *
        NormedSpace.exp (2 * v) - (a ^ 2 + b ^ 2)) : lp (fun _ => ℝ) ∞) y = 2 * κ * v y -
          κ * (‖α y + (x.1 y + x.2 y * I)‖ ^ 2 * Real.exp (2 * v y) - ‖α y‖ ^ 2) := by
      have h3 : (2 * v) y = 2 * v y := by
        rw [two_mul, two_mul]
        rfl
      change 2 * κ * v y - κ * ((((α y).re + x.1 y) ^ 2 + ((α y).im + x.2 y) ^ 2) *
        (NormedSpace.exp (2 * v)) y - ((α y).re ^ 2 + (α y).im ^ 2)) = _
      rw [exp_apply, h3, ← normSq_eq_norm_sq, normSq_apply, ← normSq_eq_norm_sq, normSq_apply]
      simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
      ring
    refine Subtype.ext (funext fun y => ?_)
    obtain ⟨i, w⟩ := y
    by_cases hi : i = P
    · subst hi
      have hg := (potential_spec hκ i.2.1).1
      have hg' := (potential_spec hκ Q.2.1).1
      refine (if_pos rfl).trans (hTu _ i u (contDiff_infty.1 (hg'.sub hg) 2) ⟨C * η, hd⟩
        (fun w => ?_) w).symm
      have h3 : Δ u w = Δ (potential κ Q.1) w - Δ (potential κ i.1) w :=
        (contDiff_infty.1 hg' 2).contDiffAt.laplacian_sub (contDiff_infty.1 hg 2).contDiffAt
      have h4 : v (i, w) = u w := if_pos rfl
      have h5 : ‖Q.1.eval w‖ ^ 2 * Real.exp (2 * potential κ Q.1 w) =
          ‖Q.1.eval w * Real.exp (potential κ i.1 w)‖ ^ 2 * Real.exp (2 * u w) := by
        rw [norm_mul_exp_sq, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [h2, h4, h3, laplacian_potential hκ i.2.1, laplacian_potential hκ Q.2.1, h5, ← hQ,
        norm_mul_exp_sq (i.1.eval w)]
      ring
    · have h3 (w : ℂ) : v (i, w) = 0 := if_neg hi
      refine (h3 w).trans (hTu _ i (fun _ => 0) contDiff_const ⟨0, fun _ => abs_zero.le⟩
        (fun w => ?_) w).symm
      rw [h2, h3, (hx0 i w hi).1, (hx0 i w hi).2,
        show Δ (fun _ : ℂ => (0 : ℝ)) w = 0 from congrFun laplacian_const w]
      simp)
  rw [h1]
  exact if_pos rfl

/-- The section `R exp g` is bounded if the degree of `R` is smaller than that of `P`. -/
theorem exists_norm_eval_mul_exp_le (hκ : 0 < κ) {P R : ℂ[X]} (hP : P.Monic)
    (hR : R.degree < P.degree) :
    ∃ C, ∀ z, ‖R.eval z * Real.exp (potential κ P z)‖ ≤ C := by
  obtain ⟨hg, h⟩ := potential_spec hκ hP
  have h1 := (isLittleO_cobounded_of_degree_lt hR).bound one_pos
  rw [Metric.cobounded_eq_cocompact] at h1
  obtain ⟨K, hK, hKR⟩ := mem_cocompact.1 h1
  have hc : Continuous fun z => R.eval z * Real.exp (potential κ P z) :=
    R.continuous.mul (continuous_ofReal.comp hg.continuous.rexp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact (hC z hz).trans (le_max_left _ _)
  · refine le_trans ?_ ((h.norm_le_one z).trans (le_max_right _ _))
    have h2 : ‖R.eval z‖ ≤ 1 * ‖P.eval z‖ := hKR hz
    rw [norm_mul, norm_mul]
    gcongr
    linarith

/-- The sections `R exp g` for polynomials `R` of smaller degree, as bounded functions. -/
private theorem exists_embedding (hκ : 0 < κ) {m : ℕ} (P : Monics m) :
    ∃ L : (Fin m → ℂ) →L[ℝ]
        lp (fun _ : Monics m × ℂ => ℝ) ∞ × lp (fun _ : Monics m × ℂ => ℝ) ∞,
      (∀ τ z, (∑ i : Fin m, τ i * z ^ (i : ℕ)) * Real.exp (potential κ P.1 z) =
        (L τ).1 (P, z) + (L τ).2 (P, z) * I) ∧
      ∀ τ i z, i ≠ P → (L τ).1 (i, z) = 0 ∧ (L τ).2 (i, z) = 0 := by
  classical
  let s (τ : Fin m → ℂ) (z : ℂ) : ℂ :=
    (∑ i : Fin m, τ i * z ^ (i : ℕ)) * Real.exp (potential κ P.1 z)
  have hs (τ : Fin m → ℂ) : ∃ C, ∀ z, ‖s τ z‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_norm_eval_mul_exp_le hκ P.2.1 (R := (degreeLTEquiv ℂ m).symm τ) (by
      rw [degree_eq_natDegree P.2.1.ne_zero, P.2.2]
      exact mem_degreeLT.1 (Subtype.mem _))
    refine ⟨C, fun z => ?_⟩
    have h1 : ((degreeLTEquiv ℂ m).symm τ : ℂ[X]).eval z = ∑ i : Fin m, τ i * z ^ (i : ℕ) := by
      simp [degreeLTEquiv, eval_finsetSum]
    simpa only [h1] using hC z
  have hl (l : ℂ →L[ℝ] ℝ) (hl : ∀ z, |l z| ≤ ‖z‖) (τ : Fin m → ℂ) :
      Memℓp (fun y : Monics m × ℂ => if y.1 = P then l (s τ y.2) else 0) ∞ := by
    obtain ⟨C, hC⟩ := hs τ
    refine memℓp_infty ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    split_ifs
    · exact (hl _).trans (hC y.2)
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hC 0)
  have hadd (l : ℂ →L[ℝ] ℝ) (τ τ' : Fin m → ℂ) (y : Monics m × ℂ) :
      (if y.1 = P then l (s (τ + τ') y.2) else 0) = (if y.1 = P then l (s τ y.2) else 0) +
        if y.1 = P then l (s τ' y.2) else 0 := by
    split_ifs
    · rw [← map_add]
      congr 1
      simp only [s, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · rw [add_zero]
  have hsmul (l : ℂ →L[ℝ] ℝ) (t : ℝ) (τ : Fin m → ℂ) (y : Monics m × ℂ) :
      (if y.1 = P then l (s (t • τ) y.2) else 0) = t * if y.1 = P then l (s τ y.2) else 0 := by
    split_ifs
    · rw [← smul_eq_mul, ← map_smul]
      congr 1
      simp only [s, Pi.smul_apply, real_smul, mul_assoc, ← Finset.mul_sum]
    · rw [mul_zero]
  let L (l : ℂ →L[ℝ] ℝ) (h : ∀ z, |l z| ≤ ‖z‖) :
      (Fin m → ℂ) →ₗ[ℝ] lp (fun _ : Monics m × ℂ => ℝ) ∞ :=
    { toFun := fun τ => ⟨_, hl l h τ⟩
      map_add' := fun τ τ' => Subtype.ext (funext (hadd l τ τ'))
      map_smul' := fun t τ => Subtype.ext (funext (hsmul l t τ)) }
  refine ⟨((L reCLM abs_re_le_norm).prod (L imCLM abs_im_le_norm)).toContinuousLinearMap,
    fun τ z => ?_, fun τ i z hi => ⟨if_neg hi, if_neg hi⟩⟩
  have h1 : (L reCLM abs_re_le_norm τ) (P, z) = (s τ z).re := if_pos rfl
  have h2 : (L imCLM abs_im_le_norm τ) (P, z) = (s τ z).im := if_pos rfl
  change s τ z = (L reCLM abs_re_le_norm τ) (P, z) + (L imCLM abs_im_le_norm τ) (P, z) * I
  rw [h1, h2, re_add_im]

/-- Constants do not change the higher derivatives. -/
private theorem iteratedFDeriv_add_const_of_ne {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hn : n ≠ 0) (c : F) :
    iteratedFDeriv ℝ n (fun x => f x + c) x = iteratedFDeriv ℝ n f x := by
  have h := iteratedFDeriv_add_apply hf (contDiffAt_const (c := c))
  rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, add_zero] at h
  exact h

/-- All families of vortices of degree `m` come from one smooth function. -/
private theorem exists_family.{u} (hκ : 0 < κ) (m : ℕ) :
    ∃ φ : lp (fun _ : Monics m × ℂ => ℝ) ∞ × lp (fun _ : Monics m × ℂ => ℝ) ∞ →
        lp (fun _ : Monics m × ℂ => ℝ) ∞, ContDiffAt ℝ ∞ φ 0 ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → ℂ[X]} {x₀ : E}
        (hP : ∀ x, (P x).Monic) (hm : ∀ x, (P x).natDegree = m),
          (∀ i, ContDiffAt ℝ ∞ (fun x => (P x).coeff i) x₀) → ∃ f : E →
            lp (fun _ : Monics m × ℂ => ℝ) ∞ × lp (fun _ : Monics m × ℂ => ℝ) ∞,
              ContDiffAt ℝ ∞ f x₀ ∧ f x₀ = 0 ∧ (∀ z, ∀ᶠ x in 𝓝 x₀, potential κ (P x) z =
                φ (f x) (⟨P x₀, hP x₀, hm x₀⟩, z) + potential κ (P x₀) z) ∧
              ∀ i D, i ≠ 0 → (∀ z, ‖iteratedFDeriv ℝ i (fun x => (P x).eval z) x₀‖ *
                Real.exp (potential κ (P x₀) z) ≤ D) → ‖iteratedFDeriv ℝ i f x₀‖ ≤ D := by
  obtain ⟨φ, δ, hφ, hδ, h⟩ := exists_potential_add_eq hκ m
  refine ⟨φ, hφ, fun {E _ _ P x₀} hP hm hc => ?_⟩
  set P₀ : Monics m := ⟨P x₀, hP x₀, hm x₀⟩
  obtain ⟨L, hL, hL0⟩ := exists_embedding hκ P₀
  set τ : E → Fin m → ℂ := fun x i => (P x).coeff i - P₀.1.coeff i with hτ
  have hτs : ContDiffAt ℝ ∞ τ x₀ := contDiffAt_pi.2 fun i => (hc i).sub contDiffAt_const
  have hLs : ContDiffAt ℝ ∞ (fun x => L (τ x)) x₀ := L.contDiff.contDiffAt.comp x₀ hτs
  have hL1 : L (τ x₀) = 0 := by
    rw [show τ x₀ = 0 from funext fun i => sub_self _, map_zero]
  have hPτ (x : E) (w : ℂ) : (P x).eval w = (∑ i : Fin m, τ x i * w ^ (i : ℕ)) + P₀.1.eval w := by
    rw [← sub_eq_iff_eq_add, eval_eq_sum_range' (n := m + 1) (by rw [hm]; exact m.lt_succ_self),
      eval_eq_sum_range' (n := m + 1) (by rw [P₀.2.2]; exact m.lt_succ_self),
      ← Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range]
    have h3 := (hP x).coeff_natDegree
    have h4 := P₀.2.1.coeff_natDegree
    rw [hm] at h3
    rw [P₀.2.2] at h4
    simp [h3, h4, hτ, sub_mul]
  refine ⟨fun x => L (τ x), hLs, hL1, fun z => ?_, fun i D hi hD => ?_⟩
  · have h2 : ∀ᶠ x in 𝓝 x₀, ‖L (τ x)‖ < δ :=
      hLs.continuousAt.norm.eventually_lt_const (by simpa [hL1] using hδ)
    filter_upwards [h2] with x hx
    rw [h P₀ ⟨P x, hP x, hm x⟩ (L (τ x)) hx.le (fun w => ?_) (hL0 _), sub_add_cancel]
    rw [← hL, eval_sub, hPτ, add_sub_cancel_right]
  · have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ _).trans (hD 0)
    refine ContinuousMultilinearMap.opNorm_le_bound hD0 fun v => ?_
    have h1 : iteratedFDeriv ℝ i (fun x => L (τ x)) x₀ v = L (iteratedFDeriv ℝ i τ x₀ v) :=
      DFunLike.congr_fun (L.iteratedFDeriv_comp_left hτs (mod_cast le_top)) v
    have h2 (w : ℂ) : iteratedFDeriv ℝ i (fun x => (P x).eval w) x₀ v =
        ∑ k : Fin m, iteratedFDeriv ℝ i τ x₀ v k * w ^ (k : ℕ) := by
      let A : (Fin m → ℂ) →L[ℝ] ℂ := ∑ k : Fin m,
        (ContinuousLinearMap.mul ℝ ℂ).flip (w ^ (k : ℕ)) ∘L ContinuousLinearMap.proj k
      have hA (τ : Fin m → ℂ) : A τ = ∑ k : Fin m, τ k * w ^ (k : ℕ) := by
        simp [A, mul_comm]
      simp only [hPτ, ← hA]
      have h3 : ContDiffAt ℝ ∞ (fun x => A (τ x)) x₀ := A.contDiff.contDiffAt.comp x₀ hτs
      rw [iteratedFDeriv_add_const_of_ne (h3.of_le (mod_cast le_top)) hi]
      exact DFunLike.congr_fun (A.iteratedFDeriv_comp_left hτs (mod_cast le_top)) v
    have h3 (w : ℂ) : ‖((L (iteratedFDeriv ℝ i τ x₀ v)).1 (P₀, w) +
        (L (iteratedFDeriv ℝ i τ x₀ v)).2 (P₀, w) * I : ℂ)‖ ≤ D * ∏ j, ‖v j‖ := by
      rw [← hL, ← h2, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp]
      have h4 := (iteratedFDeriv ℝ i (fun x => (P x).eval w) x₀).le_opNorm v
      calc _ ≤ ‖iteratedFDeriv ℝ i (fun x => (P x).eval w) x₀‖ * (∏ j, ‖v j‖) *
            Real.exp (potential κ P₀.1 w) := by gcongr
        _ = ‖iteratedFDeriv ℝ i (fun x => (P x).eval w) x₀‖ *
            Real.exp (potential κ P₀.1 w) * ∏ j, ‖v j‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hD w) (Finset.prod_nonneg fun j _ => norm_nonneg _)
    have h4 : 0 ≤ D * ∏ j, ‖v j‖ := (norm_nonneg _).trans (h3 0)
    rw [h1]
    refine max_le ?_ ?_ <;> refine lp.norm_le_of_forall_le h4 fun y => ?_ <;>
      obtain ⟨j, w⟩ := y <;> by_cases hj : j = P₀
    · subst hj
      refine le_trans ?_ (h3 w)
      simpa using abs_re_le_norm ((L (iteratedFDeriv ℝ i τ x₀ v)).1 (P₀, w) +
        (L (iteratedFDeriv ℝ i τ x₀ v)).2 (P₀, w) * I : ℂ)
    · rw [(hL0 _ j w hj).1, norm_zero]
      exact h4
    · subst hj
      refine le_trans ?_ (h3 w)
      simpa using abs_im_le_norm ((L (iteratedFDeriv ℝ i τ x₀ v)).1 (P₀, w) +
        (L (iteratedFDeriv ℝ i τ x₀ v)).2 (P₀, w) * I : ℂ)
    · rw [(hL0 _ j w hj).2, norm_zero]
      exact h4

/-- **The potential depends smoothly on the polynomial and on the point.** -/
theorem contDiffAt_potential (hκ : 0 < κ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E → ℂ[X]} {z : E → ℂ} {m : ℕ} (hP : ∀ x, (P x).Monic)
    (hm : ∀ x, (P x).natDegree = m) {x₀ : E} (hc : ∀ i, ContDiffAt ℝ ∞ (fun x => (P x).coeff i) x₀)
    (hz : ContDiffAt ℝ ∞ z x₀) : ContDiffAt ℝ ∞ (fun x => potential κ (P x) (z x)) x₀ := by
  have h1 (x : E) : potential κ (P x) (z x) = potential κ ((P x).comp (X + C (z x))) 0 := by
    rw [potential_comp_X_add_C hκ (hP x), zero_add]
  simp only [h1]
  obtain ⟨φ, hφ, h⟩ := exists_family hκ m
  obtain ⟨f, hf, hf0, hfP, -⟩ := h (x₀ := x₀) (fun x => (hP x).comp_X_add_C (z x)) (fun x => by
    rw [← taylor_apply, natDegree_taylor, hm]) fun i => by
      simp only [← taylor_apply, taylor_coeff]
      have h2 (x : E) : (hasseDeriv i (P x)).eval (z x) =
          ∑ k ∈ Finset.range (m + 1), ((k + i).choose i : ℂ) * (P x).coeff (k + i) * z x ^ k := by
        rw [eval_eq_sum_range' (n := m + 1)]
        · simp only [hasseDeriv_coeff]
        · exact ((natDegree_hasseDeriv_le _ _).trans (by rw [hm]; exact Nat.sub_le _ _)).trans_lt
            m.lt_succ_self
      simp only [h2]
      exact ContDiffAt.sum fun k _ => (contDiffAt_const.mul (hc _)).mul (hz.pow k)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hfP 0)
  have h2 : ContDiffAt ℝ ∞ (fun x => φ (f x)) x₀ := ContDiffAt.comp x₀ (by rwa [hf0]) hf
  exact ((lp.evalCLM ℝ (fun _ : Monics m × ℂ => ℝ) ∞ _).contDiff.contDiffAt.comp x₀ h2).add
    contDiffAt_const

/-- Bounds for the derivatives of a composition at a point. -/
private theorem norm_iteratedFDeriv_comp_le_of_contDiffAt {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : F → G} {f : E → F} {n : ℕ} {x : E} (hg : ContDiffAt ℝ n g (f x))
    (hf : ContDiffAt ℝ n f x) {A D : ℝ} (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ A)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * A * D ^ n := by
  obtain ⟨t, ht, hft, hgt⟩ := hg.contDiffWithinAt.contDiffOn' (s := Set.univ) le_rfl (by simp)
  obtain ⟨s, hs, hxs, hfs⟩ := hf.contDiffWithinAt.contDiffOn' (s := Set.univ) le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hgt hfs
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.1 (inter_mem (hs.mem_nhds hxs)
    (hf.continuousAt (ht.mem_nhds hft)))
  have h1 := norm_iteratedFDerivWithin_comp_le hgt (hfs.mono fun y hy => (hu hy).1) le_rfl
    ht.uniqueDiffOn huo.uniqueDiffOn (fun y hy => (hu hy).2) hxu (C := A) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i ht hft]
      exact hA i hi) (fun i h1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i huo hxu]
      exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n huo hxu] at h1

/-- **The derivatives of the potential** in a family of polynomials are bounded by those of the
family, with constants that depend on the degree only. -/
theorem exists_norm_iteratedFDeriv_potential_le.{u} (hκ : 0 < κ) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∃ A : ℝ, ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → ℂ[X]} {x₀ : E}
      {D : ℝ}, (∀ x, (P x).Monic) → (∀ x, (P x).natDegree = m) →
        (∀ i, ContDiffAt ℝ ∞ (fun x => (P x).coeff i) x₀) →
          (∀ i, 1 ≤ i → i ≤ n → ∀ z, ‖iteratedFDeriv ℝ i (fun x => (P x).eval z) x₀‖ *
            Real.exp (potential κ (P x₀) z) ≤ D ^ i) →
              ∀ z, ‖iteratedFDeriv ℝ n (fun x => potential κ (P x) z) x₀‖ ≤ A * D ^ n := by
  obtain ⟨φ, hφ, h⟩ := exists_family hκ m
  refine ⟨n.factorial * ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i φ 0‖,
    fun {E _ _ P x₀ D} hP hm hc hD z => ?_⟩
  obtain ⟨f, hf, hf0, hfP, hfD⟩ := h hP hm hc
  have h2 : ContDiffAt ℝ ∞ φ (f x₀) := by rwa [hf0]
  set l := lp.evalCLM ℝ (fun _ : Monics m × ℂ => ℝ) ∞ (⟨P x₀, hP x₀, hm x₀⟩, z)
  have h3 : iteratedFDeriv ℝ n (fun x => potential κ (P x) z) x₀ =
      iteratedFDeriv ℝ n (fun x => l ((φ ∘ f) x)) x₀ := by
    have h4 : ContDiffAt ℝ ∞ (fun x => l ((φ ∘ f) x)) x₀ :=
      l.contDiff.contDiffAt.comp x₀ (h2.comp x₀ hf)
    rw [← iteratedFDeriv_add_const_of_ne (h4.of_le (mod_cast le_top)) hn (potential κ (P x₀) z)]
    exact (EventuallyEq.iteratedFDeriv ℝ (hfP z) n).eq_of_nhds
  rw [h3]
  refine (l.norm_iteratedFDeriv_comp_left (h2.comp x₀ hf) (mod_cast le_top)).trans ?_
  have h4 : ‖l‖ ≤ 1 := l.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by simp) v _
  refine (mul_le_of_le_one_left (norm_nonneg _) h4).trans
    (norm_iteratedFDeriv_comp_le_of_contDiffAt (h2.of_le (mod_cast le_top))
      (hf.of_le (mod_cast le_top)) (fun i hi => ?_) fun i h1 hi => hfD i _ (by lia) (hD i h1 hi))
  rw [hf0]
  exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i φ 0‖) (fun i _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

end SeibergWitten.PlaneVortex
