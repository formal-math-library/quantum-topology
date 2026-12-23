/-
Paths of unit quaternions on a cut band, extended equivariantly to the line.
-/
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths across a cut

A flat connection on a side is read off on each cut band from a path of unit quaternions across
it, constant near its ends.  The path extends to the line, a shift by one multiplying by the value
at the end, and its logarithmic derivative is a function of the point of the circle.

* `FarTopology.InstantonClosed.Casson.exists_cutPath`: paths to small corrections of a smooth
  path of values which ends at `1`, where they are trivial.
* `FarTopology.InstantonClosed.Casson.exists_cutExtension`: the extension to the line.
* `FarTopology.InstantonClosed.Casson.exists_cutForm`: the logarithmic derivative on the circle.
-/

open scoped ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed.Casson

/-- Conjugation of quaternions is smooth. -/
theorem contDiff_star_quaternion : ContDiff ℝ ∞ (star : ℍ[ℝ] → ℍ[ℝ]) :=
  (LinearMap.toContinuousLinearMap (IsLinearMap.mk' (star : ℍ[ℝ] → ℍ[ℝ])
    ⟨star_add, fun r x => Quaternion.star_smul r x⟩)).contDiff

/-- **Paths across a cut** to the values `a t * exp X`, for imaginary `X`: constant near the ends,
and `1` all along for `t = 1`, `X = 0`. -/
theorem exists_cutPath {a : ℝ → ℍ[ℝ]} (ha : ContDiff ℝ ∞ a) (hn : ∀ t, ‖a t‖ = 1) (h1 : a 1 = 1) :
    ∃ u : (ℝ × ℍ[ℝ]) × ℝ → ℍ[ℝ], ContDiff ℝ ∞ u ∧
      (∀ w σ, ‖u (w, σ)‖ = 1) ∧ (∀ w σ, σ ≤ 1 / 4 → u (w, σ) = 1) ∧
      (∀ t X σ, 3 / 4 ≤ σ → u ((t, X), σ) = a t * NormedSpace.exp X.im) ∧
      ∀ σ, u ((1, 0), σ) = 1 := by
  set ψ : ℝ → ℝ := fun σ => Real.smoothTransition (2 * σ - 1 / 2)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ0 : ∀ σ, σ ≤ 1 / 4 → ψ σ = 0 := fun σ h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ1 : ∀ σ, 3 / 4 ≤ σ → ψ σ = 1 := fun σ h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun X => ((X.re : ℝ) : ℍ[ℝ])
      map_add' := fun X Y => by simp
      map_smul' := fun r X => by ext <;> simp }
  have him : ContDiff ℝ ∞ (fun X : ℍ[ℝ] => X.im) := by
    rw [show (fun X : ℍ[ℝ] => X.im) = fun X => X - L X from
      funext fun X => (Quaternion.sub_re_self X).symm]
    exact contDiff_id.sub (LinearMap.toContinuousLinearMap L).contDiff
  refine ⟨fun p => a (1 - ψ p.2 * (1 - p.1.1)) * NormedSpace.exp (ψ p.2 • p.1.2.im), ?_,
    fun w σ => ?_, fun w σ hσ => ?_, fun t X σ hσ => ?_, fun σ => ?_⟩
  · exact (ha.comp (contDiff_const.sub ((hψ.comp contDiff_snd).mul
      (contDiff_const.sub contDiff_fst.fst)))).mul
      (hexp.comp ((hψ.comp contDiff_snd).smul (him.comp contDiff_fst.snd)))
  · rw [norm_mul, hn, Quaternion.norm_exp]
    simp
  · simp [hψ0 σ hσ, h1, NormedSpace.exp_zero]
  · simp [hψ1 σ hσ]
  · simp [h1, NormedSpace.exp_zero]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The extension to the line** of a path constant near its ends: a shift by one multiplies on
the left by the value at the end. -/
theorem exists_cutExtension {u : W × ℝ → ℍ[ℝ]} (hu : ContDiff ℝ ∞ u)
    (hn : ∀ w σ, ‖u (w, σ)‖ = 1) (h0 : ∀ w σ, σ ≤ 1 / 4 → u (w, σ) = 1)
    (h1 : ∀ w σ, 3 / 4 ≤ σ → u (w, σ) = u (w, 1)) :
    ∃ U : W × ℝ → ℍ[ℝ], ContDiff ℝ ∞ U ∧ (∀ w σ, ‖U (w, σ)‖ = 1) ∧
      (∀ w σ, σ ∈ Icc (0 : ℝ) 1 → U (w, σ) = u (w, σ)) ∧
      ∀ w σ (n : ℤ), U (w, σ + n) = u (w, 1) ^ n * U (w, σ) := by
  have hc0 : ∀ w, u (w, 1) ≠ 0 := fun w h => by simpa [h] using hn w 1
  have hc : ∀ n : ℤ, ContDiff ℝ ∞ fun p : W × ℝ => u (p.1, 1) ^ n := by
    have h : ContDiff ℝ ∞ fun p : W × ℝ => u (p.1, 1) :=
      hu.comp (contDiff_fst.prodMk contDiff_const)
    intro n
    cases n with
    | ofNat m => simpa using h.pow m
    | negSucc m =>
      have h' : ContDiff ℝ ∞ fun p : W × ℝ => star (u (p.1, 1) ^ (m + 1)) :=
        contDiff_star_quaternion.comp (h.pow (m + 1))
      have heq : (fun p : W × ℝ => u (p.1, 1) ^ Int.negSucc m) =
          fun p => star (u (p.1, 1) ^ (m + 1)) := funext fun p => by
        rw [zpow_negSucc]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_pow, hn, one_pow]
        simp
      rw [heq]
      exact h'
  refine ⟨fun p => u (p.1, 1) ^ ⌊p.2⌋ * u (p.1, Int.fract p.2), ?_, fun w σ => ?_,
    fun w σ hσ => ?_, fun w σ n => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun ⟨w₀, σ₀⟩ => ?_
    by_cases hf : Int.fract σ₀ = 0
    · -- near an integer the extension is constant
      refine (hc ⌊σ₀⌋).contDiffAt.congr_of_eventuallyEq ?_
      have hσ₀ : σ₀ = ⌊σ₀⌋ := by linarith [Int.fract_add_floor σ₀]
      have hI : Ioo ((⌊σ₀⌋ : ℝ) - 1 / 4) (⌊σ₀⌋ + 1 / 4) ∈ 𝓝 σ₀ :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (w₀, σ₀)) hI] with ⟨w, σ⟩ hσ
      rcases le_or_gt (⌊σ₀⌋ : ℝ) σ with h | h
      · have hfl : ⌊σ⌋ = ⌊σ₀⌋ := Int.floor_eq_iff.2 ⟨h, by linarith [hσ.2]⟩
        simp only [Int.fract, hfl]
        rw [h0 w (σ - ⌊σ₀⌋) (by linarith [hσ.2]), mul_one]
      · have hfl : ⌊σ⌋ = ⌊σ₀⌋ - 1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [hσ.1], by push_cast; linarith⟩
        simp only [Int.fract, hfl]
        rw [h1 w (σ - ((⌊σ₀⌋ - 1 : ℤ) : ℝ)) (by push_cast; linarith [hσ.1]),
          ← zpow_add_one₀ (hc0 w), sub_add_cancel]
    · have hlt : (⌊σ₀⌋ : ℝ) < σ₀ :=
        lt_of_le_of_ne (Int.floor_le σ₀) fun h => hf (by rw [Int.fract, h, sub_self])
      refine ((hc ⌊σ₀⌋).contDiffAt.mul ((hu.comp (contDiff_fst.prodMk (contDiff_snd.sub
        (contDiff_const (c := (⌊σ₀⌋ : ℝ)))))).contDiffAt)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (w₀, σ₀))
        (Ioo_mem_nhds hlt (Int.lt_floor_add_one σ₀))] with ⟨w, σ⟩ hσ
      have hfl : ⌊σ⌋ = ⌊σ₀⌋ := Int.floor_eq_iff.2 ⟨hσ.1.le, hσ.2⟩
      simp [Int.fract, hfl]
  · rw [norm_mul, norm_zpow, hn, hn, one_zpow, one_mul]
  · rcases eq_or_lt_of_le hσ.2 with rfl | h
    · simp [h0 w 0 (by norm_num)]
    · simp [Int.floor_eq_zero_iff.2 (⟨hσ.1, h⟩ : σ ∈ Ico (0 : ℝ) 1), Int.fract]
  · simp only [Int.floor_add_intCast, Int.fract_add_intCast]
    rw [add_comm, zpow_add₀ (hc0 w), mul_assoc]

/-- **The logarithmic derivative on the circle** of an extended path. -/
theorem exists_cutForm {U : W × ℝ → ℍ[ℝ]} (hU : ContDiff ℝ ∞ U)
    {c : W → ℍ[ℝ]} (hshift : ∀ w σ (n : ℤ), U (w, σ + n) = c w ^ n * U (w, σ))
    (hc : ∀ w, ‖c w‖ = 1) :
    ∃ k : W × ℂ → ℍ[ℝ], (∀ w z, z ≠ 0 → ContDiffAt ℝ ∞ k (w, z)) ∧ ∀ w (σ : ℝ),
      k (w, Circle.exp (2 * Real.pi * σ)) = star (U (w, σ)) * deriv (fun r => U (w, r)) σ := by
  set K : W × ℝ → ℍ[ℝ] := fun p => star (U p) * fderiv ℝ U p (0, 1) with hKdef
  have hd : ∀ w σ, HasDerivAt (fun r => U (w, r)) (fderiv ℝ U (w, σ) (0, 1)) σ := fun w σ =>
    ((hU.differentiable (by simp) (w, σ)).hasFDerivAt.comp_hasDerivAt σ
      ((hasDerivAt_const σ w).prodMk (hasDerivAt_id σ)))
  have hKd : ∀ w σ, K (w, σ) = star (U (w, σ)) * deriv (fun r => U (w, r)) σ := fun w σ => by
    rw [(hd w σ).deriv]
  have hK : ContDiff ℝ ∞ K := by
    have hL : ContDiff ℝ ∞ fun p : W × ℝ => fderiv ℝ U p (0, 1) :=
      (hU.fderiv_right (by simp)).clm_apply contDiff_const
    exact (contDiff_star_quaternion.comp hU).mul hL
  have hper : ∀ w σ (n : ℤ), K (w, σ + n) = K (w, σ) := fun w σ n => by
    rw [hKd, hKd, hshift, star_mul, ← deriv_comp_add_const (f := fun r => U (w, r)) (a := (n : ℝ))]
    simp only [hshift]
    rw [deriv_const_mul (c w ^ n) (hd w σ).differentiableAt, mul_assoc,
      ← mul_assoc (star (c w ^ n)), Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      norm_zpow, hc, one_zpow]
    simp
  refine ⟨fun p => K (p.1, Complex.arg p.2 / (2 * Real.pi)), fun w z hz => ?_, fun w σ => ?_⟩
  · have hz1 : z * z⁻¹ ∈ Complex.slitPlane := by rw [mul_inv_cancel₀ hz]; simp
    have hb : ContDiffAt ℝ ∞
        (fun y : ℂ => (Complex.arg (y * z⁻¹) + Complex.arg z) / (2 * Real.pi)) z :=
      ((((Manifold.contDiffAt_arg hz1).comp (f := fun y : ℂ => y * z⁻¹) z
        (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const).div_const _)
    refine (hK.contDiffAt.comp (w, z) (contDiffAt_fst.prodMk
      (hb.comp (f := Prod.snd) (w, z) contDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (w, z))
      (isOpen_ne.mem_nhds hz)] with ⟨w', y⟩ hy
    obtain ⟨n, hn'⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      ((Complex.arg_mul_coe_angle (mul_ne_zero hy (inv_ne_zero hz)) hz).symm.trans
        (by rw [inv_mul_cancel_right₀ hz] : (Complex.arg (y * z⁻¹ * z) : Real.Angle) =
          (Complex.arg y : Real.Angle)))
    show K (w', Complex.arg y / (2 * Real.pi)) = K (w', _)
    rw [← hper w' (Complex.arg y / (2 * Real.pi)) n]
    congr 2
    show _ = (Complex.arg (y * z⁻¹) + Complex.arg z) / (2 * Real.pi)
    rw [eq_div_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  · obtain ⟨n, hn'⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (show (Complex.arg (Circle.exp (2 * Real.pi * σ) : ℂ) : Real.Angle) =
        ((2 * Real.pi * σ : ℝ) : Real.Angle) by
        rw [Circle.coe_exp, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod])
    rw [← hKd, ← hper w σ n]
    show K (w, _) = _
    congr 2
    rw [div_eq_iff (by positivity)]
    linarith

end FarTopology.InstantonClosed.Casson
