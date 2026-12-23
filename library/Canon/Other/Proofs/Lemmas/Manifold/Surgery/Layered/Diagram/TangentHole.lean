import Canon.Other.Proofs.Lemmas.Analysis.ParametricIntegral
import Canon.Other.Proofs.Lemmas.Analysis.SignedSquareRoot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Domain
import Mathlib.Algebra.Order.Round

/-!
# Small round holes touching a plane curve

A small circle tangent to an immersed closed plane curve at a simple point has the curve outside
it, with contact of order two there. A direction may be chosen in which finitely many given
points have distinct shadows.

## Main results

* `exists_radius_tangentHole`;
* `exists_norm_eq_one_forall_im_ne_zero`;
* `HoledDisc.fderiv_potential_of_factor_eq_zero`.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace Canon

/-- A small circle touching an immersed closed curve at a simple point has the curve outside it,
with contact of order two. -/
theorem exists_radius_tangentHole {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hper : Periodic c 1)
    {s : ℝ} (h0 : deriv c s ≠ 0) (hinj : ∀ t, c t = c s → ∃ k : ℤ, t = s + k) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℝ, |ρ| < ρ₀ → ∀ m : ℤ,
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, |t - (s + m)| ≤ 1 / 2 → 0 < ψ t) ∧ ∀ t,
        ‖c t - (c s + ρ • (Complex.I * deriv c s))‖ ^ 2 - ‖ρ • (Complex.I * deriv c s)‖ ^ 2 =
          (t - (s + m)) ^ 2 * ψ t := by
  set w := Complex.I * deriv c s with hw
  set q : ℝ → ℂ := fun t => hadamardSlope c s (t - s, (1 : ℝ)) with hqdef
  have hq : ∀ t, (t - s) • q t = c t - c s := fun t => by
    simp [hqdef, smul_hadamardSlope hc]
  have hqc : ContDiff ℝ ∞ q :=
    (contDiff_hadamardSlope hc s).comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
  have hq0 : ∀ t, |t - s| ≤ 1 / 2 → q t ≠ 0 := fun t ht h => by
    rcases eq_or_ne t s with rfl | hne
    · refine h0 ?_
      rw [← h, hqdef]
      simp [hadamardSlope_zero]
    · obtain ⟨k, hk⟩ := hinj t (sub_eq_zero.1 (by rw [← hq, h, smul_zero]))
      rw [abs_le] at ht
      have h₁ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at h₁ h₂
      exact hne (by rw [hk, show k = 0 by omega]; simp)
  set B₀ : ℝ → ℝ := fun t => ⟪c t - c s, w⟫
  have hB₀ : ContDiff ℝ ∞ B₀ := (hc.sub contDiff_const).inner ℝ contDiff_const
  have hB₁ : deriv B₀ s = 0 := by
    have h := ((hc.differentiable (by simp) s).hasDerivAt.sub_const (c s)).inner ℝ
      (hasDerivAt_const s w)
    refine h.deriv.trans ?_
    simp [hw, Complex.inner]
    ring
  obtain ⟨B, hB, -, hBe⟩ := exists_eq_add_sq_mul hB₀ s
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : s - 1 / 2 ≤ s + 1 / 2))
    ((hqc.norm_sq ℝ).continuous.continuousOn)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (s - 1 / 2) (s + 1 / 2)) hB.continuous.continuousOn
  have hxpos : 0 < ‖q x‖ ^ 2 := by
    have := norm_pos_iff.2 (hq0 x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    positivity
  refine ⟨‖q x‖ ^ 2 / (2 * (|C| + 1)), by positivity, fun ρ hρ m => ?_⟩
  refine ⟨fun t => ‖q (t - m)‖ ^ 2 - 2 * ρ * B (t - m),
    ((hqc.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ).sub
      (contDiff_const.mul (hB.comp (contDiff_id.sub contDiff_const))), fun t ht => ?_, fun t => ?_⟩
  · have hI : t - m ∈ Icc (s - 1 / 2) (s + 1 / 2) := by
      rw [abs_le] at ht; constructor <;> linarith
    have h₁ : ‖q x‖ ^ 2 ≤ ‖q (t - m)‖ ^ 2 := hmin hI
    have h₂ := (Real.norm_eq_abs _ ▸ hC _ hI).trans (le_abs_self C)
    have h₃ : |ρ * B (t - m)| ≤ |ρ| * (|C| + 1) := by
      rw [abs_mul]; gcongr; linarith
    have h₄ : |ρ| * (2 * (|C| + 1)) < ‖q x‖ ^ 2 := (lt_div_iff₀ (by positivity)).1 hρ
    linarith [le_abs_self (ρ * B (t - m))]
  · have he : c (t - m) = c t := by simpa using hper.sub_int_mul_eq m (x := t)
    have hd : c t - (c s + ρ • w) = (t - m - s) • q (t - m) - ρ • w := by
      rw [hq, he]; abel
    rw [hd, norm_sub_sq_real, inner_smul_right (𝕜 := ℝ), norm_smul (t - m - s) (q (t - m)),
      mul_pow, Real.norm_eq_abs, sq_abs, hq, he]
    have hb := hBe (t - m)
    simp only [B₀, sub_self, inner_zero_left, hB₁, zero_mul, zero_add, he] at hb
    rw [hb]
    ring

/-- Some direction tells finitely many given vectors from those on its own line. -/
theorem exists_norm_eq_one_forall_im_ne_zero {F : Set ℂ} (hF : F.Finite) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ d ∈ F, d ≠ 0 → (d * conj u).im ≠ 0 := by
  obtain ⟨x, hx⟩ := (hF.image fun d : ℂ => d.im / d.re).exists_notMem
  have hne : (⟨1, x⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  refine ⟨(‖(⟨1, x⟩ : ℂ)‖⁻¹ : ℝ) • (⟨1, x⟩ : ℂ), ?_, fun d hd hd0 h => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · simp [Complex.mul_im] at h
    rcases eq_or_ne d.re 0 with hr | hr
    · rw [hr] at h
      simp [hne] at h
      exact hd0 (Complex.ext hr (by simpa using h))
    · refine hx ⟨d, hd, ?_⟩
      have hn : ‖(⟨1, x⟩ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hne
      field_simp at h ⊢
      linarith

namespace HoledDisc

variable {g : ℕ} (D : HoledDisc g)

/-- On a circle the derivative of the potential is a positive multiple of that of its factor. -/
theorem fderiv_potential_of_factor_eq_zero {o : Option (Fin g)} {p : ℂ}
    (h : D.factor o p = 0) :
    ∃ a > (0 : ℝ), fderiv ℝ D.potential p = a • fderiv ℝ (D.factor o) p := by
  classical
  refine ⟨∏ o' ∈ Finset.univ.erase o, D.factor o' p, D.prod_erase_pos h.le, ?_⟩
  have e : D.potential = fun x => D.factor o x * ∏ o' ∈ Finset.univ.erase o, D.factor o' x :=
    funext fun x => (Finset.mul_prod_erase _ _ (Finset.mem_univ o)).symm
  rw [e, fderiv_fun_mul ((D.contDiff_factor o).differentiable (by simp) p)
    ((contDiff_prod fun o' _ => D.contDiff_factor o').differentiable (by simp) p)]
  simp [h]

/-- The derivative of the factor of a hole. -/
theorem fderiv_factor_some (k : Fin g) (p v : ℂ) :
    fderiv ℝ (D.factor (some k)) p v = 2 * ⟪p - D.centre k, v⟫ := by
  have h := (((hasFDerivAt_id p).sub_const (D.centre k)).norm_sq).sub_const (D.holeRadius k ^ 2)
  exact (congrArg (fun f : ℂ →L[ℝ] ℝ => f v) h.fderiv).trans (by simp; ring)

end HoledDisc

end Canon
