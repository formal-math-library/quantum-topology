/-
The regions where a section is a normal coordinate of a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError

/-!
# Regions of normal sections

The equations of a normal coordinate of a holomorphic curve are bounds by powers of its length. So
they hold trivially away from the zeros, and they hold on the closure of a set if they hold on it.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.of_forall_norm_lt`
* `SeibergWitten.VortexSurface.IsNormalSection.closure`
-/

open Manifold MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}

/-- Whether a section is a normal coordinate matters only near its zeros. -/
theorem IsNormalSection.of_forall_norm_lt {Ω Ω' : Set (ℝ × Y)} {d : ℝ}
    (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C) (hd : 0 < d)
    (h : ∀ p ∈ Ω', ‖σ p.1 p.2‖ < d → p ∈ Ω) : IsNormalSection he u v Ω' σ P B := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have h1 {C M F N : ℝ} {t : ℝ} {y : Y} (hN : 0 ≤ N) (hM : F ≤ M * N)
      (hF : (t, y) ∈ Ω → F ≤ C * ‖σ t y‖ ^ 2 * N) (hp : (t, y) ∈ Ω') :
      F ≤ (|C| + |M| / d ^ 2) * ‖σ t y‖ ^ 2 * N := by
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
      (sq_nonneg ‖σ t y‖)) hN
    have h3 : 0 ≤ |M| / d ^ 2 * ‖σ t y‖ ^ 2 * N := by positivity
    have h4 : 0 ≤ |C| * ‖σ t y‖ ^ 2 * N := by positivity
    rw [add_mul, add_mul]
    rcases lt_or_ge ‖σ t y‖ d with h5 | h5
    · linarith [hF (h _ hp h5)]
    · have h6 : |M| ≤ |M| / d ^ 2 * ‖σ t y‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h5 2) (abs_nonneg M)
      linarith [mul_le_mul_of_nonneg_right h6 hN, mul_le_mul_of_nonneg_right (le_abs_self M) hN]
  refine { hσ with
    exists_pathDirac_le := ?_
    exists_normalVector_le := ?_ }
  · obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
    refine ⟨|C| + |7 * K ^ 2 + 4 * K ^ 3| / d ^ 2, fun t y hp => ?_⟩
    refine (h1 zero_le_one ((norm_sub_le_of_le ?_ ?_).trans_eq (mul_one _).symm)
      (fun hp => (hC t y hp).trans_eq (mul_one _).symm) hp).trans_eq (mul_one _)
    · refine (hK.norm_pathDirac_le (M := K + 1 / 2 * K * K) fun k => ?_).trans ?_
      · refine norm_sub_le_of_le ((hK.norm_deriv_le t y _).trans_eq ?_) ?_
        · rw [norm_unit, mul_one]
        · rw [norm_smul, norm_mul, norm_mul, norm_imQ (hn1 y), mul_one,
            Real.norm_of_nonneg (by norm_num)]
          refine mul_le_mul (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_)
            (by norm_num)) (hK.norm_le t y) (norm_nonneg _) (by positivity)
          rw [norm_unit, mul_one]
          exact hK.norm_form_le t y
      · have h4 := mul_le_mul_of_nonneg_left (hK.norm_le t y) hK0
        nlinarith [hK.one_le]
    · rw [norm_smul, norm_mul, norm_star, pathGradient_norm_sq
        (hσ.contMDiff.mdifferentiableAt (by simp)), norm_smul, Real.norm_two,
        Real.norm_of_nonneg (by norm_num)]
      have h4 := mul_le_mul ((hK.norm_normalVector_le t y (σ t y)).trans
        (mul_le_mul_of_nonneg_left (hK.norm_le t y) (by positivity))) (hK.norm_spinor_le t y)
          (norm_nonneg _) (by positivity)
      linarith
  · obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
    refine ⟨|C| + |16 * K ^ 2 + 1| / d ^ 2, fun t y hp w hw =>
      h1 (sq_nonneg _) ?_ (fun hp => hC t y hp w hw) hp⟩
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (hK.norm_normalVector_le t y w) 2
    rw [mul_pow, mul_pow] at h4
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    linarith

omit [CompactSpace Y] in
/-- A section that is a normal coordinate of a curve on a set is one on its closure. -/
theorem IsNormalSection.closure {Ω : Set (ℝ × Y)} (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) : IsNormalSection he u v (closure Ω) σ P B := by
  have h0 (C : ℝ) : Continuous fun p : ℝ × Y => C * ‖σ p.1 p.2‖ ^ 2 :=
    (hσ.contMDiff.continuous.norm.pow 2).const_mul C
  refine { hσ with
    exists_pathDirac_le := ?_
    exists_normalVector_le := ?_ }
  · obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
    have h1 := (contMDiff_pathGradient he (c := fun s z => ‖σ s z‖ ^ 2)
      ((contDiff_norm_sq ℝ).contMDiff.comp hσ.contMDiff)).continuous
    have h2 : Continuous fun p : ℝ × Y => pathDirac he u P σ p.1 p.2 - (1 / 2 : ℝ) •
        (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) p.1 p.2) * B p.1 p.2) :=
      (contMDiff_pathDirac hn hσ.contMDiff_form hσ.contMDiff).continuous.sub
        ((h1.star.mul hσ.contMDiff_spinor.continuous).const_smul (1 / 2 : ℝ) :)
    have h3 := le_on_closure (fun p (hp : p ∈ Ω) => hC p.1 p.2 hp) h2.norm.continuousOn
      (h0 C).continuousOn
    exact ⟨C, fun t y hp => (h3 hp :)⟩
  · obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
    refine ⟨C, fun t y hp w hw => ?_⟩
    have h1 := (contMDiff_alphaPart hn hv w).continuous
    have h2 : Continuous fun p : ℝ × Y =>
        normalVector e σ p.1 p.2 (alphaPart (v p.1 p.2) (direction he u p.2) w) :=
      continuous_finsetSum _ fun k _ =>
        (ContinuousLinearMap.toSpanSingleton ℝ (unit k)).continuous.comp
          ((contMDiff_pathDeriv he hσ.contMDiff (unit k)).continuous.inner h1)
    have h3 : alphaPart (v t y) (direction he u y) w = w := by
      rw [alphaPart, hw, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one,
        sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
    have h4 := le_on_closure (fun p (hp : p ∈ Ω) => hC p.1 p.2 hp _ (imQ_mul_alphaPart (φ := w)
      (hv1 p.1 p.2) (hn1 p.2))) ((h2.norm.pow 2).sub (h1.norm.pow 2)).abs.continuousOn
        ((h0 C).mul (h1.norm.pow 2)).continuousOn hp
    simpa only [h3] using h4

end SeibergWitten.VortexSurface
