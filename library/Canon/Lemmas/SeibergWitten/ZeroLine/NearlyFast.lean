/-
The fast part of pairs near the ray of vortices that nearly solve the linearised equations.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.FastEnergy
import Canon.Lemmas.SeibergWitten.ZeroLine.RayWeights

/-!
# The fast part near the ray of vortices

On the product of two planes let a pair solve the linearised equations along a line of zeros up to
terms that are small against the fast part. Near the ray of vortices, at a distance `l` from the
places where the ray is far, suppose that the pair is small against `l`. Then the fast part and the
derivatives of both parts along the first plane are small.

## Main result

* `SeibergWitten.ZeroLine.exists_integral_nearlyFast_le`: the estimate.
-/

open Complex MeasureTheory SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

/-- The inequality for the energy of the fast part. -/
private theorem le_of_energy_le {M U B W V V' H Z ε a k : ℝ} (hM : 0 ≤ M) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hεa : ε * (8 * a + 4) ≤ 1 / 4)
    (h1 : M ≤ 6 * U + 12 * k * B + (1 / 8 + ε / 2) * M + ε * (5 * W + V + V' + H) + Z)
    (h2 : V' ≤ M) (h3 : V ≤ 9 * U + 18 * k * B + 3 * ε ^ 2 * W + 3 * M) (h4 : W ≤ a * (M + B)) :
    M ≤ 2 * (15 * U + (30 * k + 1) * B + H + Z) := by
  have h5 : ε ≤ 1 / 16 := by linarith [mul_nonneg hε ha]
  have h6 : ε ^ 2 * W ≤ W := mul_le_of_le_one_left hW (pow_le_one₀ hε (by linarith))
  have h7 : ε * (5 * W + V + V' + H) ≤
      ε * (8 * (a * (M + B)) + 4 * M) + (9 * U + 18 * k * B + H) := by
    have h8 : 5 * W + V + V' + H ≤ (8 * (a * (M + B)) + 4 * M) + (9 * U + 18 * k * B + H) := by
      linarith
    refine (mul_le_mul_of_nonneg_left h8 hε).trans ?_
    rw [mul_add ε]
    exact add_le_add_right (mul_le_of_le_one_left (by positivity) (by linarith)) _
  have h8 := mul_le_mul_of_nonneg_right hεa hM
  have h9 := mul_le_mul_of_nonneg_right hεa hB
  have h10 := mul_nonneg hε hB
  have h11 := mul_le_mul_of_nonneg_right h5 hM
  linarith

/-- The terms of the linearised equations are integrable. -/
private theorem integrable_terms {m : ℂ} {g : ℂ → ℂ → ℝ}
    (hg : ContDiff ℝ ∞ fun p : ℂ × ℂ => g p.1 p.2) {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) :
    (Integrable fun p : ℂ × ℂ => ‖(hessian κ 0 (g p.1) (x p.1) (y p.1) p.2).fst‖ ^ 2) ∧
      (Integrable fun p : ℂ × ℂ => ‖(hessian κ 0 (g p.1) (x p.1) (y p.1) p.2).snd‖ ^ 2) ∧
        (Integrable fun p : ℂ × ℂ => ‖betaSection m (g p.1) p.2‖ ^ 2 * ‖y p.1 p.2‖ ^ 2) ∧
          Integrable fun p : ℂ × ℂ => ‖betaSection m (g p.1) p.2‖ ^ 2 *
            (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) := by
  have h1 := (contDiff_hessian_family (κ := κ) (m := 0) hg hx hy).continuous
  have h2 := hasCompactSupport_hessian_family (κ := κ) (m := 0) g hxc hyc
  have h3 : Continuous fun p : ℂ × ℂ => ‖betaSection m (g p.1) p.2‖ ^ 2 :=
    (continuous_const.mul (continuous_ofReal.comp hg.continuous.neg.rexp)).norm.pow 2
  have h4 := (integrable_mul_parts hy hyc h3).1
  refine ⟨integrable_norm_sq ((WithLp.fstL 2 ℝ _ _).continuous.comp h1)
    (h2.mono fun p hp hp' => hp (congrArg WithLp.fst hp')), integrable_norm_sq
      ((WithLp.sndL 2 ℝ _ _).continuous.comp h1) (h2.mono fun p hp hp' => hp
        (congrArg WithLp.snd hp')), h4, ?_⟩
  simp only [mul_add]
  exact (integrable_mul_parts hx hxc h3).1.add h4

/-- The fast part and the derivatives along the first plane. -/
private theorem exists_integral_fast_small_le (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ K D : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ} {l R : ℝ}, m ≠ 0 → ContDiff ℝ ∞ c →
      (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) → (∀ b, IsPotential κ (c b) m (g b)) → 0 < l →
      ∀ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
        (S q : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))
        (h : ℂ → ℂ → ℝ),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) →
        Integrable (fun p : ℂ × ℂ => ‖S p.1 p.2 + q p.1 p.2‖ ^ 2) →
        Integrable (fun p : ℂ × ℂ => h p.1 p.2 ^ 2) →
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => q p.1 p.2) →
        (∀ b z, ‖S b z - baseHessian κ m g x y b z‖ ≤
          ε * ‖betaSection m (g b) z‖ * (‖x b z‖ + ‖y b z‖)) →
        (∀ b z, x b z ≠ 0 ∨ y b z ≠ 0 →
          ‖z‖ ≤ K * l ∧ ‖m‖ * l ≤ K * (c b + ‖m‖ ^ (2 / 3 : ℝ))) →
        (∀ b z, ‖(q b z).fst‖ ≤ ε * √(fieldSize (c b) m z) * ‖y b z‖ ∧
          ‖fderiv ℝ (fun b => (q b z).snd) b‖ ≤ ε * √(fieldSize (c b) m z) *
            (‖fderiv ℝ (fun b => x b z) b‖ + ‖fderiv ℝ (fun b => y b z) b‖ + h b z)) →
        ∫ p : ℂ × ℂ, ‖S p.1 p.2 + q p.1 p.2‖ ^ 2 ≤ R ^ 2 → ∫ p : ℂ × ℂ, h p.1 p.2 ^ 2 ≤ R ^ 2 →
        ∫ p : ℂ × ℂ, ‖betaSection m (g p.1) p.2‖ ^ 2 *
          (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) ≤ D * R ^ 2 →
        ∫ p : ℂ × ℂ, (fieldSize (c p.1) m p.2 * ‖p.2‖ ^ 2 * ‖x p.1 p.2‖ ^ 2 + ‖x p.1 p.2‖ ^ 2) ≤
          D * (l * R) ^ 2 →
        ∫ p : ℂ × ℂ, ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 ≤ C * R ^ 2 ∧
          ∫ p : ℂ × ℂ, ‖fderiv ℝ (fun b => y b p.2) p.1‖ ^ 2 ≤ C * R ^ 2 ∧
          ∫ p : ℂ × ℂ, (fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 + ‖fderiv ℝ (y p.1) p.2‖ ^ 2) ≤
            C * R ^ 2 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_integral_energy_le hκ
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_fast_le hκ
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * (8 * C₂ + 4) ≤ 1 / 4 := by
    refine ⟨1 / (4 * (8 * C₂ + 4)), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · field_simp
      exact le_rfl
  refine ⟨ε, hε, hε1, fun K D => ?_⟩
  set C₃ := 2 * (16 + (30 * (1 + κ) + 1) * |D| + (C₁ * K) ^ 2 * |D|) with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨9 + 18 * (1 + κ) * |D| + 4 * (C₂ * (C₃ + |D|)) + 4 * C₃, by positivity,
    fun {m c g l R} hm hc hcm hg hl x y S q h hx hy hxc hyc hSq hh hq hS hK hqs hU hH hB hZ => ?_⟩
  have hF : Continuous fun p : ℂ × ℂ => fieldSize (c p.1) m p.2 :=
    continuous_fieldSize.comp ((hc.continuous.comp continuous_fst).prodMk continuous_snd)
  have hF0 (p : ℂ × ℂ) := (fieldSize_pos hm (c p.1) p.2).le
  obtain ⟨iA, -, iy, iB⟩ :=
    integrable_terms (κ := κ) (m := m) (contDiff_potential hκ hm hc hg) hx hy hxc hyc
  have iY := integrable_norm_sq (μ := volume) (continuous_base hy).2
    (hasCompactSupport_base hy hyc).2
  have iX := integrable_norm_sq (μ := volume) (continuous_base hx).1
    (hasCompactSupport_base hx hxc).1
  have iW := (integrable_mul_parts hy hyc hF).1
  obtain ⟨ix, iVx, -⟩ := integrable_mul_parts hx hxc (continuous_const (y := (1 : ℝ)))
  obtain ⟨-, iVy, idy⟩ := integrable_mul_parts hy hyc (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at iVx iVy idy ix
  have iz := (integrable_mul_parts hx hxc (f := fun p => fieldSize (c p.1) m p.2 * ‖p.2‖ ^ 2)
    (hF.mul (continuous_snd.norm.pow 2))).1
  have i1 := hSq.const_mul 6
  have i2 := iB.const_mul (12 * (1 + κ))
  have i3 := (iA.fun_add iY).const_mul (1 / 8 + ε / 2)
  have i4 := ((((iW.const_mul 5).fun_add iVx).fun_add iVy).fun_add hh).const_mul ε
  have i5 := (iz.fun_add ix).const_mul (ε * (C₁ * K / l) ^ 2)
  have e1 := h1 hm hc hg hε.le hε1 hcm hl x y S q h hx hy hxc hyc hq hS hK hqs _
    ((((i1.fun_add i2).fun_add i3).fun_add i4).fun_add i5) fun p => rfl
  rw [integral_add (((i1.fun_add i2).fun_add i3).fun_add i4) i5,
    integral_add ((i1.fun_add i2).fun_add i3) i4, integral_add (i1.fun_add i2) i3,
    integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_add (((iW.const_mul 5).fun_add iVx).fun_add iVy) hh,
    integral_add ((iW.const_mul 5).fun_add iVx) iVy, integral_add (iW.const_mul 5) iVx,
    integral_const_mul] at e1
  have e0 : 0 ≤ ∫ p : ℂ × ℂ, ‖(hessian κ 0 (g p.1) (x p.1) (y p.1) p.2).fst‖ ^ 2 :=
    integral_nonneg fun p => sq_nonneg _
  have e0' : 0 ≤ ∫ p : ℂ × ℂ, ‖baseDeriv y 1 p.1 p.2 - I • baseDeriv y I p.1 p.2‖ ^ 2 :=
    integral_nonneg fun p => sq_nonneg _
  have e2 := (integral_norm_fderiv_base_sq_le hy hyc).2
  have e3 := (integral_norm_fderiv_base_sq_le hx hxc).1.trans (integral_mono iX
    ((((hSq.const_mul 9).fun_add (iB.const_mul (18 * (1 + κ)))).fun_add
      (iW.const_mul (3 * ε ^ 2))).fun_add (iA.const_mul 3)) fun p =>
        norm_base_sq_le hκ.le hε1 (hS p.1 p.2) hm (hqs p.1 p.2).1)
  rw [integral_add (((hSq.const_mul 9).fun_add (iB.const_mul (18 * (1 + κ)))).fun_add
    (iW.const_mul (3 * ε ^ 2))) (iA.const_mul 3), integral_add ((hSq.const_mul 9).fun_add
      (iB.const_mul (18 * (1 + κ)))) (iW.const_mul (3 * ε ^ 2)), integral_add (hSq.const_mul 9)
        (iB.const_mul (18 * (1 + κ))), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at e3
  have e4 : ∫ p : ℂ × ℂ, (fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 +
      ‖fderiv ℝ (y p.1) p.2‖ ^ 2) ≤
        C₂ * ((∫ p : ℂ × ℂ, ‖(hessian κ 0 (g p.1) (x p.1) (y p.1) p.2).fst‖ ^ 2) +
          ∫ p : ℂ × ℂ, ‖betaSection m (g p.1) p.2‖ ^ 2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2)) := by
    rw [← integral_add iA iB, ← integral_const_mul]
    refine (integral_le_of_slices (iW.add idy) ((iA.fun_add iy).const_mul C₂) fun b => ?_).trans
      (integral_mono ((iA.fun_add iy).const_mul C₂) ((iA.fun_add iB).const_mul C₂) fun p => ?_)
    · rw [integral_const_mul]
      simp only [hessian_zero]
      exact h2 hm (hg b) (y b) (contDiff_slice hy b) (hasCompactSupport_slice hyc b)
    · dsimp only
      gcongr
      exact le_add_of_nonneg_left (sq_nonneg _)
  have e5 : ∫ p : ℂ × ℂ, fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 ≤
      ∫ p : ℂ × ℂ, (fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 + ‖fderiv ℝ (y p.1) p.2‖ ^ 2) :=
    integral_mono iW (iW.add idy) fun p => le_add_of_nonneg_right (sq_nonneg _)
  have e6 : 0 ≤ ∫ p : ℂ × ℂ, ‖betaSection m (g p.1) p.2‖ ^ 2 *
      (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) := integral_nonneg fun p => by positivity
  have e7 : 0 ≤ ∫ p : ℂ × ℂ, fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 :=
    integral_nonneg fun p => mul_nonneg (hF0 p) (sq_nonneg _)
  have e8 : ε * (C₁ * K / l) ^ 2 * ∫ p : ℂ × ℂ, (fieldSize (c p.1) m p.2 * ‖p.2‖ ^ 2 *
      ‖x p.1 p.2‖ ^ 2 + ‖x p.1 p.2‖ ^ 2) ≤ (C₁ * K) ^ 2 * |D| * R ^ 2 := by
    have e9 : D * (l * R) ^ 2 ≤ |D| * (l * R) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hZ.trans e9) (by positivity)).trans ?_
    have e10 : ε * (C₁ * K / l) ^ 2 * (|D| * (l * R) ^ 2) = ε * ((C₁ * K) ^ 2 * |D| * R ^ 2) := by
      field_simp
    rw [e10]
    exact mul_le_of_le_one_left (by positivity) hε1
  rw [integral_add iA iY] at e1
  have e9 := le_of_energy_le (a := C₂) (k := 1 + κ) (add_nonneg e0 e0')
    (integral_nonneg fun p : ℂ × ℂ => sq_nonneg ‖S p.1 p.2 + q p.1 p.2‖) e6 e7
    (integral_nonneg fun p : ℂ × ℂ => sq_nonneg (h p.1 p.2)) hε.le hC₂.le (by positivity) hε2 e1
    (e2.trans (le_add_of_nonneg_left e0)) (by linarith) (by linarith [mul_nonneg hC₂.le e0'])
  have e10 := hB.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg R))
  have e11 := mul_le_mul_of_nonneg_left e10 (show 0 ≤ 30 * (1 + κ) + 1 by positivity)
  have e12 := e9.trans (show _ ≤ C₃ * R ^ 2 by rw [hC₃]; linarith)
  have e14 := e4.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((le_add_of_nonneg_right e0').trans e12) e10) hC₂.le)
  have e15 : 3 * ε ^ 2 * ∫ p : ℂ × ℂ, fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 ≤
      3 * (C₂ * (C₃ * R ^ 2 + |D| * R ^ 2)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left e7 (pow_le_one₀ hε.le hε1)).trans
      (e5.trans e14)) zero_le_three
  have e16 := mul_le_mul_of_nonneg_left e10 (show 0 ≤ 18 * (1 + κ) by positivity)
  have e17 : 0 ≤ 9 * R ^ 2 + 18 * (1 + κ) * (|D| * R ^ 2) := by positivity
  have e18 : 0 ≤ C₂ * (C₃ * R ^ 2 + |D| * R ^ 2) := by positivity
  have e19 : 0 ≤ C₃ * R ^ 2 := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The derivative of the slow part in the planes. -/
private theorem exists_integral_slow_small_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧
    ∀ {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ} {ε l D L R : ℝ}, m ≠ 0 → ContDiff ℝ ∞ c →
      (∀ b, IsPotential κ (c b) m (g b)) → 0 ≤ ε → ε ≤ 1 → 0 < l →
      ∀ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
        (S q : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) →
        Integrable (fun p : ℂ × ℂ => ‖S p.1 p.2 + q p.1 p.2‖ ^ 2) →
        (∀ b z, ‖S b z - baseHessian κ m g x y b z‖ ≤
          ε * ‖betaSection m (g b) z‖ * (‖x b z‖ + ‖y b z‖)) →
        (∀ b z, ‖(q b z).snd‖ ≤ ε * √(fieldSize (c b) m z) * (‖x b z‖ + ‖y b z‖)) →
        0 ≤ L → (∀ b z, x b z ≠ 0 → fieldSize (c b) m z * l ^ 2 ≤ L) →
        ∫ p : ℂ × ℂ, ‖S p.1 p.2 + q p.1 p.2‖ ^ 2 ≤ R ^ 2 →
        ∫ p : ℂ × ℂ, ‖x p.1 p.2‖ ^ 2 ≤ (l * R) ^ 2 →
        ∫ p : ℂ × ℂ, ‖betaSection m (g p.1) p.2‖ ^ 2 *
          (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) ≤ D * R ^ 2 →
        ∫ p : ℂ × ℂ, ‖fderiv ℝ (fun b => y b p.2) p.1‖ ^ 2 ≤ D * R ^ 2 →
        ∫ p : ℂ × ℂ, fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 ≤ D * R ^ 2 →
          ∫ p : ℂ × ℂ, ‖fderiv ℝ (x p.1) p.2‖ ^ 2 ≤ C * (1 + D + L) * R ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_integral_slow_le hκ
  refine ⟨C * (36 + 18 * κ), by positivity, fun {m c g ε l D L R} hm hc hg hε hε1 hl x y S q hx hy
    hxc hyc hSq hS hq hL0 hL hU hX hB hV hW => ?_⟩
  have hF : Continuous fun p : ℂ × ℂ => fieldSize (c p.1) m p.2 :=
    continuous_fieldSize.comp ((hc.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨-, iA, -, iB⟩ :=
    integrable_terms (κ := κ) (m := m) (contDiff_potential hκ hm hc hg) hx hy hxc hyc
  have iWx := (integrable_mul_parts hx hxc hF).1
  have iW := (integrable_mul_parts hy hyc hF).1
  have iVy := (integrable_mul_parts hy hyc (continuous_const (y := (1 : ℝ)))).2.1
  obtain ⟨ix, -, idx⟩ := integrable_mul_parts hx hxc (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at iVy idx ix
  have e1 := integral_le_of_slices idx ((iA.fun_add iWx).const_mul C) fun b => by
    rw [integral_const_mul]
    simp only [hessian_zero]
    exact h1 hm (hg b) (x b) (contDiff_slice hx b) (hasCompactSupport_slice hxc b)
  have e2 : ∫ p : ℂ × ℂ, fieldSize (c p.1) m p.2 * ‖x p.1 p.2‖ ^ 2 ≤ L * R ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hl 2)
    rw [← integral_const_mul]
    refine (integral_mono (iWx.const_mul (l ^ 2)) (ix.const_mul L) fun p => ?_).trans ?_
    · dsimp only
      rcases eq_or_ne (x p.1 p.2) 0 with h2 | h2
      · simp [h2]
      · rw [← mul_assoc, mul_comm (l ^ 2)]
        exact mul_le_mul_of_nonneg_right (hL p.1 p.2 h2) (sq_nonneg _)
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hX hL0).trans_eq ?_
      ring
  have e3 := integral_mono iA ((((hSq.const_mul 9).fun_add (iB.const_mul (18 * (1 + κ)))).fun_add
    ((iWx.fun_add iW).const_mul 6)).fun_add (iVy.const_mul 12)) fun p =>
      (norm_snd_sq_le (c := c) hκ.le hε1 (hS p.1 p.2) hm hε (hq p.1 p.2)).trans_eq
        (by rw [mul_add (fieldSize _ _ _)])
  rw [integral_add (((hSq.const_mul 9).fun_add (iB.const_mul (18 * (1 + κ)))).fun_add
    ((iWx.fun_add iW).const_mul 6)) (iVy.const_mul 12), integral_add ((hSq.const_mul 9).fun_add
      (iB.const_mul (18 * (1 + κ)))) ((iWx.fun_add iW).const_mul 6), integral_add (hSq.const_mul 9)
        (iB.const_mul (18 * (1 + κ))), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add iWx iW] at e3
  rw [integral_const_mul, integral_add iA iWx] at e1
  refine e1.trans ?_
  rw [mul_assoc C, mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have e4 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 18 * (1 + κ) by positivity)
  have e5 : 0 ≤ (1 + κ) * R ^ 2 := by positivity
  have e6 : 0 ≤ L * R ^ 2 := by positivity
  have e7 : 0 ≤ κ * (L * R ^ 2) := by positivity
  linarith [sq_nonneg R]

/-- **The fast part near the ray of vortices.** -/
theorem exists_integral_nearlyFast_le (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, ∃ C : ℝ,
    ∀ {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ} {l R : ℝ}, m ≠ 0 → ContDiff ℝ ∞ c →
      (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) → (∀ b, IsPotential κ (c b) m (g b)) → 0 < l →
      ∀ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
        (S q : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))
        (h : ℂ → ℂ → ℝ),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) → Continuous (fun p : ℂ × ℂ => S p.1 p.2) →
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => q p.1 p.2) → Continuous (fun p : ℂ × ℂ => h p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => h p.1 p.2) →
        (∀ b z, ‖S b z - baseHessian κ m g x y b z‖ ≤
          ε * ‖betaSection m (g b) z‖ * (‖x b z‖ + ‖y b z‖)) →
        (∀ b z, x b z ≠ 0 ∨ y b z ≠ 0 →
          ‖z‖ ≤ K * l ∧ ‖m‖ * l ≤ K * (c b + ‖m‖ ^ (2 / 3 : ℝ))) →
        (∀ b z, ‖(q b z).fst‖ ≤ ε * √(fieldSize (c b) m z) * ‖y b z‖ ∧
          ‖(q b z).snd‖ ≤ ε * √(fieldSize (c b) m z) * (‖x b z‖ + ‖y b z‖) ∧
          ‖fderiv ℝ (fun b => (q b z).snd) b‖ ≤ ε * √(fieldSize (c b) m z) *
            (‖fderiv ℝ (fun b => x b z) b‖ + ‖fderiv ℝ (fun b => y b z) b‖ + h b z)) →
        ∫ b, ∫ z, (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) ≤ (l * R) ^ 2 →
        ∫ b, ∫ z, (‖S b z + q b z‖ ^ 2 + h b z ^ 2) ≤ R ^ 2 →
        ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 +
            ‖fderiv ℝ (y b) z‖ ^ 2 + fieldSize (c b) m z * ‖y b z‖ ^ 2) ≤ C * R ^ 2 ∧
          ∫ b, ∫ z, ‖z‖ ^ 2 * (fieldSize (c b) m z * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) +
            ‖fderiv ℝ (x b) z‖ ^ 2 + ‖fderiv ℝ (y b) z‖ ^ 2) ≤ C * (l * R) ^ 2 ∧
          ∀ L : ℝ, 0 ≤ L → (∀ b z, x b z ≠ 0 ∨ y b z ≠ 0 → fieldSize (c b) m z * l ^ 2 ≤ L) →
            ∫ b, ∫ z, ‖fderiv ℝ (x b) z‖ ^ 2 ≤ C * (1 + L) * R ^ 2 := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_integral_weights_le hκ
  obtain ⟨ε₂, hε₂, hε₂1, h2⟩ := exists_integral_fast_small_le hκ
  obtain ⟨C₃, hC₃, h3⟩ := exists_integral_slow_small_le hκ
  obtain ⟨C₄, hC₄, h4⟩ := exists_norm_sections_sq_le hκ
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (√C₄ + 2) ≤ ε₁ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ := by
    refine ⟨min (ε₁ / (√C₄ + 2)) ε₂, by positivity, ?_, ?_, min_le_right _ _⟩
    · rw [← le_div_iff₀ (by positivity)]
      exact min_le_left _ _
    · refine (min_le_left _ _).trans (div_le_self hε₁.le ?_)
      linarith [Real.sqrt_nonneg C₄]
  refine ⟨ε, hε, fun K => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := h1 K
  obtain ⟨C₂, hC₂, h2⟩ := h2 K (C₁ + 1)
  refine ⟨3 * C₂ + C₁ + C₃ * (1 + C₁ + C₂), fun {m c g l R} hm hc hcm hg hl x y S q h hx hy hxc hyc
    hS hq hh hhc hSB hK hqs hxy hR => ?_⟩
  have hF0 (p : ℂ × ℂ) := (fieldSize_pos hm (c p.1) p.2).le
  have hTB (b z : ℂ) : ‖S b z + q b z - baseHessian κ m g x y b z‖ ≤
      ε₁ * √(fieldSize (c b) m z) * (‖x b z‖ + ‖y b z‖) := by
    have e1 : ‖betaSection m (g b) z‖ ≤ √C₄ * √(fieldSize (c b) m z) := by
      rw [← Real.sqrt_mul hC₄.le]
      exact Real.le_sqrt_of_sq_le (h4 hm (hg b) z).2.1
    have e2 : ‖q b z‖ ≤ ‖(q b z).fst‖ + ‖(q b z).snd‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      linarith [mul_nonneg (norm_nonneg (q b z).fst) (norm_nonneg (q b z).snd)]
    have e3 : ε * ‖betaSection m (g b) z‖ * (‖x b z‖ + ‖y b z‖) ≤
        ε * (√C₄ * √(fieldSize (c b) m z)) * (‖x b z‖ + ‖y b z‖) := by gcongr
    have e4 : ε * (√C₄ + 2) * (√(fieldSize (c b) m z) * (‖x b z‖ + ‖y b z‖)) ≤
        ε₁ * (√(fieldSize (c b) m z) * (‖x b z‖ + ‖y b z‖)) := by gcongr
    have e5 : 0 ≤ ε * √(fieldSize (c b) m z) * ‖x b z‖ := by positivity
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add ((hSB b z).trans e3) (e2.trans (add_le_add
      (hqs b z).1 (hqs b z).2.1))).trans ?_)
    linarith
  have hT : Continuous fun p : ℂ × ℂ => S p.1 p.2 + q p.1 p.2 := hS.add hq.continuous
  have iT : Integrable fun p : ℂ × ℂ => ‖S p.1 p.2 + q p.1 p.2‖ ^ 2 :=
    integrable_of_eq_zero hxc hyc (hT.norm.pow 2) fun p hp hp' => by
      simp [eq_zero_of_norm_sub_le (T := fun b z => S b z + q b z) hx hy hTB hp hp']
  have ih : Integrable fun p : ℂ × ℂ => h p.1 p.2 ^ 2 :=
    (hh.pow 2).integrable_of_hasCompactSupport (hhc.mono fun p hp hp' => hp
      (by simp [show h p.1 p.2 = 0 from hp']))
  have ix := integrable_norm_sq (μ := volume) hx.continuous hxc
  have iy := integrable_norm_sq (μ := volume) hy.continuous hyc
  have hprod {f : ℂ × ℂ → ℝ} (hf : Integrable f) : ∫ b, ∫ z, f (b, z) = ∫ p, f p :=
    (integral_prod f hf).symm
  have hxy' := (hprod (ix.fun_add iy)).symm.trans_le hxy
  have hR' := (hprod (iT.fun_add ih)).symm.trans_le hR
  rw [integral_add iT ih] at hR'
  have hU : ∫ p : ℂ × ℂ, ‖S p.1 p.2 + q p.1 p.2‖ ^ 2 ≤ R ^ 2 :=
    (le_add_of_nonneg_right (integral_nonneg fun p => sq_nonneg _)).trans hR'
  have hH : ∫ p : ℂ × ℂ, h p.1 p.2 ^ 2 ≤ R ^ 2 :=
    (le_add_of_nonneg_left (integral_nonneg fun p => sq_nonneg _)).trans hR'
  have hcm' {δ : ℝ} (hδ : ε ≤ δ) (b : ℂ) : ‖fderiv ℝ c b‖ ≤ δ * ‖m‖ :=
    (hcm b).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg m))
  obtain ⟨w1, w2⟩ := h1 hm hc (hcm' hε2) hg hl x y (fun b z => S b z + q b z) hx hy hxc hyc hT
    hTB hK hxy' hU
  have iw := integrable_weights (m := m) hx hy hxc hyc hc.continuous
  have hZ : ∫ p : ℂ × ℂ, (fieldSize (c p.1) m p.2 * ‖p.2‖ ^ 2 * ‖x p.1 p.2‖ ^ 2 +
      ‖x p.1 p.2‖ ^ 2) ≤ (C₁ + 1) * (l * R) ^ 2 := by
    refine (integral_mono_of_nonneg (.of_forall fun p => ?_) (iw.fun_add (ix.fun_add iy))
      (.of_forall fun p => ?_)).trans ?_
    · have := hF0 p
      positivity
    · have e1 := mul_nonneg (hF0 p) (mul_nonneg (sq_nonneg ‖p.2‖) (sq_nonneg ‖y p.1 p.2‖))
      have e2 : 0 ≤ ‖p.2‖ ^ 2 * (‖fderiv ℝ (x p.1) p.2‖ ^ 2 + ‖fderiv ℝ (y p.1) p.2‖ ^ 2) := by
        positivity
      dsimp only
      linarith [sq_nonneg ‖y p.1 p.2‖]
    · rw [integral_add iw (ix.fun_add iy), add_mul, one_mul]
      exact add_le_add w1 hxy'
  have hqs' (b z : ℂ) : ‖(q b z).fst‖ ≤ ε₂ * √(fieldSize (c b) m z) * ‖y b z‖ ∧
      ‖fderiv ℝ (fun b => (q b z).snd) b‖ ≤ ε₂ * √(fieldSize (c b) m z) *
        (‖fderiv ℝ (fun b => x b z) b‖ + ‖fderiv ℝ (fun b => y b z) b‖ + h b z) := by
    have e1 : 0 < ε * √(fieldSize (c b) m z) :=
      mul_pos hε (Real.sqrt_pos.2 (fieldSize_pos hm (c b) z))
    have e2 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hqs b z).2.2) e1
    exact ⟨(hqs b z).1.trans (by gcongr), (hqs b z).2.2.trans (by gcongr)⟩
  obtain ⟨v1, v2, v3⟩ := h2 hm hc (hcm' hε3) hg hl x y S q h hx hy hxc hyc iT ih hq
    (fun b z => (hSB b z).trans (by gcongr)) hK hqs' hU hH
    (w2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R))) hZ
  obtain ⟨-, iVx, idx⟩ := integrable_mul_parts hx hxc (continuous_const (y := (1 : ℝ)))
  obtain ⟨-, iVy, idy⟩ := integrable_mul_parts hy hyc (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at iVx iVy idx idy
  have iW := (integrable_mul_parts hy hyc (f := fun p => fieldSize (c p.1) m p.2)
    (continuous_fieldSize.comp ((hc.continuous.comp continuous_fst).prodMk continuous_snd))).1
  rw [integral_add iW idy] at v3
  have e0 : 0 ≤ (C₁ + C₃ * (1 + C₁ + C₂)) * R ^ 2 := by positivity
  have e1 : 0 ≤ (3 * C₂ + C₃ * (1 + C₁ + C₂)) * (l * R) ^ 2 := by positivity
  refine ⟨?_, (hprod iw).trans_le (w1.trans (by linarith)), fun L hL0 hL => ?_⟩
  · refine (hprod (((iVx.fun_add iVy).fun_add idy).fun_add iW)).trans_le ?_
    rw [integral_add ((iVx.fun_add iVy).fun_add idy) iW, integral_add (iVx.fun_add iVy) idy,
      integral_add iVx iVy]
    linarith
  · refine (hprod idx).trans_le ((h3 (D := C₁ + C₂) hm hc hg hε.le (hε3.trans hε₂1) hl x y S q hx hy
      hxc hyc iT hSB (fun b z => (hqs b z).2.1) hL0 (fun b z hb => hL b z (.inl hb)) hU ?_ ?_ ?_
        ?_).trans ?_)
    · exact (integral_mono ix (ix.add iy) fun p => le_add_of_nonneg_right (sq_nonneg _)).trans hxy'
    · exact w2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R))
    · exact v2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R))
    · have e2 : 0 ≤ ∫ p : ℂ × ℂ, ‖fderiv ℝ (y p.1) p.2‖ ^ 2 := integral_nonneg fun p => sq_nonneg _
      linarith [mul_nonneg hC₁.le (sq_nonneg R)]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
      have e2 : 0 ≤ (3 * C₂ + C₁) * (1 + L) + C₃ * (C₁ + C₂) * L := by positivity
      linarith

end SeibergWitten.ZeroLine
