/-
The energy of the zeros and the connection, for large perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.SeibergWitten.LargeField.MeanEnergy
import Canon.Lemmas.SeibergWitten.LargeField.WindingEnergy

/-!
# The energy of the zeros and the connection

Let `(a, φ)` be a solution on the cylinder over a contact manifold, whose perturbation is a large
multiple `r` of the Reeb field. Where the part `α` of `φ` is long, the derivative of its phase is
nearly that of the phase of `φ`, which is determined by the equations of first order for the vector
of `φ`. So the energy of the zeros of `α` is minus the integral of the connection along the Reeb
field, up to a constant and terms that are small where `φ` moves slowly.

## Main result

* `SeibergWitten.LargeField.exists_abs_slabEnergy_add_sub_le`: the energy of the zeros.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix Quaternion
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

open VortexSurface (IsReebFrame)

/-- The cut-off inverse is near the inverse where the number is near one. -/
private theorem abs_cutInverse_sq_sub_one_mul_le {x : ℝ} (hx : 0 ≤ x) :
    |cutInverse (x ^ 2) - 1| * x ≤ 12 * |1 - x ^ 2| := by
  rcases le_or_gt (3 / 4) (x ^ 2) with h | h
  · have h1 : 1 / 2 ≤ x := by
      by_contra! h2
      nlinarith
    have h2 : cutInverse (x ^ 2) = (x ^ 2)⁻¹ := by
      rw [cutInverse, Real.smoothTransition.one_of_one_le (by linarith), one_div]
    have h3 : (x ^ 2)⁻¹ - 1 = (1 - x ^ 2) * (x ^ 2)⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ (by positivity)]
    have h4 : (x ^ 2)⁻¹ * x ≤ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
    rw [h2, h3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x ^ 2)⁻¹), mul_assoc]
    nlinarith [abs_nonneg (1 - x ^ 2)]
  · have h1 := cutInverse_sq_mul_le hx
    have h2 : x ≤ 1 := by nlinarith
    have h3 : 1 / 4 ≤ |1 - x ^ 2| := le_abs.2 (.inl (by linarith))
    have h4 : |cutInverse (x ^ 2) - 1| * x ≤ (cutInverse (x ^ 2) + 1) * x :=
      mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [h1.1], by linarith⟩) hx
    linarith [h1.2]

/-- The parts of a spinor are orthogonal for the complex product. -/
theorem inner_betaPart_mul_imQ_alphaPart {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (φ ψ : ℍ[ℝ]) : ⟪betaPart v n φ * imQ n, alphaPart v n ψ⟫ = 0 := by
  have h1 := imQ_mul_alphaPart (φ := ψ) hv hn
  have h2 := imQ_mul_betaPart (φ := φ) hv hn
  set a := alphaPart v n ψ
  set b := betaPart v n φ
  have h3 : ⟪imQ v * b, a⟫ = -⟪b, imQ v * a⟫ := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have h4 := inner_mul_imQ n b a
  rw [h2, inner_neg_left, h1] at h3
  linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 in
/-- The derivative of the phase of the part `α` is nearly that of the phase of the spinor. -/
theorem abs_phaseForm_sub_le (hz : MonopoleFloer.IsSmoothFamily z) (t : ℝ) (y : Y) (k : Fin 3) :
    |phaseForm he u v z t y k -
      phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) t y| ≤
      12 * |1 - ‖alphaPath he u v z t y‖ ^ 2| *
          gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
        ‖betaPath he u v z t y‖ * (gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
          gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y) := by
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz
  have hβ := isSmoothFunctionFamily_betaPath (he := he) (u := u) hdir hv hz
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hadd (t : ℝ) (y : Y) : (z t).2 y = alphaPath he u v z t y + betaPath he u v z t y :=
    (alphaPart_add_betaPart _ _ _).symm
  have hβn : IsSmoothFunctionFamily fun t y => betaPath he u v z t y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hβ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  set a : ℝ → Y → Fin 3 → ℝ := fun t => (z t).1
  -- the part `β` does not matter
  have h1 : ⟪covariantPath he u a (some k) (betaPath he u v z) t y * imQ (direction he u y),
      alphaPath he u v z t y⟫ = -⟪betaPath he u v z t y * imQ (direction he u y),
        covariantPath he u a (some k) (alphaPath he u v z) t y⟫ := by
    have h2 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn (some k) hβn hα) t) y
    have h3 : (fun t y => ⟪betaPath he u v z t y * imQ (direction he u y),
        alphaPath he u v z t y⟫) = fun _ _ => 0 := funext fun t => funext fun y =>
      inner_betaPart_mul_imQ_alphaPart (hv1 y) (hn y) _ _
    rw [h3, pathDeriv_const, covariantPath_mul_direction hdir hn (some k) hβ] at h2
    linarith
  have h2 : covariantPath he u a (some k) (fun t => (z t).2) t y =
      covariantPath he u a (some k) (alphaPath he u v z) t y +
        covariantPath he u a (some k) (betaPath he u v z) t y := by
    rw [← congrFun (congrFun (covariantPath_add (a := a) (some k) hα hβ) t) y]
    exact congrArg (fun f => covariantPath he u a (some k) f t y)
      (funext fun t => funext fun y => hadd t y)
  have h3 : phaseForm he u v z t y k - phaseDeriv he u a (fun t => (z t).2) (some k) t y =
      (cutInverse (‖alphaPath he u v z t y‖ ^ 2) - 1) *
        ⟪covariantPath he u a (some k) (alphaPath he u v z) t y * imQ (direction he u y),
          alphaPath he u v z t y⟫ + (⟪betaPath he u v z t y * imQ (direction he u y),
        covariantPath he u a (some k) (alphaPath he u v z) t y⟫ -
          ⟪covariantPath he u a (some k) (fun t => (z t).2) t y * imQ (direction he u y),
            betaPath he u v z t y⟫) := by
    have h4 : ⟪covariantPath he u a (some k) (fun t => (z t).2) t y * imQ (direction he u y),
        (z t).2 y⟫ = ⟪covariantPath he u a (some k) (alphaPath he u v z) t y *
          imQ (direction he u y), alphaPath he u v z t y⟫ -
            ⟪betaPath he u v z t y * imQ (direction he u y),
              covariantPath he u a (some k) (alphaPath he u v z) t y⟫ +
          ⟪covariantPath he u a (some k) (fun t => (z t).2) t y * imQ (direction he u y),
            betaPath he u v z t y⟫ := by
      rw [hadd t y, inner_add_right, h2, add_mul, inner_add_left, h1]
      ring
    rw [phaseForm, phaseDeriv, phaseDeriv, h4]
    ring
  have h4 (q : ℍ[ℝ]) : ‖q * imQ (direction he u y)‖ = ‖q‖ := by
    rw [norm_mul, norm_imQ (hn y), mul_one]
  have h5 := norm_covariantPath_le (he := he) (u := u) (a := a) (f := alphaPath he u v z)
    (some k) t y
  have h6 := norm_covariantPath_le (he := he) (u := u) (a := a) (f := fun t => (z t).2) (some k) t y
  have h7 := abs_real_inner_le_norm (covariantPath he u a (some k) (alphaPath he u v z) t y *
    imQ (direction he u y)) (alphaPath he u v z t y)
  have h8 := abs_real_inner_le_norm (betaPath he u v z t y * imQ (direction he u y))
    (covariantPath he u a (some k) (alphaPath he u v z) t y)
  have h9 := abs_real_inner_le_norm (covariantPath he u a (some k) (fun t => (z t).2) t y *
    imQ (direction he u y)) (betaPath he u v z t y)
  rw [h4] at h7 h8 h9
  have h10 := abs_cutInverse_sq_sub_one_mul_le (norm_nonneg (alphaPath he u v z t y))
  rw [h3]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans ?_))
  · rw [abs_mul]
    calc _ ≤ |cutInverse (‖alphaPath he u v z t y‖ ^ 2) - 1| *
          (gradientNorm he u a (alphaPath he u v z) t y * ‖alphaPath he u v z t y‖) :=
        mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)))
          (abs_nonneg _)
      _ = |cutInverse (‖alphaPath he u v z t y‖ ^ 2) - 1| * ‖alphaPath he u v z t y‖ *
          gradientNorm he u a (alphaPath he u v z) t y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h10 (gradientNorm_nonneg t y)
  · rw [mul_add]
    refine add_le_add (h8.trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))) (h9.trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h6 (norm_nonneg _)

/-- The terms of lower order of the phase. -/
private theorem phase_le {a g β P κ r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hP : 0 ≤ P)
    (hκ : 0 ≤ κ) (hβ : r * β ^ 2 ≤ 2 * κ) :
    72 * a * (g + 2 * P) + 12 * β * (g + P) ≤
      (84 * (1 + P) * (1 + κ)) / √r * (g ^ 2 + r * a + 1) := by
  have hx : 0 < √r := Real.sqrt_pos.2 hr
  have hx2 : √r ^ 2 = r := Real.sq_sqrt hr.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hx]
  have h1 : r * a ^ 2 ≤ r * a := mul_le_mul_of_nonneg_left (by nlinarith) hr.le
  have h2 : 2 * (a * g * √r) ≤ r * a + g ^ 2 := by nlinarith [sq_nonneg (a * √r - g)]
  have h3 : 2 * (a * √r) ≤ r * a + 1 := by nlinarith [sq_nonneg (a * √r - 1)]
  have h4 : 2 * (β * g * √r) ≤ 2 * κ + g ^ 2 := by nlinarith [sq_nonneg (β * √r - g)]
  have h5 : 2 * (β * √r) ≤ 2 * κ + 1 := by nlinarith [sq_nonneg (β * √r - 1)]
  have h6 := mul_le_mul_of_nonneg_left h3 hP
  have h7 := mul_le_mul_of_nonneg_left h5 hP
  have h8 : 0 ≤ r * a := by positivity
  have h9 : 0 ≤ P * g ^ 2 := by positivity
  have h10 : 0 ≤ P * (r * a) := by positivity
  have h11 : 0 ≤ κ * g ^ 2 := by positivity
  have h12 : 0 ≤ κ * (r * a) := by positivity
  have h13 : 0 ≤ P * κ * g ^ 2 := by positivity
  have h14 : 0 ≤ P * κ * (r * a) := by positivity
  have h15 : 0 ≤ P * κ := by positivity
  nlinarith

/-- The vector of a spinor changes slowly if the spinor does. -/
theorem abs_deriv_spinorVector_le (hz : MonopoleFloer.IsSmoothFamily z) {t : ℝ} {y : Y}
    (hn : direction he u y ⬝ᵥ direction he u y = 1) (k : Fin 3) :
    |deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t| ≤
      2 * (‖(z t).2 y‖ * ‖deriv (fun s => (z s).2 y) t‖) := by
  have h1 := (IsSmoothFunctionFamily.differentiableAt (u := fun t => (z t).2) hz.2 y t).hasDerivAt
  have h2 := ((h1.const_mul (imQ (Pi.single k 1))).inner ℝ
    (h1.mul_const (imQ (direction he u y)))).deriv
  have hk : ‖imQ (Pi.single k 1 : Fin 3 → ℝ)‖ = 1 := norm_imQ (by simp)
  have h3 (p q : ℍ[ℝ]) : |⟪imQ (Pi.single k 1) * p, q * imQ (direction he u y)⟫| ≤ ‖p‖ * ‖q‖ := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_mul, norm_mul, hk, norm_imQ hn, one_mul, mul_one]
  refine (congrArg abs h2).trans_le ((abs_add_le _ _).trans
    ((add_le_add (h3 _ _) (h3 _ _)).trans_eq ?_))
  ring

/-- The terms of lower order of the vector of the spinor. -/
private theorem vector_le {a g β A W κ r : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hA : A ≤ 2)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 2) (hW : 0 ≤ W) (hκ : 0 ≤ κ) (hβ : r * β ^ 2 ≤ 2 * κ) :
    3 * W * (a + β ^ 2 + 2 * (A * β)) ≤ 27 * W * (1 + κ) / √r * (g ^ 2 + r * a + 1) := by
  have hx : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have hx2 : √r ^ 2 = r := Real.sq_sqrt (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have h1 : β ^ 2 + 2 * (A * β) ≤ 6 * β := by nlinarith
  have h2 : a * √r ≤ r * a := by nlinarith [mul_nonneg ha (by linarith : 0 ≤ √r)]
  have h3 : 2 * (β * √r) ≤ 2 * κ + 1 := by nlinarith [sq_nonneg (β * √r - 1)]
  have h4 : (a + β ^ 2 + 2 * (A * β)) * √r ≤ 9 * ((1 + κ) * (g ^ 2 + r * a + 1)) := by
    have h5 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ √r)
    have h6 : 0 ≤ r * a := by positivity
    have h7 : 0 ≤ κ * (g ^ 2 + r * a) := by positivity
    linarith [sq_nonneg g]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 3 * W)
  linarith

include hdir hn hv hv1 in
/-- The phase of the part `α` along the unit field at a point. -/
private theorem abs_phase_le {r P W κ : ℝ} (hr : 1 ≤ r) (hP : 0 ≤ P) (hW : 0 ≤ W) (hκ : 0 ≤ κ)
    {t : ℝ} {y : Y} (hz : MonopoleFloer.IsSmoothFamily z) (hzt : IsPathAt he u v b r z t y)
    (hφ : ‖(z t).2 y‖ ^ 2 ≤ 2) (hβ : r * ‖betaPath he u v z t y‖ ^ 2 ≤ 2 * κ)
    (hg : gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ≤
      gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y + 2 * P)
    (hw : ∀ k, |frameCurl he (fun i y => v y i) k y| ≤ W) :
    |2 * ∑ k, phaseForm he u v z t y k * v y k +
      (∑ k, v y k * frameCurl he (fun i y => spinorVector (direction he u y) ((z t).2 y) i) k y -
        ∑ k, spinorVector (direction he u y) ((z t).2 y) k * frameCurl he (fun i y => v y i) k y) +
          ∑ k, v y k * frameCurl he (fun i y => v y i) k y| ≤
      (84 * (1 + P) * (1 + κ) + 27 * W * (1 + κ)) / √r *
        (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
          r * |1 - ‖alphaPath he u v z t y‖ ^ 2| + 1) +
        12 * ‖deriv (fun s => (z s).2 y) t‖ := by
  have h1 := abs_phaseForm_sub_le (he := he) hdir hn hv hv1 hz t y
  have h2 := (spinorVector_system hdir hn hzt).2
  have h3 : ‖(z t).2 y‖ ^ 2 = ‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2 :=
    norm_sq_eq (hv1 y) (hn y)
  have h4 := abs_spinorVector_sub_le (hv1 y) (hn y) ((z t).2 y)
  have h5 := abs_deriv_spinorVector_le hz (t := t) (hn y)
  simp only [h2]
  change ∀ k, |_ - (‖alphaPath he u v z t y‖ ^ 2 - ‖betaPath he u v z t y‖ ^ 2) * v y k| ≤
    2 * (‖alphaPath he u v z t y‖ * ‖betaPath he u v z t y‖) at h4
  have hA0 := norm_nonneg (alphaPath he u v z t y)
  have hβ0 := norm_nonneg (betaPath he u v z t y)
  have hD0 := norm_nonneg (deriv (fun s => (z s).2 y) t)
  generalize ‖alphaPath he u v z t y‖ = A at *
  generalize ‖betaPath he u v z t y‖ = β at *
  generalize ‖deriv (fun s => (z s).2 y) t‖ = D at *
  generalize gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y = g at *
  generalize gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y = g' at *
  generalize phaseForm he u v z t y = θ at *
  generalize spinorVector (direction he u y) ((z t).2 y) = S at *
  have i1 : ‖(z t).2 y‖ ≤ 2 := abs_le_of_sq_le_sq' (by linarith) zero_le_two |>.2
  have i2 : |1 - A ^ 2| ≤ 1 := abs_le.2 ⟨by linarith [sq_nonneg β], by linarith [sq_nonneg A]⟩
  have i3 : A ≤ 2 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg β]) zero_le_two |>.2
  have i4 : β ≤ 2 := abs_le_of_sq_le_sq' (by linarith [sq_nonneg A]) zero_le_two |>.2
  have i5 := phase_le (a := |1 - A ^ 2|) (g := g) (β := β) (P := P) (by linarith : 0 < r)
    (abs_nonneg _) i2 hP hκ hβ
  have i6 := vector_le (g := g) hr (abs_nonneg (1 - A ^ 2)) i3 hβ0 i4 hW hκ hβ
  have i7 (k : Fin 3) : |θ k - phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k)
      t y| ≤ 12 * |1 - A ^ 2| * (g + 2 * P) + β * (g + 2 * P + g) :=
    (h1 k).trans (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add hg le_rfl) hβ0))
  have i8 (k : Fin 3) : |S k - v y k| ≤ |1 - A ^ 2| + β ^ 2 + 2 * (A * β) := by
    have h6 : |(A ^ 2 - β ^ 2 - 1) * v y k| ≤ |1 - A ^ 2| + β ^ 2 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (abs_apply_le_one (hv1 y) k)).trans ?_
      rw [abs_sub_comm, show 1 - (A ^ 2 - β ^ 2) = 1 - A ^ 2 + β ^ 2 by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg β)])
    rw [show S k - v y k = S k - (A ^ 2 - β ^ 2) * v y k + (A ^ 2 - β ^ 2 - 1) * v y k by ring]
    linarith [abs_add_le (S k - (A ^ 2 - β ^ 2) * v y k) ((A ^ 2 - β ^ 2 - 1) * v y k), h4 k]
  have i9 (k : Fin 3) := (h5 k).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right i1 hD0) zero_le_two)
  generalize phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) = ψ at *
  have i10 (k : Fin 3) : |v y k * (2 * (θ k - ψ (some k) t y) +
      deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t) -
        (S k - v y k) * frameCurl he (fun i y => v y i) k y| ≤
      2 * (12 * |1 - A ^ 2| * (g + 2 * P) + β * (g + 2 * P + g)) + 2 * (2 * D) +
        (|1 - A ^ 2| + β ^ 2 + 2 * (A * β)) * W := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]
      refine (mul_le_of_le_one_right (abs_nonneg _) (abs_apply_le_one (hv1 y) k)).trans
        ((abs_add_le _ _).trans (add_le_add ?_ (i9 k)))
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (i7 k) zero_le_two
    · rw [abs_mul]
      exact mul_le_mul (i8 k) (hw k) (abs_nonneg _) (by positivity)
  have i11 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => i10 k)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at i11
  refine (congrArg abs ?_).trans_le (i11.trans ?_)
  · simp only [Fin.sum_univ_three]
    ring
  · rw [add_div, add_mul]
    linarith

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

include hdir hv in
/-- The integral of the phase of the part `α` along the unit field. -/
private theorem exists_slabIntegral_eq (hz : MonopoleFloer.IsSmoothFamily z) :
    ∃ F : C(ℝ × Y, ℝ), (∀ t y, F (t, y) = 2 * ∑ k, phaseForm he u v z t y k * v y k +
      (∑ k, v y k * frameCurl he (fun i y => spinorVector (direction he u y) ((z t).2 y) i) k y -
        ∑ k, spinorVector (direction he u y) ((z t).2 y) k * frameCurl he (fun i y => v y i) k y) +
          ∑ k, v y k * frameCurl he (fun i y => v y i) k y) ∧
      ∀ s, slabIntegral he univ s (s + 1) F =
        2 * (∫ t in s..(s + 1), ∫ y, phaseForm he u v z t y ⬝ᵥ v y ∂frameVolume e) +
          ∫ y, ∑ k, v y k * frameCurl he (fun i y => v y i) k y ∂frameVolume e := by
  have hθ := isSmoothFunctionFamily_phaseForm (he := he) (u := u) hdir hv hz
  have hS : IsSmoothFunctionFamily fun t y => spinorVector (direction he u y) ((z t).2 y) :=
    contMDiff_pi_space.2 fun k =>
      isSmoothFunctionFamily_spinorVector (f := fun t => (z t).2) hdir hz.2 k
  have hw : IsSmoothFunctionFamily fun (_ : ℝ) y k => frameCurl he (fun i y => v y i) k y :=
    isSmoothFunctionFamily_frameCurl (isSmoothFunctionFamily_const hv)
  have hvk (k : Fin 3) : Continuous fun p : ℝ × Y => v p.2 k :=
    (continuous_apply k).comp (hv.continuous.comp continuous_snd)
  let FG : C(ℝ × Y, ℝ) := ⟨fun p => phaseForm he u v z p.1 p.2 ⬝ᵥ v p.2,
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hθ.continuous).mul (hvk k)⟩
  let FC : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, v p.2 k * frameCurl he
      (fun i y => spinorVector (direction he u y) ((z p.1).2 y) i) k p.2,
    continuous_finsetSum _ fun k _ => (hvk k).mul
      ((continuous_apply k).comp (isSmoothFunctionFamily_frameCurl hS).continuous)⟩
  let FV : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, spinorVector (direction he u p.2) ((z p.1).2 p.2) k *
      frameCurl he (fun i y => v y i) k p.2,
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hS.continuous).mul
      ((continuous_apply k).comp hw.continuous)⟩
  let Fv : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, v p.2 k * frameCurl he (fun i y => v y i) k p.2,
    continuous_finsetSum _ fun k _ => (hvk k).mul ((continuous_apply k).comp hw.continuous)⟩
  refine ⟨(2 : ℝ) • FG + (FC - FV) + Fv, fun t y => rfl, fun s => ?_⟩
  have h1 : slabIntegral he univ s (s + 1) FC = slabIntegral he univ s (s + 1) FV := by
    rw [slabIntegral_univ, slabIntegral_univ]
    exact congrArg (fun f => ∫ t in s..(s + 1), f t) (funext fun t =>
      FrameHodge.integral_sum_mul_frameCurl_comm he (a := v)
        (b := fun y => spinorVector (direction he u y) ((z t).2 y)) hv (hS.contMDiff t))
  have h2 : slabIntegral he univ s (s + 1) Fv =
      ∫ y, ∑ k, v y k * frameCurl he (fun i y => v y i) k y ∂frameVolume e := by
    rw [slabIntegral_univ]
    change ∫ _ in s..(s + 1), ∫ y, ∑ k, v y k * frameCurl he (fun i y => v y i) k y
      ∂frameVolume e = _
    simp
  rw [map_add, map_add, map_smul, map_sub, h1, h2, sub_self, add_zero, slabIntegral_univ FG]
  rfl

include hdir hn hv hv1 hb in
/-- **The phase of the part** `α` along the unit field, in the mean. -/
theorem exists_abs_integral_phaseForm_add_le : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ s,
      |2 * (∫ t in s..(s + 1), ∫ y, phaseForm he u v z t y ⬝ᵥ v y ∂frameVolume e) +
          ∫ y, ∑ k, v y k * frameCurl he (fun i y => v y i) k y ∂frameVolume e| ≤
        C / √r * (C + ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2)
          ∂frameVolume e) +
        C * ∫ t in s..(s + 1), ∫ y, ‖deriv (fun s => (z s).2 y) t‖ ∂frameVolume e := by
  obtain ⟨κ, hκ, h₁⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨κ', hκ', h₂⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  obtain ⟨C, hC, h₃⟩ := exists_integral_gradientNorm_sq_add_le (he := he) hdir hn hv hv1 hb
  obtain ⟨P, hP, h₄⟩ := exists_gradientNorm_parts_le (W := ℝ) (he := fun _ => he) (u := fun _ => u)
    (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1)
  obtain ⟨W, hW, h₅⟩ := exists_norm_le_of_continuous fun k : Fin 3 => (continuous_apply k).comp
    ((isSmoothFunctionFamily_frameCurl (he := he) (isSmoothFunctionFamily_const hv)).contMDiff
      0).continuous
  set K := 84 * (1 + P) * (1 + κ') + 27 * W * (1 + κ')
  have hK : 0 ≤ K := by positivity
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨1 + κ + κ' + C + V + 12 + K * (1 + C), by positivity, fun r hr z B hz hB s => ?_⟩
  have hKC : 0 ≤ K * (1 + C) := by positivity
  have hr0 : 0 < r := by linarith
  obtain ⟨F, hF, hF'⟩ := exists_slabIntegral_eq (he := he) hdir hv hz.smooth
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz.smooth
  have h6 := h₃ r (by linarith) z B hz hB s
  set m := ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∂frameVolume e
  let D : C(ℝ × Y, ℝ) := ⟨fun p => ‖deriv (fun s => (z s).2 p.2) p.1‖, hφ.deriv.continuous.norm⟩
  let G : C(ℝ × Y, ℝ) := ⟨fun p => gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^
      2 + r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|,
    (isSmoothFunctionFamily_gradientNorm_sq (a := fun t => (z t).1) (f := fun t => (z t).2) hdir
      hz.smooth.1 hz.smooth.2).continuous.add (continuous_const.mul
        (continuous_const.sub (hα.continuous.norm.pow 2)).abs)⟩
  have h12 : |slabIntegral he univ s (s + 1) F| ≤
      slabIntegral he univ s (s + 1) ((K / √r) • (G + 1) + (12 : ℝ) • D) := by
    refine abs_slabIntegral_le MeasurableSet.univ (by linarith) fun t _ y _ => ?_
    have h13 := h₁ r hr0 z B hz hB t y
    have h14 : κ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    have h15 : κ' / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    rw [hF]
    refine abs_phase_le hdir hn hv hv1 (by linarith) hP hW hκ'.le hz.smooth (hz.isPathAt t y)
      (by linarith) ((h₂ r (by linarith) z B hz hB t y).trans ?_)
      ((h₄ 0 rfl z hz.smooth t y).1.trans ?_) fun k => h₅ k y
    · rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖alphaPath he u v z t y‖]) hκ'.le
    · rw [mul_comm 2]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (abs_le_of_sq_le_sq' (by linarith) zero_le_two |>.2) hP)
  rw [hF', map_add, map_smul, map_add, slabIntegral_one, map_smul, slabIntegral_univ G,
    slabIntegral_univ D, add_sub_cancel_left, one_mul] at h12
  have hm : 0 ≤ C + m := nonneg_of_mul_nonneg_right ((intervalIntegral.integral_nonneg
    (by linarith) fun t _ => integral_nonneg fun y => add_nonneg (sq_nonneg _)
      (mul_nonneg hr0.le (abs_nonneg _))).trans h6) hC
  refine h12.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right (by linarith)
    (intervalIntegral.integral_nonneg (by linarith) fun t _ => integral_nonneg fun y =>
      norm_nonneg (deriv (fun s => (z s).2 y) t))))
  rw [smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg r)
  calc _ ≤ K * (C * (C + m) + V) := mul_le_mul_of_nonneg_left (add_le_add_left h6 V) hK
    _ ≤ K * (1 + C) * (C + m + V) := by
      have h7 := mul_nonneg hK hm
      have h8 := mul_nonneg hK (mul_nonneg hC.le hV)
      linarith
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

include hdir hn hb in
/-- **The energy of the zeros** is minus the integral of the connection along the field, up to a
constant. -/
theorem exists_abs_slabEnergy_add_sub_le (hα : IsReebFrame o he α v) : ∃ c C : ℝ, 0 < C ∧
    ∀ r, C ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ τ,
    IsWindingForm he u v z τ → ∀ s,
      |slabEnergy e α τ s + (4 * Real.pi)⁻¹ *
          (∫ t in s..(s + 1), ∫ y, (z t).1 y ⬝ᵥ v y ∂frameVolume e) - c| ≤
        C / √r * (C + ∫ t in (s - 1)..(s + 2), ∫ y, r * (1 - ‖alphaPath he u v z t y‖ ^ 2)
          ∂frameVolume e) +
        C * ∫ t in s..(s + 1), ∫ y, ‖deriv (fun s => (z s).2 y) t‖ ∂frameVolume e := by
  have hv := hα.contMDiff
  set l : Y → Fin 3 → ℝ := fun y k => α y fun _ => e k y
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l := contMDiff_pi_space.2 hα.contMDiff_apply
  obtain ⟨c, h₀⟩ := exists_slabEnergy_eq (he := he) (u := u) hdir hn hα
  obtain ⟨C, hC, h₁⟩ := exists_abs_integral_phaseForm_add_le (he := he) hdir hn hv
    hα.dotProduct_self hb
  refine ⟨(4 * Real.pi)⁻¹ * (c - (∫ y, l y ⬝ᵥ MonopoleFloer.starCurvature he u 0 y ∂frameVolume e) -
    ∫ y, ∑ k, v y k * frameCurl he (fun i y => v y i) k y ∂frameVolume e), C, hC,
    fun r hr z B hz hB τ hτ s => ?_⟩
  refine le_trans ?_ (h₁ r hr z B hz hB s)
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : Y → Fin 3 → ℝ) := contMDiff_const
  have hlk (k : Fin 3) : Continuous fun p : ℝ × Y => l p.2 k :=
    (continuous_apply k).comp (hl.continuous.comp continuous_snd)
  let FS : C(ℝ × Y, ℝ) := ⟨fun p => l p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2,
    continuous_finsetSum _ fun k _ => (hlk k).mul
      (isSmoothFunctionFamily_starCurvature hdir ha k).continuous⟩
  let F0 : C(ℝ × Y, ℝ) := ⟨fun p => l p.2 ⬝ᵥ MonopoleFloer.starCurvature he u 0 p.2,
    continuous_finsetSum _ fun k _ => (hlk k).mul
      (isSmoothFunctionFamily_starCurvature hdir (isSmoothFunctionFamily_const h0) k).continuous⟩
  let FA : C(ℝ × Y, ℝ) := ⟨fun p => (z p.1).1 p.2 ⬝ᵥ v p.2,
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp ha.continuous).mul
      ((continuous_apply k).comp (hv.continuous.comp continuous_snd))⟩
  have h2 : slabIntegral he univ s (s + 1) (FS - F0) = slabIntegral he univ s (s + 1) FA := by
    rw [slabIntegral_univ, slabIntegral_univ]
    refine congrArg (fun f : ℝ → ℝ => ∫ t in s..(s + 1), f t) (funext fun t => ?_)
    have h3 := integral_dotProduct_starCurvature_sub (he := he) (u := u) hl
      (fun y k => hα.frameCurl_eq k y) (ha.contMDiff t) h0
    simp only [dotProduct_sub, sub_zero] at h3
    exact h3
  have h3 : slabIntegral he univ s (s + 1) F0 =
      ∫ y, l y ⬝ᵥ MonopoleFloer.starCurvature he u 0 y ∂frameVolume e := by
    rw [slabIntegral_univ]
    change ∫ _ in s..(s + 1), ∫ y, l y ⬝ᵥ MonopoleFloer.starCurvature he u 0 y
      ∂frameVolume e = _
    simp
  rw [map_sub, h3, slabIntegral_univ FS, slabIntegral_univ FA] at h2
  have h4 : |(4 * Real.pi)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  refine le_of_eq_of_le (congrArg abs ?_) ((abs_mul _ _).trans_le
    (mul_le_of_le_one_left (abs_nonneg _) h4))
  change _ = ∫ t in s..(s + 1), ∫ y, (z t).1 y ⬝ᵥ v y ∂frameVolume e at h2
  change (∫ t in s..(s + 1), ∫ y, l y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y
    ∂frameVolume e) - _ = _ at h2
  rw [h₀ z hz.smooth τ hτ s, ← h2]
  ring

end SeibergWitten.LargeField
