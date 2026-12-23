/-
Sections of a line bundle that are moved by small motions.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.UnitSection
import Canon.Lemmas.SeibergWitten.VortexSurface.LinearDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.MetricDefect
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallMotion

/-!
# Moved sections

Let `x` be a section of a line bundle on a closed three-manifold `Y`, whose derivative is nearly
complex linear at the zeros. Maps `φ t` near the identity move `x` to a section on `ℝ × Y`, whose
zeros are transverse, with a derivative that preserves the orientation.

## Main results

* `SeibergWitten.VortexSurface.pathDeriv_static`: derivatives of functions on `Y`.
* `SeibergWitten.VortexSurface.exists_movedSection`: **the moved section**.
-/

open MonopoleFloer Set SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

variable {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

include hv hn

/-- The projection to the line bundle does not enlarge spinors. -/
private theorem norm_alphaCLM_le (a : ℍ[ℝ]) : ‖alphaCLM v n a‖ ≤ ‖a‖ := by
  have h := norm_sub_le a (imQ v * a * imQ n)
  rw [norm_mul, norm_mul, norm_imQ hv, norm_imQ hn, one_mul, mul_one] at h
  rw [alphaCLM_apply, alphaPart, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

variable {m : ℝ} (hm : 0 < m) (hD : ∃ h, ‖h‖ ≤ 1 ∧ 9 / 10 * m ≤ ‖D h‖)
  (hP : ∀ h, ‖D h - alphaCLM v n (D h)‖ ≤ m / 100 * ‖h‖)
  (hQ : ∀ h, ‖D (imQ v * h) + imQ v * D h‖ ≤ 3 / 20 * m * ‖h‖) {w : ℍ[ℝ]}
  (hw : imQ v * w = w * imQ n)

include hm hD hP hQ hw

/-- The transpose of a nearly complex linear map to the line bundle. -/
private theorem le_norm_adjoint : 7 / 10 * m * ‖w‖ ≤ ‖D.adjoint w‖ := by
  obtain ⟨h, hh, hDh⟩ := hD
  set a := alphaCLM v n (D h)
  set r := D h - a with hr
  set q := D (imQ v * h) + imQ v * D h with hq
  have hr1 : ‖r‖ ≤ m / 100 := (hP h).trans (mul_le_of_le_one_right (by positivity) hh)
  have hq1 : ‖q‖ ≤ 3 / 20 * m := (hQ h).trans (mul_le_of_le_one_right (by positivity) hh)
  have ha1 : 89 / 100 * m ≤ ‖a‖ := by
    linarith [norm_sub_norm_le (D h) a]
  have ha0 : 0 < ‖a‖ := lt_of_lt_of_le (by positivity) ha1
  have ha : imQ v * a = a * imQ n := imQ_mul_alphaCLM hv hn _
  -- coordinates of `w`
  obtain ⟨s, hs⟩ : ∃ s, s = ‖a‖⁻¹ • a := ⟨_, rfl⟩
  have hs1 : ‖s‖ = 1 := by simp [hs, norm_smul, ha0.ne']
  have hsv : imQ v * s = s * imQ n := by rw [hs, mul_smul_comm, ha, smul_mul_assoc]
  have hvs : ‖imQ v * s‖ = 1 := by rw [norm_mul, norm_imQ hv, hs1, one_mul]
  have h1 : w = ⟪s, w⟫ • s + ⟪imQ v * s, w⟫ • (imQ v * s) := eq_inner_smul_add hn hsv hw hs1
  have hα : |⟪s, w⟫| ≤ ‖w‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [hs1, one_mul])
  have hβ : |⟪imQ v * s, w⟫| ≤ ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [hvs, one_mul])
  have h2 : ⟪w, w⟫ = ⟪s, w⟫ ^ 2 + ⟪imQ v * s, w⟫ ^ 2 := (congrArg (⟪·, w⟫) h1).trans (by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, sq, sq])
  generalize ⟪s, w⟫ = α at h1 h2 hα
  generalize ⟪imQ v * s, w⟫ = β at h1 h2 hβ
  have h3 : ‖α • h - β • (imQ v * h)‖ ≤ ‖w‖ := by
    have h4 : ⟪h, imQ v * h⟫ = 0 := by
      linarith [inner_imQ_mul v h h, real_inner_comm h (imQ v * h)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, h4, norm_smul, norm_smul, norm_mul, norm_imQ hv,
      ← real_inner_self_eq_norm_sq w, h2]
    simp only [mul_zero, sub_zero, one_mul, mul_pow, Real.norm_eq_abs, sq_abs, ← add_mul]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hh)
  have h4 : D (α • h - β • (imQ v * h)) = ‖a‖ • w + (α • r + β • (imQ v * r) - β • q) := by
    have h5 : ‖a‖ • w = α • a + β • (imQ v * a) := by
      rw [h1, hs, mul_smul_comm, smul_add, smul_comm α, smul_comm β, smul_inv_smul₀ ha0.ne',
        smul_inv_smul₀ ha0.ne']
    rw [h5, map_sub, map_smul, map_smul, hr, hq, mul_sub]
    module
  have h5 : ‖α • r + β • (imQ v * r) - β • q‖ ≤ 17 / 100 * m * ‖w‖ := by
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, norm_mul, norm_imQ hv, one_mul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h6 := mul_le_mul hα hr1 (norm_nonneg _) (norm_nonneg _)
    have h7 := mul_le_mul hβ hr1 (norm_nonneg _) (norm_nonneg _)
    have h8 := mul_le_mul hβ hq1 (norm_nonneg _) (norm_nonneg _)
    linarith
  have h6 := ContinuousLinearMap.adjoint_inner_left D (α • h - β • (imQ v * h)) w
  rw [h4, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h6
  have h7 := (real_inner_le_norm (D.adjoint w) _).trans
    (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have h8 := (abs_le.1 ((abs_real_inner_le_norm w _).trans
    (mul_le_mul_of_nonneg_left h5 (norm_nonneg w)))).1
  rcases (norm_nonneg w).eq_or_lt with h9 | h9
  · rw [← h9, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h9
    have h10 := mul_le_mul_of_nonneg_right ha1 (sq_nonneg ‖w‖)
    nlinarith [mul_pos hm (pow_pos h9 2)]

/-- Nearly complex linear maps to the line bundle preserve the orientation. -/
private theorem le_neg_inner :
    m ^ 2 / 4 * ‖w‖ ^ 2 ≤ -⟪imQ v * w, D (imQ v * D.adjoint w)⟫ := by
  have h1 := le_norm_adjoint hv hn hm hD hP hQ hw
  set b := D.adjoint w with hb
  have h2 : D (imQ v * b) = (D (imQ v * b) + imQ v * D b) - imQ v * D b := by abel
  have h3 : ⟪imQ v * w, imQ v * D b⟫ = ‖b‖ ^ 2 := by
    rw [inner_imQ_mul, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul,
      inner_neg_right, neg_neg, ← ContinuousLinearMap.adjoint_inner_left, ← hb,
      real_inner_self_eq_norm_sq]
  have h4 := (real_inner_le_norm (imQ v * w) _).trans
    (mul_le_mul_of_nonneg_left (hQ b) (norm_nonneg (imQ v * w)))
  rw [norm_mul, norm_imQ hv, one_mul] at h4
  rw [h2, inner_sub_right, h3]
  have h5 := mul_le_mul_of_nonneg_right h1 (norm_nonneg b)
  have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hm.le (norm_nonneg w))
  nlinarith

end Algebra

/-- The projections to nearby line bundles. -/
private theorem norm_alphaCLM_sub_le {v n v' n' : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hv' : v' ⬝ᵥ v' = 1) (h : ‖imQ (v - v')‖ ≤ 1 / 100) (h' : ‖imQ (n - n')‖ ≤ 1 / 100)
    (a : ℍ[ℝ]) : ‖alphaCLM v n a - alphaCLM v' n' a‖ ≤ 1 / 100 * ‖a‖ := by
  have h1 (a b : Fin 3 → ℝ) : imQ (a - b) = imQ a - imQ b := map_sub imQCLM a b
  rw [h1] at h h'
  rw [alphaCLM_apply, alphaCLM_apply]
  refine (MovingPath.norm_alphaPart_sub_alphaPart_le hn hv' a).trans ?_
  gcongr
  linarith

/-- Small changes of a nearly complex linear map `M` of the line `v₀ w = w n₀` to maps of the line
`v w = w n`. -/
private theorem le_of_near {v n v₀ n₀ : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hv₀ : v₀ ⬝ᵥ v₀ = 1) (hvv : ‖imQ (v - v₀)‖ ≤ 1 / 100) (hnn : ‖imQ (n - n₀)‖ ≤ 1 / 100)
    {M D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hm : 0 < ‖M‖)
    (hMv : ∀ h, ‖M (imQ v₀ * h) + imQ v₀ * M h‖ ≤ ‖M‖ / 50 * ‖h‖)
    (hMP : ∀ h, ‖M h - alphaCLM v₀ n₀ (M h)‖ ≤ ‖M‖ / 100 * ‖h‖)
    (hD : ∀ a, ∃ E a' : ℍ[ℝ], ‖E‖ ≤ ‖M‖ / 200 * ‖a‖ ∧ ‖a' - a‖ ≤ 1 / 100 * ‖a‖ ∧
      D a = E + alphaCLM v n (M a')) {w : ℍ[ℝ]} (hw : imQ v * w = w * imQ n) :
    7 / 10 * ‖M‖ * ‖w‖ ≤ ‖D.adjoint w‖ ∧
      ‖M‖ ^ 2 / 4 * ‖w‖ ^ 2 ≤ -⟪imQ v * w, D (imQ v * D.adjoint w)⟫ := by
  have hDM (a : ℍ[ℝ]) : ‖D a - M a‖ ≤ 4 / 100 * ‖M‖ * ‖a‖ := by
    obtain ⟨E, a', h5, h6, h7⟩ := hD a
    have h8 : D a - M a = E + alphaCLM v n (M (a' - a)) +
        (alphaCLM v n (M a) - alphaCLM v₀ n₀ (M a)) - (M a - alphaCLM v₀ n₀ (M a)) := by
      rw [h7, map_sub, map_sub]
      abel
    have h9 := (norm_alphaCLM_le hv hn (M (a' - a))).trans (M.le_opNorm_of_le h6)
    have h10 := (norm_alphaCLM_sub_le hn hv₀ hvv hnn (M a)).trans
      (mul_le_mul_of_nonneg_left (M.le_opNorm a) (by norm_num))
    rw [h8]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add₃_le (a := E) (b := alphaCLM v n (M (a' - a)))
      (c := alphaCLM v n (M a) - alphaCLM v₀ n₀ (M a)), hMP a, mul_nonneg hm.le (norm_nonneg a)]
  have hD1 : ∃ a, ‖a‖ ≤ 1 ∧ 9 / 10 * ‖M‖ ≤ ‖D a‖ := by
    obtain ⟨a, ha, ha'⟩ := M.exists_lt_apply_of_lt_opNorm (r := 99 / 100 * ‖M‖) (by linarith)
    refine ⟨a, ha.le, ?_⟩
    linarith [norm_sub_norm_le (M a) (D a), norm_sub_rev (M a) (D a), hDM a,
      mul_le_of_le_one_right (a := 4 / 100 * ‖M‖) (by positivity) ha.le]
  have hDP (a : ℍ[ℝ]) : ‖D a - alphaCLM v n (D a)‖ ≤ ‖M‖ / 100 * ‖a‖ := by
    obtain ⟨E, a', h5, h6, h7⟩ := hD a
    have h8 := alphaCLM_eq_self hn (imQ_mul_alphaCLM hv hn (M a'))
    rw [h7, map_add, h8, add_sub_add_right_eq_sub]
    linarith [norm_sub_le E (alphaCLM v n E), norm_alphaCLM_le hv hn E]
  have hDQ (a : ℍ[ℝ]) : ‖D (imQ v * a) + imQ v * D a‖ ≤ 3 / 20 * ‖M‖ * ‖a‖ := by
    have h5 : imQ (v - v₀) = imQ v - imQ v₀ := map_sub imQCLM _ _
    have h6 : D (imQ v * a) + imQ v * D a =
        (D (imQ v * a) - M (imQ v * a)) + imQ v * (D a - M a) +
          (M (imQ (v - v₀) * a) + imQ (v - v₀) * M a) + (M (imQ v₀ * a) + imQ v₀ * M a) := by
      rw [h5, sub_mul, sub_mul, map_sub, mul_sub]
      abel
    have h7 := hDM (imQ v * a)
    have h8 : ‖imQ v * (D a - M a)‖ ≤ 4 / 100 * ‖M‖ * ‖a‖ := by
      rw [norm_mul, norm_imQ hv, one_mul]
      exact hDM a
    have h9 : ‖M (imQ (v - v₀) * a)‖ ≤ ‖M‖ * (1 / 100 * ‖a‖) :=
      M.le_opNorm_of_le ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right hvv (norm_nonneg a)))
    have h10 : ‖imQ (v - v₀) * M a‖ ≤ 1 / 100 * (‖M‖ * ‖a‖) :=
      (norm_mul _ _).trans_le (mul_le_mul hvv (M.le_opNorm a) (norm_nonneg _) (by norm_num))
    rw [norm_mul, norm_imQ hv, one_mul] at h7
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_add₃_le (a := D (imQ v * a) - M (imQ v * a)) (b := imQ v * (D a - M a))
      (c := M (imQ (v - v₀) * a) + imQ (v - v₀) * M a),
      norm_add_le (M (imQ (v - v₀) * a)) (imQ (v - v₀) * M a), hMv a,
      mul_nonneg hm.le (norm_nonneg a)]
  exact ⟨le_norm_adjoint hv hn hm hD1 hDP hDQ hw, le_neg_inner hv hn hm hD1 hDP hDQ hw⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Derivatives of functions on the three-manifold do not depend on the time. -/
theorem pathDeriv_static (x : Y → ℍ[ℝ]) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    pathDeriv e (fun _ => x) t y h = pathDeriv e (fun _ => x) 0 y h := by
  simp [pathDeriv]

/-- The chain rule for small motions. -/
private theorem exists_pathDeriv_eq {δ : ℝ} {φ : ℝ → Y → Y} (hφ : IsSmallMotion e δ φ)
    {x : Y → ℍ[ℝ]} (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    ∃ h' : ℍ[ℝ], ‖h' - h‖ ≤ δ * ‖h‖ ∧
      pathDeriv e (fun t y => x (φ t y)) t y h = pathDeriv e (fun _ => x) 0 (φ t y) h' := by
  obtain ⟨h', h1, h2⟩ := hφ.exists_mfderiv_apply t y h
  refine ⟨h', h1, ?_⟩
  have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun p : ℝ × Y => (p.1, φ p.1 p.2)) (t, y) :=
    (contMDiff_fst.prodMk hφ.contMDiff).mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => x p.2)
      (t, φ t y) := (hx.comp contMDiff_snd).mdifferentiableAt (by simp)
  obtain ⟨L, hL⟩ : ∃ L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ],
      HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => x p.2) (t, φ t y) L :=
    ⟨_, h4.hasMFDerivAt⟩
  have h5 := HasMFDerivAt.comp (t, y) hL h3.hasMFDerivAt
  rw [← pathDeriv_static x t]
  refine (pathDeriv_eq_mfderiv (e := e) (f := fun t y => x (φ t y)) h5 h).trans
    (.trans ?_ (pathDeriv_eq_mfderiv (e := e) (f := fun _ => x) hL h').symm)
  exact congrArg L h2

variable [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {v₀ : Y → Fin 3 → ℝ} {x : Y → ℍ[ℝ]}
  {K : Set Y} {φ : ℝ → Y → Y} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v₀) (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x)
  (hxv : ∀ y, imQ (v₀ y) * x y = x y * imQ (direction he u y)) (hK : IsClosed K)
  (h : ∀ y ∈ K, x y = 0 → (∃ h, pathDeriv e (fun _ => x) 0 y h ≠ 0) ∧ ∀ h, ∃ h', ‖h'‖ ≤ ‖h‖ ∧
    ‖defect e v₀ (fun _ => x) 0 y h‖ ≤ ‖pathDeriv e (fun _ => x) 0 y h'‖ / 100)

include hn hn1 hv₀ hx hxv hK h

/-- Near its zeros the derivative of the section is nearly complex linear. -/
private theorem exists_norm_defect_le :
    ∃ c > 0, ∀ y ∈ K, ‖x y‖ < c → ∃ D : ℍ[ℝ] →L[ℝ] ℍ[ℝ], c ≤ ‖D‖ ∧
      (∀ h, pathDeriv e (fun _ => x) 0 y h = D h) ∧
      (∀ h, ‖D (imQ (v₀ y) * h) + imQ (v₀ y) * D h‖ ≤ ‖D‖ / 50 * ‖h‖) ∧
      ∀ h, ‖D h - alphaCLM (v₀ y) (direction he u y) (D h)‖ ≤ ‖D‖ / 100 * ‖h‖ := by
  have hx' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => x p.2 :=
    hx.comp contMDiff_snd
  let M (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := derivMap e (fun _ => x) (0, y)
  have hM (y : Y) (a : ℍ[ℝ]) : pathDeriv e (fun _ => x) 0 y a = M y a :=
    (derivMap_apply _ (0, y) a).symm
  let V (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := .mul ℝ ℍ[ℝ] (imQ (v₀ y))
  let P (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := alphaCLM (v₀ y) (direction he u y)
  have hMc : Continuous M := (contMDiff_derivMap (he := he) hx').continuous.comp
    (continuous_const.prodMk continuous_id)
  have hVc : Continuous V :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp (imQCLM.continuous.comp hv₀.continuous)
  have hPc : Continuous P := by
    have h1 := (isSteady_alphaCLM he hn (v := fun _ => v₀) (.const he hv₀)).contMDiff.continuous
    have h2 := h1.comp (continuous_const.prodMk continuous_id : Continuous fun y => ((0 : ℝ), y))
    exact h2
  let Q (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := M y ∘L V y + V y ∘L M y
  let R (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := M y - P y ∘L M y
  have hQ (y : Y) (a : ℍ[ℝ]) : defect e v₀ (fun _ => x) 0 y a = Q y a := by
    rw [defect, hM, hM]
    rfl
  have hg : Continuous fun y =>
      max ‖x y‖ (min ‖M y‖ (min (‖M y‖ / 50 - ‖Q y‖) (‖M y‖ / 100 - ‖R y‖))) := by
    have h1 : Continuous Q := (hMc.clm_comp hVc).add (hVc.clm_comp hMc)
    have h2 : Continuous R := hMc.sub (hPc.clm_comp hMc)
    have h3 := continuous_norm (E := ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    exact hx.continuous.norm.max ((h3.comp hMc).min ((((h3.comp hMc).div_const 50).sub
      (h3.comp h1)).min (((h3.comp hMc).div_const 100).sub (h3.comp h2))))
  obtain ⟨c, hc, h1⟩ := hK.isCompact.exists_forall_le' (a := 0) hg.continuousOn fun y hy => by
    by_cases h0 : x y = 0
    · obtain ⟨⟨a, ha⟩, h1⟩ := h y hy h0
      have h2 : M y ≠ 0 := fun h2 => ha (by rw [hM, h2, zero_apply])
      replace h2 : 0 < ‖M y‖ := (norm_pos_iff (a := M y)).2 h2
      have h3 : ‖Q y‖ ≤ ‖M y‖ / 100 := (Q y).opNorm_le_bound (by positivity) fun a => by
        obtain ⟨a', h3, h4⟩ := h1 a
        rw [hQ, hM] at h4
        have h5 := (M y).le_opNorm a'
        have h6 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (M y))
        linarith
      have h4 : R y = 0 := by
        ext1 a
        have h4 := imQ_mul_pathDeriv (e := e) (v := fun _ => v₀) (σ := fun _ => x) (p := (0, y)) hn
          (hv₀.comp contMDiff_snd) (hx'.mdifferentiableAt (by simp)) (.of_forall fun q => hxv q.2)
            h0 a
        rw [hM] at h4
        exact sub_eq_zero.2 (alphaCLM_eq_self (hn1 y) h4).symm
      refine lt_max_of_lt_right (lt_min h2 (lt_min (by linarith) ?_))
      rw [h4, ContinuousLinearMap.opNorm_zero]
      linarith
    · exact lt_max_of_lt_left (norm_pos_iff.2 h0)
  refine ⟨c, hc, fun y hy hxy => ?_⟩
  obtain ⟨h2, h3, h4⟩ : c ≤ ‖M y‖ ∧ c ≤ ‖M y‖ / 50 - ‖Q y‖ ∧ c ≤ ‖M y‖ / 100 - ‖R y‖ := by
    simpa only [le_min_iff] using (le_max_iff.1 (h1 y hy)).resolve_left hxy.not_ge
  exact ⟨M y, h2, hM y, (Q y).le_of_opNorm_le (by linarith), (R y).le_of_opNorm_le (by linarith)⟩

/-- **The moved section**, if the derivative of `x` is nearly complex linear at the zeros in the
set `K`. -/
theorem exists_movedSection (hv₀1 : ∀ y, v₀ y ⬝ᵥ v₀ y = 1) (hv : IsSteady e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hφ : IsSmallMotion e (1 / 100) φ)
    (hφK : ∀ t, MapsTo (φ t) K K)
    (hφv : ∀ t y, ‖imQ (v t y - v₀ (φ t y))‖ ≤ 1 / 100 ∧
      ‖imQ (direction he u y - direction he u (φ t y))‖ ≤ 1 / 100) :
    ∃ σ : ℝ → Y → ℍ[ℝ], IsSteady e σ ∧
      (∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) ∧
      (∀ t y, σ t y = 0 ↔ x (φ t y) = 0) ∧ (∀ t y, v t y = v₀ y → φ t y = y → σ t y = x y) ∧
      (∀ t y, ‖x (φ t y)‖ ≤ 2 * ‖σ t y‖) ∧ ∃ c > 0, ∀ t, ∀ y ∈ K, ‖σ t y‖ < c → ∀ w : ℍ[ℝ],
        imQ (v t y) * w = w * imQ (direction he u y) → c * ‖w‖ ≤ ‖normalVector e σ t y w‖ ∧
          c * ‖w‖ ^ 2 ≤
            -⟪imQ (v t y) * w, pathDeriv e σ t y (imQ (v t y) * normalVector e σ t y w)⟫ := by
  set n := direction he u
  obtain ⟨c, hc, h1⟩ := exists_norm_defect_le (he := he) (u := u) hn hn1 hv₀ hx hxv hK h
  have hA : IsSteady e fun t y => alphaCLM (v t y) (n y) := isSteady_alphaCLM he hn hv
  have hξ : IsSteady e fun t y => x (φ t y) := hφ.isSteady x hx
  obtain ⟨C, hC0, hC⟩ := exists_norm_pathDeriv_le_of_forall hA.exists_norm_le
  set σ : ℝ → Y → ℍ[ℝ] := fun t y => alphaCLM (v t y) (n y) (x (φ t y)) with hσ
  -- the size of the section
  have h2 (t : ℝ) (y : Y) : ‖x (φ t y)‖ ≤ 2 * ‖σ t y‖ := by
    have h3 := norm_alphaCLM_sub_le (hn1 y) (hv₀1 (φ t y)) (hφv t y).1 (hφv t y).2 (x (φ t y))
    rw [alphaCLM_eq_self (hn1 _) (hxv _)] at h3
    linarith [norm_sub_norm_le (x (φ t y)) (σ t y), norm_sub_rev (x (φ t y)) (σ t y),
      norm_nonneg (x (φ t y))]
  refine ⟨σ, hA.apply he hξ, fun t y => imQ_mul_alphaCLM (hv1 t y) (hn1 y) _, fun t y =>
    ⟨fun h0 => ?_, fun h0 => by simp only [hσ, h0, map_zero]⟩, fun t y hvy hφy => ?_, h2,
    min (min (c / 2) (c / (400 * (C + 1)))) (min (c / 2) (c ^ 2 / 4)), by positivity,
    fun t y hy hσy w hw => ?_⟩
  · simpa [h0] using h2 t y
  · simp only [hσ, hvy, hφy]
    exact alphaCLM_eq_self (hn1 y) (hxv y)
  set z := φ t y with hz
  have h3 : ‖x z‖ < c := by
    linarith [hσy.trans_le ((min_le_left _ _).trans (min_le_left _ _)), h2 t y]
  have h4 : C * ‖x z‖ ≤ c / 200 := by
    have h4 := (h2 t y).trans_lt (mul_lt_mul_of_pos_left
      (hσy.trans_le ((min_le_left _ _).trans (min_le_right _ _))) two_pos)
    refine (mul_le_mul_of_nonneg_left h4.le hC0).trans ?_
    rw [← sub_nonneg, show c / 200 - C * (2 * (c / (400 * (C + 1)))) = c / (200 * (C + 1)) by
      field_simp
      ring]
    positivity
  obtain ⟨M, hM, hMx, hMv, hMP⟩ := h1 z (hφK t hy) h3
  have h5 := le_of_near (hv1 t y) (hn1 y) (hv₀1 z) (hφv t y).1 (hφv t y).2
    (D := derivMap e σ (t, y)) (hc.trans_le hM) hMv hMP (fun a => ?_) hw
  · rw [normalVector_eq_adjoint (σ := σ) (t, y), ← derivMap_apply σ (t, y)]
    refine ⟨le_trans ?_ h5.1, le_trans ?_ h5.2⟩
    · refine mul_le_mul_of_nonneg_right (((min_le_right _ _).trans (min_le_left _ _)).trans ?_)
        (norm_nonneg w)
      linarith
    · refine mul_le_mul_of_nonneg_right (((min_le_right _ _).trans (min_le_right _ _)).trans ?_)
        (sq_nonneg ‖w‖)
      gcongr
  · obtain ⟨a', h5, h6⟩ := exists_pathDeriv_eq hφ hx t y a
    refine ⟨pathDeriv e (fun t y => alphaCLM (v t y) (n y)) t y a (x z), a', ?_, h5, ?_⟩
    · refine ((pathDeriv e (fun t y => alphaCLM (v t y) (n y)) t y a).le_of_opNorm_le
        (hC t y a) (x z)).trans ?_
      have h7 := mul_le_mul_of_nonneg_right (h4.trans (div_le_div_of_nonneg_right hM (by norm_num)))
        (norm_nonneg a)
      linarith
    · rw [← hMx, ← h6, derivMap_apply]
      exact hA.pathDeriv_bilin hξ.1 (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y) a

end SeibergWitten.VortexSurface
