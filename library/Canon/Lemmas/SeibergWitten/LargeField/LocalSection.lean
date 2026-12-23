/-
The main part of a solution with a large perturbation in a local section.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual
import Canon.Lemmas.SeibergWitten.LargeField.EnergyDensity
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Solutions in a local section

The spinors `φ` with `v φ = φ n` are a complex line bundle. Near every point it has a unit section,
so the part `α` of a solution with the perturbation `r v - b` is a complex function `f` there. It
obeys the vortex equations across `v`, up to terms of lower order.

## Main result

* `SeibergWitten.LargeField.exists_local_section`
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Matrix Quaternion
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

section Algebra

variable {v n : Fin 3 → ℝ} {s : ℍ[ℝ]}

/-- The quotient is additive. -/
theorem spinorQuotient_add (n : Fin 3 → ℝ) (s a b : ℍ[ℝ]) :
    spinorQuotient n s (a + b) = spinorQuotient n s a + spinorQuotient n s b := by
  refine Complex.ext ?_ ?_ <;> simp [spinorQuotient, inner_add_right]
  ring

/-- The quotient is linear over the reals. -/
theorem spinorQuotient_smul (n : Fin 3 → ℝ) (s : ℍ[ℝ]) (c : ℝ) (a : ℍ[ℝ]) :
    spinorQuotient n s (c • a) = c * spinorQuotient n s a := by
  refine Complex.ext ?_ ?_ <;> simp [spinorQuotient, real_inner_smul_right]

/-- The quotient by a unit spinor is bounded. -/
theorem norm_spinorQuotient_le (hn : n ⬝ᵥ n = 1) (h1 : ‖s‖ = 1) (a : ℍ[ℝ]) :
    ‖spinorQuotient n s a‖ ≤ 2 * ‖a‖ := by
  have h2 := abs_real_inner_le_norm s a
  have h3 := abs_real_inner_le_norm (s * imQ n) a
  rw [norm_mul, norm_imQ hn, mul_one, h1] at h3
  rw [h1] at h2
  have h4 := Complex.norm_le_abs_re_add_abs_im (spinorQuotient n s a)
  simp only [spinorQuotient, abs_neg] at h4 ⊢
  linarith

/-- The complex structure acts on quotients. -/
theorem spinorQuotient_mul_imQ (hn : n ⬝ᵥ n = 1) (s a : ℍ[ℝ]) :
    spinorQuotient n s (a * imQ n) = -(Complex.I * spinorQuotient n s a) := by
  have h1 := inner_mul_imQ n s a
  have h2 := inner_mul_imQ n s (a * imQ n)
  rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, inner_neg_right, neg_neg] at h2
  refine Complex.ext ?_ ?_ <;> simp [spinorQuotient, h1, h2]

/-- A vector acts on quotients by its component along `v`. -/
theorem spinorQuotient_imQ_mul (hn : n ⬝ᵥ n = 1) (hs : imQ v * s = s * imQ n)
    {a q : ℍ[ℝ]} (ha : imQ v * a = a * imQ n - q) (w : Fin 3 → ℝ) :
    spinorQuotient n s (imQ w * a) = Complex.I *
      (spinorQuotient n s (imQ w * q) / 2 - (v ⬝ᵥ w : ℝ) * spinorQuotient n s a) := by
  have h0 (w : Fin 3 → ℝ) (a b : ℍ[ℝ]) : ⟪a, imQ w * b⟫ = -⟪imQ w * a, b⟫ := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have h1 (b : ℍ[ℝ]) : spinorQuotient n s (imQ v * b) = -(Complex.I * spinorQuotient n s b) := by
    rw [← spinorQuotient_mul_imQ hn]
    have h2 := inner_mul_imQ n s b
    have h3 := inner_mul_imQ n (s * imQ n) b
    refine Complex.ext ?_ ?_
    · simp [spinorQuotient, h0, hs, h2]
    · simp [spinorQuotient, h0, ← mul_assoc, hs, h3]
  have h2 : imQ v * (imQ w * a) =
      (-1 : ℝ) • (imQ w * a * imQ n) + (imQ w * q + (-2 * (v ⬝ᵥ w)) • a) := by
    have h3 : imQ v * imQ w = -(imQ w * imQ v) - ((2 * (v ⬝ᵥ w) : ℝ) : ℍ[ℝ]) := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three] <;> ring
    rw [← mul_assoc, h3, sub_mul, neg_mul, mul_assoc (imQ w), ha, Quaternion.coe_mul_eq_smul,
      mul_sub, mul_assoc]
    module
  have h3 := h1 (imQ w * a)
  rw [h2, spinorQuotient_add, spinorQuotient_add, spinorQuotient_smul, spinorQuotient_smul,
    spinorQuotient_mul_imQ hn] at h3
  push_cast at h3 ⊢
  linear_combination (-Complex.I / 2) * h3 + (spinorQuotient n s (imQ w * a)) * Complex.I_mul_I

/-- The vortex equation at a point. -/
theorem norm_sum_mul_spinorQuotient_le (hn : n ⬝ᵥ n = 1) (hs : imQ v * s = s * imQ n)
    (h1 : ‖s‖ = 1) {a q : Fin 3 → ℍ[ℝ]} (ha : ∀ k, imQ v * a k = a k * imQ n - q k)
    (c : Fin 3 → ℝ) : ‖∑ k, (c k + Complex.I * (v ⨯₃ c) k) * spinorQuotient n s (a k)‖ ≤
      2 * ‖imQ c‖ * (‖∑ k, imQ (Pi.single k 1) * a k‖ + ∑ k, ‖q k‖) := by
  have h2 (k : Fin 3) : (c k + Complex.I * (v ⨯₃ c) k) * spinorQuotient n s (a k) =
      Complex.I / 2 * spinorQuotient n s (imQ (c ⨯₃ Pi.single k 1) * q k) -
        spinorQuotient n s (imQ c * (imQ (Pi.single k 1) * a k)) := by
    have h3 := spinorQuotient_imQ_mul hn hs (ha k) (c ⨯₃ Pi.single k 1)
    have h4 : imQ c * imQ (Pi.single k 1) = imQ (c ⨯₃ Pi.single k 1) + ((-c k : ℝ) : ℍ[ℝ]) := by
      fin_cases k <;> ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply]
    have h5 : v ⬝ᵥ (c ⨯₃ Pi.single k 1) = (v ⨯₃ c) k := by
      fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [← mul_assoc (imQ c), h4, add_mul (imQ _), Quaternion.coe_mul_eq_smul, spinorQuotient_add,
      spinorQuotient_smul, h3, h5]
    push_cast
    ring
  have h3 : ∑ k, spinorQuotient n s (imQ c * (imQ (Pi.single k 1) * a k)) =
      spinorQuotient n s (imQ c * ∑ k, imQ (Pi.single k 1) * a k) := by
    simp only [Fin.sum_univ_three, mul_add, spinorQuotient_add]
  have h4 (k : Fin 3) : ‖imQ (c ⨯₃ Pi.single k 1)‖ ≤ ‖imQ c‖ := by
    have h5 : imQ (c ⨯₃ Pi.single k 1) =
        (1 / 2 : ℝ) • (imQ c * imQ (Pi.single k 1) - imQ (Pi.single k 1) * imQ c) := by
      fin_cases k <;> ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply] <;> ring
    have h6 := norm_sub_le (imQ c * imQ (Pi.single k 1)) (imQ (Pi.single k 1) * imQ c)
    rw [norm_mul, norm_mul, norm_imQ (v := Pi.single k 1) (by simp)] at h6
    rw [h5, norm_smul]
    norm_num
    linarith
  rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_sub_distrib, h3]
  refine (norm_sub_le _ _).trans ?_
  have h5 := norm_spinorQuotient_le hn h1 (imQ c * ∑ k, imQ (Pi.single k 1) * a k)
  have h6 : ‖∑ k, Complex.I / 2 * spinorQuotient n s (imQ (c ⨯₃ Pi.single k 1) * q k)‖ ≤
      ‖imQ c‖ * ∑ k, ‖q k‖ := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have h7 := norm_spinorQuotient_le hn h1 (imQ (c ⨯₃ Pi.single k 1) * q k)
    rw [norm_mul] at h7 ⊢
    have h8 := mul_le_mul_of_nonneg_right (h4 k) (norm_nonneg (q k))
    norm_num
    linarith
  rw [norm_mul] at h5
  have h7 : 0 ≤ ‖imQ c‖ * ∑ k, ‖q k‖ := by positivity
  linarith

/-- The vector of a spinor is that of its part `α`, up to the part `β`. -/
theorem abs_spinorVector_sub_alphaPart_le (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ])
    (k : Fin 3) : |spinorVector n φ k - ‖alphaPart v n φ‖ ^ 2 * v k| ≤
      4 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) + ‖betaPart v n φ‖ ^ 2 := by
  have h1 : |v k| ≤ 1 := by
    have h2 : v k ^ 2 ≤ ∑ j, v j ^ 2 :=
      Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h3 : ∑ j, v j ^ 2 = 1 := by simpa [dotProduct, sq] using hv
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h2 := abs_sum_spinorVector_mul_le hv hn (w := Pi.single k 1 - v k • v) (by simp [hv]) φ
  have h3 := sum_spinorVector_mul n v φ
  have h4 : ∑ j, spinorVector n φ j * (Pi.single k 1 - v k • v : Fin 3 → ℝ) j =
      spinorVector n φ k - v k * ∑ j, spinorVector n φ j * v j := by
    simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, Finset.mul_sum, mul_left_comm]
  have h5 : ‖imQ (Pi.single k 1 - v k • v)‖ ≤ 2 := by
    have h6 := norm_sub_le (imQ (Pi.single k 1)) (v k • imQ v)
    rw [norm_smul, norm_imQ hv, norm_imQ (by simp), Real.norm_eq_abs] at h6
    rw [← imQCLM_apply, map_sub, map_smul]
    exact h6.trans (by linarith)
  rw [h4, h3] at h2
  have h6 : spinorVector n φ k - ‖alphaPart v n φ‖ ^ 2 * v k = (spinorVector n φ k -
      v k * (‖alphaPart v n φ‖ ^ 2 - ‖betaPart v n φ‖ ^ 2)) - v k * ‖betaPart v n φ‖ ^ 2 := by ring
  have h7 : |v k * ‖betaPart v n φ‖ ^ 2| ≤ ‖betaPart v n φ‖ ^ 2 := by
    rw [abs_mul, abs_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have h8 : ‖imQ (Pi.single k 1 - v k • v)‖ * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) ≤
      2 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) := by gcongr
  rw [h6]
  refine (abs_sub _ _).trans ?_
  linarith

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir in
/-- The quotient of two smooth sections is smooth. -/
theorem contMDiff_spinorQuotient {s f : Y → ℍ[ℝ]} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => spinorQuotient (direction he u x) (s x) (f x) :=
  Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
    ((contMDiff_bilin (innerSL ℝ) hs hf).prodMk_space
      (contMDiff_bilin (innerSL ℝ) (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hs
        (imQCLM.contMDiff.comp hdir)) hf).neg)

include hdir hn in
/-- The derivatives of the quotient by a unit section. -/
theorem frameDeriv_spinorQuotient {s : Y → ℍ[ℝ]} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) {y : Y}
    (h1 : ∀ᶠ x in 𝓝 y, ‖s x‖ = 1) (hsv : imQ (v y) * s y = s y * imQ (direction he u y)) (t : ℝ)
    (hfv : imQ (v y) * f t y = f t y * imQ (direction he u y)) (k : Fin 3) :
    frameDeriv e k (fun x => spinorQuotient (direction he u x) (s x) (f t x)) y +
        Complex.I * phaseDeriv he u a (fun _ => s) (some k) t y *
          spinorQuotient (direction he u y) (s y) (f t y) =
      spinorQuotient (direction he u y) (s y) (covariantPath he u a (some k) f t y) := by
  have hs' : IsSmoothFunctionFamily fun _ : ℝ => s := isSmoothFunctionFamily_const hs
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => s x * imQ (direction he u x) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hs (imQCLM.contMDiff.comp hdir)
  have hF := (contMDiff_spinorQuotient hdir hs (hf.contMDiff t)).mdifferentiableAt (x := y)
    (by simp)
  have h2 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn (some k) hs' hf) t) y
  have h3 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn (some k)
    (isSmoothFunctionFamily_const hN) hf) t) y
  rw [covariantPath_mul_direction hdir hn (some k) hs'] at h3
  have h4 : ⟪covariantPath he u a (some k) (fun _ => s) t y, s y⟫ = 0 := by
    have h5 := congrFun (congrFun (pathDeriv_inner (a := a) hdir hn (some k) hs' hs') t) y
    have h6 : (fun x => ⟪s x, s x⟫) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := h1.mono fun x hx => by
      simp only [real_inner_self_eq_norm_sq, hx, one_pow]
    have h7 : pathDeriv e (some k) (fun _ x => ⟪s x, s x⟫) t y = 0 :=
      (frameDeriv_eq_of_eventuallyEq h6 k).trans (frameDeriv_fun_const e k 1 y)
    rw [h7, real_inner_comm _ (s y)] at h5
    linarith
  have h5 := (spinorSMul_spinorQuotient (hn y) hsv hfv h1.self_of_nhds).symm
  have h6 : (frameDeriv e k (fun x => spinorQuotient (direction he u x) (s x) (f t x)) y).re =
      pathDeriv e (some k) (fun t x => ⟪s x, f t x⟫) t y :=
    (frameDeriv_clm_apply e k Complex.reCLM hF).symm
  have h7 : -(frameDeriv e k (fun x => spinorQuotient (direction he u x) (s x) (f t x)) y).im =
      pathDeriv e (some k) (fun t x => ⟪s x * imQ (direction he u x), f t x⟫) t y := by
    refine (frameDeriv_clm_apply e k (-Complex.imCLM) hF).symm.trans ?_
    simp [spinorQuotient, pathDeriv]
  rw [h2] at h6
  rw [h3] at h7
  set F := spinorQuotient (direction he u y) (s y) (f t y)
  set D := covariantPath he u a (some k) (fun _ => s) t y
  have h8 : f t y = F.re • s y - F.im • (s y * imQ (direction he u y)) := by
    rw [h5, spinorSMul, mul_sub, mul_smul_comm, Quaternion.mul_coe_eq_smul]
  have h9 : phaseDeriv he u a (fun _ => s) (some k) t y = -⟪D, s y * imQ (direction he u y)⟫ :=
    inner_mul_imQ _ _ _
  have h10 := inner_mul_imQ (direction he u y) D (s y * imQ (direction he u y))
  rw [mul_assoc, imQ_mul_self_of_dotProduct_self (hn y), mul_neg_one, inner_neg_right, neg_neg,
    h4] at h10
  have h11 : ⟪D, f t y⟫ = F.im * phaseDeriv he u a (fun _ => s) (some k) t y := by
    rw [h9, h8, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h4]
    ring
  have h12 : ⟪D * imQ (direction he u y), f t y⟫ =
      F.re * phaseDeriv he u a (fun _ => s) (some k) t y := by
    rw [h8, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h10, mul_zero, sub_zero]
    rfl
  rw [h11] at h6
  rw [h12] at h7
  refine Complex.ext ?_ ?_
  · change _ = ⟪s y, covariantPath he u a (some k) f t y⟫
    simp
    linarith
  · change _ = -⟪s y * imQ (direction he u y), covariantPath he u a (some k) f t y⟫
    simp
    linarith

variable (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  [CompactSpace Y] [T2Space Y]

include hdir hn hv in
/-- Near every point there is a smooth unit spinor which is of type `α` where `v` is a unit
vector. -/
theorem exists_unit_section_where (x₀ : Y) : ∃ s : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s ∧
    ∀ᶠ y in 𝓝 x₀, ‖s y‖ = 1 ∧
      (v y ⬝ᵥ v y = 1 → imQ (v y) * s y = s y * imQ (direction he u y)) := by
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v x₀) (direction he u x₀)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => alphaPart (v y) (direction he u y) q :=
    (isSmoothFunctionFamily_alphaPath (z := fun _ => (0, fun _ => q)) hdir hv
      ⟨contMDiff_const, contMDiff_const⟩).contMDiff 0
  have h0 : ∀ᶠ y in 𝓝 x₀, alphaPart (v y) (direction he u y) q ≠ 0 :=
    hg.continuous.continuousAt.eventually_ne hq
  obtain ⟨s, hs, hs1⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) (x := x₀)
    (f := fun y => ‖alphaPart (v y) (direction he u y) q‖⁻¹ • alphaPart (v y) (direction he u y) q)
    (h0.mono fun y hy => ((((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul
      contDiffAt_id).contMDiffAt).comp y (hg y))
  refine ⟨s, hs, ?_⟩
  filter_upwards [h0, hs1] with y hy hy1
  rw [hy1]
  refine ⟨norm_smul_inv_norm hy, fun hv1 => ?_⟩
  rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart hv1 (hn y)]

include hdir hn hv hv1 in
/-- The spinors of type `α` have unit sections near every point. -/
theorem exists_unit_section (x₀ : Y) : ∃ s : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s ∧
    ∀ᶠ y in 𝓝 x₀, ‖s y‖ = 1 ∧ imQ (v y) * s y = s y * imQ (direction he u y) := by
  obtain ⟨s, hs, h⟩ := exists_unit_section_where (he := he) (u := u) hdir hn hv x₀
  exact ⟨s, hs, h.mono fun y hy => ⟨hy.1, hy.2 (hv1 y)⟩⟩

variable (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The equations of `α` in a local section.** Near every point the part `α` of a solution is a
complex function `f` times a unit section. With the connection `d - i A` it obeys the vortex
equations across `v`, up to terms of lower order. -/
theorem exists_local_section (x₀ : Y) : ∃ U ∈ 𝓝 x₀, ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ x,
    IsPath he u v b r (fun _ => x) → ∃ (f : Y → ℂ) (A : Y → Fin 3 → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A ∧ ∀ y ∈ U,
        ‖f y‖ = ‖alphaPath he u v (fun _ => x) 0 y‖ ∧
        (∀ k, ‖frameDeriv e k f y - Complex.I * A y k * f y‖ ≤ C * √r) ∧
        (∀ c : Fin 3 → ℝ, ‖∑ k, (c k + Complex.I * (v y ⨯₃ c) k) *
          (frameDeriv e k f y - Complex.I * A y k * f y)‖ ≤ C * ‖c‖) ∧
        ∀ k, |frameCurl he (fun l y => A y l) k y - r / 2 * (1 - ‖f y‖ ^ 2) * v y k| ≤ C * √r := by
  obtain ⟨s, hs, hs1⟩ := exists_unit_section (he := he) (u := u) hdir hn hv hv1 x₀
  obtain ⟨κ, hκ, hG⟩ := exists_gradientNorm_slice_le (he := he) hdir hn hv hv1 hb
  obtain ⟨l, hl, hβ⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  obtain ⟨p, hp, hφ⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_le_of_continuous fun i => (contMDiff_unitDeriv (he := he) i
    (imQCLM.contMDiff.comp hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y))).continuous
  have hs' : IsSmoothFunctionFamily fun _ : ℝ => s := isSmoothFunctionFamily_const hs
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun _ : Y => (0 : Fin 3 → ℝ) := contMDiff_const
  have h0' := isSmoothFunctionFamily_const (P := ℝ) h0
  set A : Y → Fin 3 → ℝ := fun y k =>
    -phaseDeriv he u (fun _ _ => 0) (fun _ => s) (some k) 0 y with hA
  have hAs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A := contMDiff_pi_space.2 fun k =>
    ((isSmoothFunctionFamily_phaseDeriv (he := he) hdir h0' hs' (some k)).contMDiff 0).neg
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_of_continuous (f := fun (k : Fin 3) (y : Y) =>
    frameCurl he (fun l y => A y l) k y - (frameCurl he (fun l _ => (0 : Fin 3 → ℝ) l) k y -
      MonopoleFloer.starCurvature he u (fun _ => 0) y k + b y k) / 2) fun k => by
    have h1 := (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hAs) k).continuous
    have h2 := (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he h0) k).continuous
    have h3 := ((isSmoothFunctionFamily_starCurvature (he := he) hdir h0' k).contMDiff 0).continuous
    exact h1.sub (((h2.sub h3).add (contMDiff_pi_space.1 hb k).continuous).div_const 2)
  set K := ‖imQCLM‖
  refine ⟨_, eventually_eventually_nhds.2 hs1, 1 + κ + l + p + 2 * √(2 * κ) +
    2 * K * (4 * κ + 6 * Q) + D + 4 * √(2 * l) + l, by positivity, fun r hr x hx => ?_⟩
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x.1 := (isPath_const_iff.1 hx).1.1
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hx.smooth
  refine ⟨fun y => spinorQuotient (direction he u y) (s y) (alphaPath he u v (fun _ => x) 0 y),
    fun y k => A y k + -(1 / 2) * x.1 y k, contMDiff_spinorQuotient hdir hs (hα.contMDiff 0),
    contMDiff_pi_space.2 fun k => (contMDiff_pi_space.1 hAs k).add
      (contMDiff_const.mul (contMDiff_pi_space.1 ha k)), fun y hy => ?_⟩
  have hy1 := hy.self_of_nhds
  have hαy : imQ (v y) * alphaPath he u v (fun _ => x) 0 y =
      alphaPath he u v (fun _ => x) 0 y * imQ (direction he u y) :=
    imQ_mul_alphaPart (hv1 y) (hn y)
  have hf : ‖spinorQuotient (direction he u y) (s y) (alphaPath he u v (fun _ => x) 0 y)‖ =
      ‖alphaPath he u v (fun _ => x) 0 y‖ := norm_spinorQuotient (hn y) hy1.2 hαy hy1.1
  have hd (k : Fin 3) : frameDeriv e k (fun y => spinorQuotient (direction he u y) (s y)
      (alphaPath he u v (fun _ => x) 0 y)) y - Complex.I * (A y k + -(1 / 2) * x.1 y k : ℝ) *
        spinorQuotient (direction he u y) (s y) (alphaPath he u v (fun _ => x) 0 y) =
      spinorQuotient (direction he u y) (s y)
        (covariantPath he u (fun _ => x.1) (some k) (alphaPath he u v fun _ => x) 0 y) := by
    have h1 : covariantPath he u (fun _ => x.1) (some k) (fun _ => s) 0 y *
        imQ (direction he u y) = covariantPath he u (fun _ _ => 0) (some k) (fun _ => s) 0 y *
          imQ (direction he u y) + (x.1 y k / 2) • s y := by
      have h2 := imQ_mul_self_of_dotProduct_self (hn y)
      simp only [covariantPath, rightForm, mul_sub, mul_smul_comm, add_mul, sub_mul, smul_mul_assoc,
        mul_assoc, h2]
      simp
      abel
    have h2 : A y k + -(1 / 2) * x.1 y k =
        -phaseDeriv he u (fun _ => x.1) (fun _ => s) (some k) 0 y := by
      simp only [hA, phaseDeriv, h1, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hy1.1]
      ring
    rw [← frameDeriv_spinorQuotient hdir hn hs hα (hy.mono fun x hx => hx.1) hy1.2 0 hαy k, h2]
    push_cast
    ring
  obtain ⟨B, hB, -⟩ := exists_slice_le (he := he) hdir hx
  have hK : 0 ≤ K := norm_nonneg imQCLM
  have hκ2 := Real.sqrt_nonneg (2 * κ)
  have hl2 := Real.sqrt_nonneg (2 * l)
  have hKQ : 0 ≤ 2 * K * (4 * κ + 6 * Q) := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hsr : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  obtain ⟨hG1, hG2⟩ := hG r (by linarith) x hx 0 y
  have hβ1 := hβ r (by linarith) _ B hx (fun _ => hB) 0 y
  have hφ1 := hφ r hr0 _ B hx (fun _ => hB) 0 y
  rw [norm_sq_spinor_eq (he := he) (u := u) (z := fun _ => x) hn hv1 0 y] at hφ1
  have hκr : κ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have hlr : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have hpr : p / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have hm : ‖alphaPath he u v (fun _ => x) 0 y‖ ≤ 2 := by
    nlinarith [sq_nonneg ‖betaPath he u v (fun _ => x) 0 y‖]
  refine ⟨hf, fun k => ?_, fun c => ?_, fun k => ?_⟩
  · rw [hd]
    refine (norm_spinorQuotient_le (hn y) hy1.1 _).trans ?_
    have h1 := norm_covariantPath_le (he := he) (u := u) (a := fun _ => x.1)
      (f := alphaPath he u v fun _ => x) (some k) 0 y
    have h2 : gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y ≤
        √(2 * κ) * √r := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le (hG1.trans ?_)
      have h3 : κ * r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + κ / r) ≤ κ * r * 2 := by
        gcongr
        linarith [sq_nonneg ‖alphaPath he u v (fun _ => x) 0 y‖]
      linarith
    calc _ ≤ 2 * √(2 * κ) * √r := by linarith
      _ ≤ _ := by gcongr; linarith
  · simp only [hd]
    have h1 := norm_sum_mul_spinorQuotient_le (hn y) hy1.2 hy1.1 (fun k =>
      imQ_mul_covariantPath_alphaPath (he := he) (u := u) hdir hn hv hx.smooth (some k) 0
        (.of_forall hv1 : ∀ᶠ x in 𝓝 y, _)) c
    refine h1.trans ?_
    have h2 := norm_dirac_alphaPath_le hdir hv (hx.isPathAt 0 y)
    have h3 : deriv (fun t => alphaPath he u v (fun _ => x) t y) 0 = 0 := deriv_const _ _
    rw [covariantPath_none, h3, neg_zero, zero_add] at h2
    have h5 : ‖imQ c‖ ≤ K * ‖c‖ := imQCLM.le_opNorm c
    have h4 : ∑ k : Fin 3, ‖unitDeriv he (some k) (fun y => imQ (v y)) y *
        alphaPath he u v (fun _ => x) 0 y‖ ≤ 6 * Q := by
      refine (Finset.sum_le_card_nsmul _ _ (Q * 2) fun k _ => ?_).trans_eq (by simp; ring)
      rw [norm_mul]
      exact mul_le_mul (hQ (some k) y) hm (norm_nonneg _) hQ0
    calc _ ≤ 2 * (K * ‖c‖) * (4 * κ + 6 * Q) := by gcongr; linarith
      _ = 2 * K * (4 * κ + 6 * Q) * ‖c‖ := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [hf]
    have h1 := frameCurl_add_mul (he := he) hAs ha (-(1 / 2)) k y
    have h2 := (isPath_const_iff.1 hx).2.1 y k
    have h3 := hD k y
    have h4 : MonopoleFloer.starCurvature he u x.1 y k -
        MonopoleFloer.starCurvature he u (fun _ => 0) y k = frameCurl he (fun l y => x.1 y l) k y -
          frameCurl he (fun l _ => (0 : Fin 3 → ℝ) l) k y := sub_sub_sub_cancel_right _ _ _
    have h5 := abs_spinorVector_sub_alphaPart_le (hv1 y) (hn y) (x.2 y) k
    change |_ - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 * v y k| ≤
      4 * (‖alphaPath he u v (fun _ => x) 0 y‖ * ‖betaPath he u v (fun _ => x) 0 y‖) +
        ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 at h5
    set m := ‖alphaPath he u v (fun _ => x) 0 y‖
    set σ := ‖betaPath he u v (fun _ => x) 0 y‖
    have hσ : 0 ≤ σ := norm_nonneg _
    have h6 : r * σ ^ 2 ≤ 2 * l := by
      refine hβ1.trans ?_
      have : l * (1 - m ^ 2 + l / r) ≤ l * 2 := by
        gcongr
        linarith [sq_nonneg m]
      linarith
    have h7 : r * σ ≤ √(2 * l) * √r := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      calc (r * σ) ^ 2 = r * σ ^ 2 * r := by ring
        _ ≤ _ := by gcongr
    have h8 : frameCurl he (fun l y => A y l + -(1 / 2) * x.1 y l) k y -
        r / 2 * (1 - m ^ 2) * v y k = (frameCurl he (fun l y => A y l) k y -
          (frameCurl he (fun l _ => (0 : Fin 3 → ℝ) l) k y -
            MonopoleFloer.starCurvature he u (fun _ => 0) y k + b y k) / 2) -
          r / 2 * (spinorVector (direction he u y) (x.2 y) k - m ^ 2 * v y k) := by
      rw [h1]
      linarith
    have h9 : |r / 2 * (spinorVector (direction he u y) (x.2 y) k - m ^ 2 * v y k)| ≤
        4 * (√(2 * l) * √r) + l := by
      have h10 : m * (r * σ) ≤ 2 * (√(2 * l) * √r) := mul_le_mul hm h7 (by positivity) zero_le_two
      rw [abs_mul, abs_of_pos (half_pos hr0)]
      calc _ ≤ r / 2 * (4 * (m * σ) + σ ^ 2) := by gcongr
        _ = 2 * (m * (r * σ)) + r * σ ^ 2 / 2 := by ring
        _ ≤ _ := by linarith
    rw [h8]
    refine (abs_sub _ _).trans ((add_le_add h3 h9).trans ?_)
    have h10 : (D + l) * 1 ≤ (D + l) * √r := by gcongr
    have h11 : 0 ≤ (1 + κ + l + p + 2 * √(2 * κ) + 2 * K * (4 * κ + 6 * Q)) * √r := by positivity
    linarith

end SeibergWitten.LargeField
