/-
Finitely many reducible zeros of the gradient for a torsion class.
-/
import Canon.Lemmas.Manifold.FrameHodge.ExactPart
import Canon.Lemmas.MonopoleFloer.Reducible.Periods
import Canon.Lemmas.MonopoleFloer.Reducible.TorusTame
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.ExactPerturbations

/-!
# Finitely many reducible zeros

Let the first Chern class of the spin-c structure be torsion and the perturbation be exact at the
reducible pairs. Then the reducible zeros of the gradient of the Chern-Simons-Dirac functional are
the connections of a given curvature, a torus up to gauge. Add a multiple of the gradient of the sum
of the cosines of the coordinates on this torus. A curl is never harmonic unless it vanishes, so the
zeros that are left are the critical points of this function on the torus: the connections whose
coordinates are halves of integers, finitely many up to gauge. They are non-degenerate among the
connections, because the sum of the cosines is a Morse function.

## Main results

* `MonopoleFloer.exists_eq_frameDeriv`: a closed form with vanishing coordinates is exact.
* `MonopoleFloer.exists_finset_isReducibleZero_coordinatePerturbation`,
  `MonopoleFloer.exists_finset_isReducibleZero`: finitely many reducible zeros.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Manifold MeasureTheory SeibergWitten
open Manifold.FrameHodge FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Cosines

/-- The partial derivatives of the sum of the cosines. -/
private theorem fderiv_sum_cos {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (fun x : Fin n → ℝ => ∑ i, Real.cos (2 * π * x i)) x (Pi.single i 1) =
      -(2 * π * Real.sin (2 * π * x i)) := by
  have h : HasFDerivAt (fun x : Fin n → ℝ => ∑ i, Real.cos (2 * π * x i))
      (∑ j, (-Real.sin (2 * π * x j)) •
        ((2 * π) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) x :=
    HasFDerivAt.fun_sum fun j _ => ((hasFDerivAt_apply j x).const_mul (2 * π)).cos
  rw [h.fderiv]
  simp [Pi.single_apply]
  ring

/-- Halves of integers that are integers together differ by an integer. -/
private theorem exists_eq_add_int {x y : ℝ} (hx : Real.sin (2 * π * x) = 0)
    (hy : Real.sin (2 * π * y) = 0) (h : (∃ m : ℤ, x = m) ↔ ∃ m : ℤ, y = m) :
    ∃ m : ℤ, x = y + m := by
  have h1 : ∀ {x : ℝ}, Real.sin (2 * π * x) = 0 → ∃ p : ℤ, 2 * x = p := fun hx =>
    (Real.sin_eq_zero_iff.1 hx).imp fun p hp => mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have h2 : ∀ {x : ℝ} {p : ℤ}, 2 * x = p → ((∃ m : ℤ, x = m) ↔ Even p) := fun hp =>
    exists_congr fun m => by
      rw [← Int.cast_inj (α := ℝ), ← hp, Int.cast_add]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
  obtain ⟨p, hp⟩ := h1 hx
  obtain ⟨q, hq⟩ := h1 hy
  obtain ⟨r, hr⟩ := Int.even_sub.2 (((h2 hp).symm.trans h).trans (h2 hq))
  have h3 : (p : ℝ) - q = r + r := mod_cast hr
  exact ⟨r, by linarith⟩

end Cosines

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {n : ℕ} {a b : Y → Fin 3 → ℝ}

/-- Adding a form adds its exterior derivative to the curvature. -/
theorem starCurvature_add_smul (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (s : ℝ) (y : Y) (k : Fin 3) :
    starCurvature he u (a + s • b) y k =
      starCurvature he u a y k + s * frameCurl he (fun i z => b z i) k y := by
  rw [starCurvature_eq_frameCurl_sub, starCurvature_eq_frameCurl_sub, sub_add_eq_add_sub]
  exact congrArg (· - _) (SeibergWitten.Cylinder.frameCurl_add_smul ha hb s k y)

/-- The exterior derivative of the difference of two connections is that of their curvatures. -/
theorem frameCurl_sub (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (y : Y) (k : Fin 3) :
    frameCurl he (fun i z => (a - b) z i) k y =
      starCurvature he u a y k - starCurvature he u b y k := by
  have h : starCurvature he u (b + (1 : ℝ) • (a - b)) y k =
      starCurvature he u b y k + 1 * frameCurl he (fun i z => (a - b) z i) k y :=
    starCurvature_add_smul hb (ha.sub hb) 1 y k
  rw [one_mul, one_smul, add_sub_cancel] at h
  rw [h, add_sub_cancel_left]

variable [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The gradient at a reducible pair where the perturbation is exact. -/
theorem gradient_reducible_exact {q : Field Y → Field Y} {ξ : Y → Fin 3 → ℝ}
    (hq : q (a, 0) = exactPerturbation he ξ (a, 0)) :
    gradient he u q (a, 0) = (fun y k => starCurvature he u a y k + exactForm he ξ y k, 0) := by
  have h0 (n : Fin 3 → ℝ) (k : Fin 3) : (quadratic n 0 (Pi.single k 1)).im = 0 := by
    rw [im_quadratic_eq_cliffordCLM]
    simp
  have h1 : ∀ i y, frameDeriv e i (0 : Y → ℍ[ℝ]) y = 0 := fun i y => frameDeriv_fun_const e i 0 y
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp only [gradient, hq, exactPerturbation, Pi.zero_apply, h0]
    ring
  · simp [gradient, hq, exactPerturbation, diracOperator, dirac, spinorDeriv,
      SeibergWitten.clifford, h1]

/-- The same after adding a function of the coordinates on the torus. -/
theorem gradient_add_coordinatePerturbation {q : Field Y → Field Y} {ξ : Y → Fin 3 → ℝ}
    (hq : q (a, 0) = exactPerturbation he ξ (a, 0)) (h : Fin n → Y → Fin 3 → ℝ)
    (F : (Fin n → ℝ) → ℝ) : gradient he u (q + coordinatePerturbation e h F) (a, 0) =
      (fun y k => starCurvature he u a y k + exactForm he ξ y k -
        2 * ∑ i, fderiv ℝ F (torusCoordinates e h a) (Pi.single i 1) * h i y k, 0) := by
  rw [gradient_eq_add, Pi.add_apply, ← add_assoc, ← gradient_eq_add, gradient_reducible_exact hq]
  refine Prod.ext (funext fun y => funext fun k => ?_) (add_zero 0)
  simp only [coordinatePerturbation, Prod.fst_add, Pi.add_apply, neg_mul, ← sub_eq_add_neg]

variable [CompactSpace Y]

/-- The pairing of continuous forms is integrable. -/
theorem integrable_pairing (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ha : Continuous a) (hb : Continuous b) :
    Integrable (fun y => ∑ k, a y k * b y k) (frameVolume e) :=
  integrable_frameVolume he (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp ha).mul
    ((continuous_apply k).comp hb))

/-- The coordinates are linear in the connection. -/
theorem torusCoordinates_add_smul
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {h : Fin n → Y → Fin 3 → ℝ}
    (hh : ∀ i, Continuous (h i)) (ha : Continuous a) (hb : Continuous b) (s : ℝ) :
    torusCoordinates e h (a + s • b) = torusCoordinates e h a + s • torusCoordinates e h b := by
  funext i
  have h1 : ∀ y, ∑ k, (a + s • b) y k * h i y k =
      ∑ k, a y k * h i y k + s * ∑ k, b y k * h i y k := fun y => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [torusCoordinates, h1]
  rw [integral_add (integrable_pairing he ha (hh i))
    ((integrable_pairing he hb (hh i)).const_mul s), integral_const_mul]
  ring

/-- A form whose pairing with itself vanishes is zero. -/
theorem eq_zero_of_pairing_self
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (ha : Continuous a)
    (h0 : ∫ y, ∑ k, a y k * a y k ∂frameVolume e = 0) : a = 0 := by
  have h1 := eq_zero_of_integral_inner_self he (d := fun y => imQCLM (a y))
    (imQCLM.continuous.comp ha) (h0 ▸ integral_congr_ae (ae_of_all _ fun y => by
      simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, mul_zero, zero_add]))
  exact funext fun y => funext fun k => by simpa using congrArg (imCoord k) (h1 y)

variable [T2Space Y]

/-- **A curl that is harmonic vanishes.** -/
theorem eq_zero_of_frameCurl_eq (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (ha : a ∈ harmonicForms he) (h : ∀ y k, frameCurl he (fun i z => b z i) k y = a y k) :
    a = 0 := by
  obtain ⟨h1, h2, -⟩ := (mem_harmonicForms he).1 ha
  have h3 := integral_sum_frameCurl_mul_eq_zero he hb h1 h2
  simp only [h] at h3
  exact eq_zero_of_pairing_self he h1.continuous h3

/-- The differential of a function is orthogonal to the harmonic forms. -/
theorem integral_frameDeriv_mul_eq_zero {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (ha : a ∈ harmonicForms he) : ∫ y, ∑ k, frameDeriv e k f y * a y k ∂frameVolume e = 0 := by
  have h1 := integral_inner_signature he (contMDiff_mk_zero hf)
    (contMDiff_imQCLM (contMDiff_and_signature_eq_zero ha).1)
  simp only [signature_mk_zero he (hf.mdifferentiableAt (by simp)),
    (contMDiff_and_signature_eq_zero ha).2, inner_zero_right, integral_zero] at h1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h1.symm
  simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, imCoord_mk, mul_zero, zero_add]

variable {h : Fin n → Y → Fin 3 → ℝ} (hli : LinearIndependent ℝ h)
  (hh : Submodule.span ℝ (range h) = harmonicForms he)

include hh

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The members of a basis of the harmonic forms are continuous. -/
private theorem continuous_of_span_eq (i : Fin n) : Continuous (h i) :=
  (contMDiff_and_signature_eq_zero
    (hh ▸ Submodule.subset_span (mem_range_self i))).1.continuous

/-- **A closed form with vanishing coordinates is exact.** -/
theorem exists_eq_frameDeriv (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hcl : ∀ k y, frameCurl he (fun i z => b z i) k y = 0) (h0 : torusCoordinates e h b = 0) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ b = fun y k => frameDeriv e k f y := by
  obtain ⟨H, f, hH, hf, hbH⟩ := exists_harmonic_add_frameDeriv he hb hcl
  have hHc := (contMDiff_and_signature_eq_zero hH).1.continuous
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hh ▸ hH)
  have h1 : ∀ i, ∫ y, ∑ k, b y k * h i y k ∂frameVolume e = 0 := fun i => by
    simpa [torusCoordinates] using congrFun h0 i
  have h2 : ∫ y, ∑ k, b y k * (∑ i, c i • h i) y k ∂frameVolume e = 0 := by
    have h3 : ∀ y, ∑ k, b y k * (∑ i, c i • h i) y k = ∑ i, c i * ∑ k, b y k * h i y k :=
      fun y => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    simp only [h3]
    rw [integral_finsetSum _ fun i _ =>
      (integrable_pairing he hb.continuous (continuous_of_span_eq hh i)).const_mul _]
    simp [integral_const_mul, h1]
  have h3 := integral_sub (integrable_pairing he hb.continuous hHc)
    (integrable_pairing he (contMDiff_frameDeriv_pi he hf).continuous hHc)
  rw [h2, integral_frameDeriv_mul_eq_zero hf hH, sub_zero] at h3
  have h4 := eq_zero_of_pairing_self he hHc (h3 ▸ integral_congr_ae (ae_of_all _ fun y => by
    beta_reduce
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hbH]; ring))
  exact ⟨f, hf, funext fun y => funext fun k => by
    rw [hbH, h4, Pi.zero_apply, Pi.zero_apply, zero_add]⟩

/-- **Connections with the same curvature and coordinates** are gauge equivalent. -/
theorem exists_gaugeField_eq (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (h0 : starCurvature he u a = starCurvature he u b)
    (hab : torusCoordinates e h a = torusCoordinates e h b) :
    ∃ g ∈ gaugeGroup Y, gaugeField he u g (b, 0) = (a, 0) := by
  obtain ⟨f, hf, hfab⟩ := exists_eq_frameDeriv hh (b := a - b) (ha.sub hb)
    (fun k y => by rw [frameCurl_sub (u := u) ha hb, h0, sub_self]) (by
      rw [show a - b = a + (-1 : ℝ) • b by module, torusCoordinates_add_smul he
        (continuous_of_span_eq hh) ha.continuous hb.continuous, hab]
      module)
  refine ⟨_, exp_mem_gaugeGroup hf (-(1 / 2)), ?_⟩
  rw [gaugeField_exp hf]
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have h1 := congrFun (congrFun hfab y) k
    simp only [Pi.sub_apply] at h1
    simp only [orbitPath]
    linear_combination -h1
  · simp [orbitPath, spinorSMul]

include hli

/-- A combination of the basis of the harmonic forms is a curl only if its coefficients vanish. -/
private theorem coeff_eq_zero (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {c : Fin n → ℝ}
    (h0 : ∀ y k, frameCurl he (fun i z => b z i) k y = ∑ i, c i * h i y k) (i : Fin n) :
    c i = 0 := by
  have hc : ∑ i, c i • h i ∈ harmonicForms he := hh ▸
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  refine Fintype.linearIndependent_iff.1 hli c (eq_zero_of_frameCurl_eq hb hc fun y k => ?_) i
  simp [h0, Finset.sum_apply]

variable {F : (Fin n → ℝ) → ℝ} {t : ℝ} (ht : t ≠ 0)
  (hF : ∀ x i, fderiv ℝ F x (Pi.single i 1) = -(2 * π * t * Real.sin (2 * π * x i)))
  {q : Field Y → Field Y} {ξ : Y → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
  (hq : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → q (a, 0) = exactPerturbation he ξ (a, 0))
include ht hF hq

include hξ in
/-- **The reducible zeros** are the connections of a given curvature whose coordinates are halves of
integers. -/
private theorem isReducibleZero_iff {a₀ : Y → Fin 3 → ℝ}
    (ha₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a₀) (h₀ : starCurvature he u a₀ = 0) :
    IsReducibleZero he u (q + coordinatePerturbation e h F) a ↔
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a ∧ starCurvature he u a = -exactForm he ξ ∧
        ∀ i, Real.sin (2 * π * torusCoordinates e h a i) = 0 := by
  refine and_congr_right fun ha => ?_
  rw [gradient_add_coordinatePerturbation (hq a ha)]
  refine ⟨fun hz => ?_, fun hz => Prod.ext (funext fun y => funext fun k => ?_) rfl⟩
  · have h1 : ∀ y k, starCurvature he u a y k + exactForm he ξ y k =
        ∑ i, -(4 * π * t * Real.sin (2 * π * torusCoordinates e h a i)) * h i y k := fun y k => by
      have h2 := congrFun (congrFun (congrArg Prod.fst hz) y) k
      simp only [hF] at h2
      rw [sub_eq_zero.1 h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∀ i, Real.sin (2 * π * torusCoordinates e h a i) = 0 := fun i => by
      have h3 := coeff_eq_zero hli hh (b := a + (1 : ℝ) • ξ - a₀)
        (c := fun i => -(4 * π * t * Real.sin (2 * π * torusCoordinates e h a i)))
        ((ha.add (by simpa using hξ)).sub ha₀) (fun y k => by
          rw [frameCurl_sub (u := u) (ha.add (by simpa using hξ)) ha₀, h₀,
            starCurvature_add_smul ha hξ, Pi.zero_apply, Pi.zero_apply, sub_zero, one_mul, ← h1]
          rfl) i
      simpa [Real.pi_ne_zero, ht] using h3
    exact ⟨funext fun y => funext fun k => by simpa [h2, add_eq_zero_iff_eq_neg] using h1 y k, h2⟩
  · simp [hF, hz.1, hz.2]

/-- The zeros are non-degenerate among the connections. -/
private theorem isMorseZero (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hs : ∀ i, Real.sin (2 * π * torusCoordinates e h a i) = 0) :
    IsMorseZero he u (q + coordinatePerturbation e h F) a := by
  intro b hb h0
  set C : Fin n → ℝ := fun i =>
    t * (Real.cos (2 * π * torusCoordinates e h a i) * torusCoordinates e h b i) with hC
  have h1 : ∀ y k, frameCurl he (fun i z => b z i) k y = ∑ i, -(8 * π ^ 2 * C i) * h i y k :=
    fun y k => by
    have h2 : HasDerivAt (fun s : ℝ => (gradient he u (q + coordinatePerturbation e h F)
        ((a, 0) + s • (b, 0))).1 y) (fun k => frameCurl he (fun i z => b z i) k y +
          ∑ i, 8 * π ^ 2 * C i * h i y k) 0 := by
      refine hasDerivAt_pi.2 fun k => ?_
      have h3 : ∀ s : ℝ, (gradient he u (q + coordinatePerturbation e h F)
          ((a, 0) + s • (b, 0))).1 y k = starCurvature he u a y k + exactForm he ξ y k +
            s * frameCurl he (fun i z => b z i) k y + ∑ i, 4 * π * t * Real.sin (2 * π *
              (torusCoordinates e h a i + s * torusCoordinates e h b i)) * h i y k := fun s => by
        rw [show ((a, 0) + s • (b, 0) : MonopoleFloer.Field Y) = (a + s • b, 0) by simp,
          gradient_add_coordinatePerturbation (hq (a + s • b) (ha.add
            ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb))),
          torusCoordinates_add_smul he (continuous_of_span_eq hh) ha.continuous hb.continuous]
        simp only [starCurvature_add_smul ha hb, hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        rw [add_right_comm (starCurvature he u a y k)]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
      simp only [h3]
      have h4 : ∀ i, HasDerivAt (fun s : ℝ => 4 * π * t * Real.sin (2 * π *
          (torusCoordinates e h a i + s * torusCoordinates e h b i)) * h i y k)
          (8 * π ^ 2 * C i * h i y k) 0 := fun i => by
        have h5 := ((((((hasDerivAt_id (0 : ℝ)).mul_const (torusCoordinates e h b i)).const_add
          (torusCoordinates e h a i)).const_mul (2 * π)).sin).const_mul
            (4 * π * t)).mul_const (h i y k)
        simp only [id, zero_mul, add_zero, one_mul] at h5
        exact h5.congr_deriv (by rw [hC]; ring)
      exact ((((hasDerivAt_id (0 : ℝ)).mul_const (frameCurl he (fun i z => b z i) k y)).const_add
        (starCurvature he u a y k + exactForm he ξ y k)).add
          (HasDerivAt.fun_sum fun i _ => h4 i)).congr_deriv (by rw [one_mul])
    have h3 := congrFun (h2.deriv.symm.trans (congrFun h0 y)) k
    rw [eq_neg_of_add_eq_zero_left h3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (neg_mul _ _).symm
  have h2 : torusCoordinates e h b = 0 := funext fun i => by
    have h3 := coeff_eq_zero hli hh hb h1 i
    have h4 : Real.cos (2 * π * torusCoordinates e h a i) ≠ 0 := fun h5 => by
      simpa [h5, hs i] using Real.sin_sq_add_cos_sq (2 * π * torusCoordinates e h a i)
    simpa [Real.pi_ne_zero, h4, hC, ht] using h3
  obtain ⟨f, hf, rfl⟩ := exists_eq_frameDeriv hh hb (fun k y => by simp [h1, h2, hC]) h2
  refine ⟨fun y => -(1 / 2) * f y, contMDiff_const.mul hf, funext fun y => funext fun k => ?_⟩
  rw [show frameDeriv e k (fun y => -(1 / 2) * f y) y = -(1 / 2) * frameDeriv e k f y from
    frameDeriv_clm_apply e k (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (hf.mdifferentiableAt (by simp))]
  ring

omit ht hF in
include hξ in
/-- **Finitely many reducible zeros** after adding a multiple of the gradient of the sum of the
cosines, for a basis of the harmonic forms with integral periods. -/
theorem exists_finset_isReducibleZero_coordinatePerturbation [Nonempty Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hper : ∀ g ∈ gaugeGroup Y, ∃ m : Fin n → ℤ, ∀ i,
      ∫ y, ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h i y k ∂frameVolume e = m i)
    (hsur : ∀ m : Fin n → ℤ, ∃ g ∈ gaugeGroup Y, ∀ i,
      ∫ y, ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h i y k ∂frameVolume e = m i)
    (hqt : IsTame he u q) (hf : HasFlatConnection he u) {t : ℝ} (ht : t ≠ 0)
    {q' : Field Y → Field Y}
    (hq' : q' = q + t • coordinatePerturbation e h fun x => ∑ i, Real.cos (2 * π * x i)) :
    (∀ a, IsReducibleZero he u q' a → IsMorseZero he u q' a) ∧
      ∃ R : Finset (Y → Fin 3 → ℝ), (∀ a ∈ R, IsReducibleZero he u q' a) ∧
        ∀ a, IsReducibleZero he u q' a → ∃ b ∈ R, ∃ g ∈ gaugeGroup Y,
          (a, 0) = gaugeField he u g (b, 0) := by
  obtain ⟨a₀, ha₀, h₀⟩ := hf
  have hs := fun i => (contMDiff_and_signature_eq_zero
    (hh ▸ Submodule.subset_span (mem_range_self i) : h i ∈ harmonicForms he)).1
  have hp := isTame_coordinatePerturbation he hu hu0 hs hper
  set F := fun x : Fin n → ℝ => ∑ i, Real.cos (2 * π * x i)
  have hqp := isTame_add hu hu0 hqt (hp.smul t)
  have hD (x v : Fin n → ℝ) : fderiv ℝ (t • F) x v = t * fderiv ℝ F x v := by
    rw [fderiv_const_smul_field]
    rfl
  have hF (x : Fin n → ℝ) (i : Fin n) :
      fderiv ℝ (t • F) x (Pi.single i 1) = -(2 * π * t * Real.sin (2 * π * x i)) := by
    rw [hD, fderiv_sum_cos]
    ring
  have hpF : t • coordinatePerturbation e h F =
      coordinatePerturbation e h (t • F) := funext fun x =>
    Prod.ext (funext fun y => funext fun k => by
      simp only [coordinatePerturbation, hD, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring) (smul_zero t)
  rw [← hq'] at hqp
  rw [hpF] at hq'
  have hz := fun a => isReducibleZero_iff (u := u) hli hh ht hF hξ hq ha₀ h₀ (a := a)
  rw [← hq'] at hz
  obtain ⟨R, hR, hRb⟩ := exists_subset_bijOn {a | IsReducibleZero he u q' a} fun a =>
    {i | ∃ m : ℤ, torusCoordinates e h a i = m}
  have hfin : R.Finite := hRb.finite_iff_finite.2 (toFinite _)
  refine ⟨fun a ha => hq' ▸ isMorseZero hli hh ht hF hq ha.1 ((hz a).1 ha).2.2, hfin.toFinset,
    fun a ha => hR (hfin.mem_toFinset.1 ha), fun a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := hRb.surjOn (mem_image_of_mem _ ha)
  obtain ⟨hb1, -, hb3⟩ := (hz b).1 (hR hb)
  obtain ⟨ha1, ha2, ha3⟩ := (hz a).1 ha
  choose m hm using fun i => exists_eq_add_int (ha3 i) (hb3 i) (Set.ext_iff.1 hab i).symm
  obtain ⟨g, hg, hgm⟩ := hsur m
  have hn := contMDiff_direction he u hu hu0
  have hbs : IsSmoothField (b, (0 : Y → ℍ[ℝ])) := ⟨hb1, contMDiff_const⟩
  have h1 : gaugeField he u g (b, 0) = ((gaugeField he u g (b, 0)).1, 0) :=
    Prod.ext rfl (funext fun y => by simp [gaugeField, spinorSMul])
  obtain ⟨hb4, hb5, -⟩ := (hz (gaugeField he u g (b, 0)).1).1
    ⟨(isSmoothField_gaugeField hn hg hbs).1, by
      rw [← h1, gradient_gaugeField hqp hu0 hn hg hbs, (hR hb).2]
      exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])⟩
  obtain ⟨g', hg', hgg⟩ := exists_gaugeField_eq hh ha1 hb4 (ha2.trans hb5.symm) (funext fun i => by
    rw [torusCoordinates_gaugeField he hs hg hbs, hm, hgm])
  exact ⟨b, hfin.mem_toFinset.2 hb, _, mul_mem_gaugeGroup hg hg', by
    rw [← gaugeField_gaugeField hu0 hg' hg, h1, hgg]⟩

omit hli hh ht hF in
include hξ in
/-- **Finitely many reducible zeros.**  Let a perturbation be exact at the reducible pairs, for a
torsion class.  After adding a multiple of one tame perturbation there are finitely many reducible
zeros of the gradient up to gauge, and all of them are non-degenerate among the connections. -/
theorem exists_finset_isReducibleZero [Nonempty Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hqt : IsTame he u q) (hf : HasFlatConnection he u) :
    ∃ p, IsTame he u p ∧ ∀ t : ℝ, t ≠ 0 →
      (∀ a, IsReducibleZero he u (q + t • p) a → IsMorseZero he u (q + t • p) a) ∧
      ∃ R : Finset (Y → Fin 3 → ℝ), (∀ a ∈ R, IsReducibleZero he u (q + t • p) a) ∧
        ∀ a, IsReducibleZero he u (q + t • p) a → ∃ b ∈ R, ∃ g ∈ gaugeGroup Y,
          (a, 0) = gaugeField he u g (b, 0) := by
  obtain ⟨n, h, hm, hli, hh, hper, hsur⟩ := exists_periods he
  exact ⟨_, isTame_coordinatePerturbation he hu hu0
    (fun i => (contMDiff_and_signature_eq_zero (hm i)).1) hper, fun t ht =>
      exists_finset_isReducibleZero_coordinatePerturbation hli hh hξ hq hu hu0 hper hsur hqt hf ht
        rfl⟩

end MonopoleFloer
