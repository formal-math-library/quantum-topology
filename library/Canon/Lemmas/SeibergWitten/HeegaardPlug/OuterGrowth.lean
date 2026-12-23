/-
The growth of the contact forms of ellipsoids near the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereLines

/-!
# The growth near the short orbit

On the segment from the ellipsoid of `T` to that of `T'` the contact form grows less near the short
orbit than at the long one.

## Main result

* `SeibergWitten.HeegaardPlug.isGrowthAt_toricForm`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The space `ℝ⁴`. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {x : sphere (0 : E4) 1} {a b c d : ℂ}

theorem inner_pairPoint (a b c d : ℂ) :
    inner ℝ (pairPoint (a, b)) (pairPoint (c, d)) = (conj a * c).re + (conj b * d).re := by
  rw [pairPoint_apply, pairPoint_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_four]
  ring

/-- The contact form on the ambient space. -/
private def ambientForm (T : ℝ) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  let p (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i
  (2 * π)⁻¹ • ((p 0).smulRight (p 1) - (p 1).smulRight (p 0) +
    T • ((p 2).smulRight (p 3) - (p 3).smulRight (p 2)))

private theorem ambientForm_apply (T : ℝ) (z w a b : ℂ) :
    ambientForm T (pairPoint (z, w)) (pairPoint (a, b)) =
      ((conj z * a).im + T * (conj w * b).im) / (2 * π) := by
  rw [pairPoint_apply, pairPoint_apply]
  simp [ambientForm]
  ring

/-- The exterior derivative of the contact form. -/
theorem extDeriv_toricForm_apply (T : ℝ) {u v : TangentSpace (𝓡 3) x}
    (hu : mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x u = pairPoint (a, b))
    (hv : mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x v = pairPoint (c, d)) :
    extDeriv (𝓡 3) (toricForm T) x ![u, v] = ((conj a * c).im + T * (conj b * d).im) / π := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let η (y : E4) : E4 [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ E4 ℝ 0 (ambientForm T y)
  have hη : ContDiff ℝ ∞ η := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4)
    (F := ℝ) (0 : Fin 1)).contDiff.comp (ambientForm T).contDiff
  have h1 : toricForm T = pullback (𝓡 3) 𝓘(ℝ, E4) ((↑) : sphere (0 : E4) 1 → E4) η := by
    funext x
    refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
    obtain ⟨z, w, hx, -⟩ := exists_eq_pairPoint x
    obtain ⟨⟨a, b⟩, h⟩ := pairPoint_surjective
      (mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x v)
    rw [toricForm_apply T hx h.symm, ← ambientForm_apply, ← hx, h]
    rfl
  have h2 := (isSmoothForm_self_iff (E := E4) η).2 hη
  have h3 (v : E4) : HasFDerivAt (fun y => η y ![v]) ((ambientForm T).flip v) x.1 :=
    ((ambientForm T).flip v).hasFDerivAt
  have h4 := extDeriv_oneForm_apply (hη.differentiable (by simp) x.1) (pairPoint (a, b))
    (pairPoint (c, d))
  rw [(h3 _).fderiv, (h3 _).fderiv, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply,
    ambientForm_apply, ambientForm_apply] at h4
  rw [h1, extDeriv_pullback_apply (.of_forall fun _ => contMDiff_coe_sphere _)
    (h2.differentiableWithinAt _), pullback_apply]
  have h5 : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : sphere (0 : E4) 1 → E4) x (![u, v] i)) =
      ![pairPoint (a, b), pairPoint (c, d)] := by
    funext i
    fin_cases i
    · exact hu
    · exact hv
  refine (congrArg (extDeriv 𝓘(ℝ, E4) η x.1) h5).trans (h4.trans ?_)
  simp only [mul_im, conj_re, conj_im]
  field_simp
  ring

/-- **The growth** near the short orbit of the ellipsoids. -/
theorem isGrowthAt_toricForm {T T' : ℝ} (hT : 0 < T) (hT' : T ≤ T')
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ sphereLine T '' (ball 0 1 ×ˢ univ)) :
    IsGrowthAt (𝓡 3) (toricForm T) (toricForm T') (3 / 4 * (T' - T) / T) x := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro s hs u hu hker
  obtain ⟨z, w, h1, h2⟩ := exists_eq_pairPoint x
  obtain ⟨⟨a, b⟩, h3⟩ := pairPoint_surjective
    (mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x u)
  let S : ℝ := (1 - s) * T + s * T'
  have hS : T ≤ S := by
    simp only [S]
    nlinarith [hs.1]
  have h4 : pairPoint (I * a, S * (I * b)) ∈ (ℝ ∙ x.1) := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ x.1), ← range_mvfderiv_subtypeVal (n := 3)]
    rintro _ ⟨v, rfl⟩
    obtain ⟨⟨c, d⟩, h5⟩ := pairPoint_surjective
      (mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x v)
    have h6 := hker v
    rw [extDeriv_toricForm_apply T h3.symm h5.symm, extDeriv_toricForm_apply T' h3.symm h5.symm,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_zero_iff,
      or_iff_left Real.pi_ne_zero] at h6
    refine (congrArg (inner ℝ · _) h5.symm).trans ((inner_pairPoint ..).trans (Eq.trans ?_ h6))
    simp [S]
    ring
  obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 h4
  rw [h1, ← map_smul, pairPoint_injective.eq_iff, Prod.smul_mk, Prod.mk.injEq,
    real_smul, real_smul] at hl
  have hS0 : 0 < S := hT.trans_le hS
  have hS' : (S : ℂ) ≠ 0 := ofReal_ne_zero.2 hS0.ne'
  obtain rfl : a = -(l * I * z) := by
    linear_combination I * hl.1 + a * I_sq
  obtain rfl : b = -(l * I * w / S) := by
    refine mul_left_cancel₀ hS' ?_
    field_simp
    linear_combination I * hl.2 + S * b * I_sq
  have h5 (R : ℝ) : toricForm R x ![u] = -(l / (2 * π)) * (‖z‖ ^ 2 + R / S * ‖w‖ ^ 2) := by
    rw [toricForm_apply R h1 h3.symm, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp
    field_simp
    ring
  have h6 : (1 - s) * toricForm T x ![u] + s * toricForm T' x ![u] = -(l / (2 * π)) := by
    have h7 : (1 - s) * (T / S) + s * (T' / S) = 1 := by
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_self hS0.ne']
    rw [h5, h5]
    linear_combination -(l / (2 * π)) * h2 - l / (2 * π) * ‖w‖ ^ 2 * h7
  have h7 : l ≠ 0 := by
    rintro rfl
    refine hu (injective_mvfderiv_subtypeVal_sphere (n := 3) x ?_)
    rw [← h3, map_zero]
    simp only [ofReal_zero, zero_mul, neg_zero, zero_div]
    exact map_zero pairPoint
  rw [mem_image_sphereLine_iff hT h1, not_lt] at hx
  have h8 : ‖w‖ ^ 2 / S ≤ 3 / 4 / T := by gcongr; nlinarith
  have h9 : -(l / (2 * π)) ≠ 0 := neg_ne_zero.2 (div_ne_zero h7 (by positivity))
  have h10 : (toricForm T' x ![u] - toricForm T x ![u]) * -(l / (2 * π)) =
      (T' - T) * (‖w‖ ^ 2 / S) * (-(l / (2 * π))) ^ 2 := by
    rw [h5, h5]
    ring
  refine h6 ▸ ⟨h9, h10 ▸ ⟨by have := sub_nonneg.2 hT'; positivity, ?_⟩⟩
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h8 (sub_nonneg.2 hT')).trans_eq ?_
  ring

end SeibergWitten.HeegaardPlug
