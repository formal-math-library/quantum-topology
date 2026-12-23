/-
Disjoint lifted curves advance by dependent vectors.
-/
import Canon.Lemmas.Skein.Punctured.Basic
import Canon.Lemmas.Brouwer.FixedPoint

/-!
# Disjoint lifted curves advance by dependent vectors

Two disjoint simple closed curves of the once-punctured torus have lifts to the plane which
advance by linearly dependent integer vectors: were the vectors independent, the lifts would be
bounded perturbations of two transverse straight lines, and would meet by Brouwer's fixed point
theorem.  For primitive vectors dependence means equality up to sign.

## Main results

* `Skein.Punctured.exists_eq_of_periodic_sub_smul`: two curves of the plane at bounded distance
  from two transverse straight lines meet.
* `Skein.Punctured.det_eq_zero_of_isPMulti`: disjoint lifted curves advance by dependent vectors.
* `Skein.Punctured.eq_or_eq_neg_of_det_eq_zero`: dependent primitive integer vectors are equal
  or opposite.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The difference between a lifted closed curve and the straight line of its advance is a
continuous function of period one. -/
theorem IsPLoop.periodic_sub_smul {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    Function.Periodic (fun s => c s - s • ((w.1 : ℝ), (w.2 : ℝ))) 1 := by
  intro s
  simp only [hc.2.1 s, add_smul, one_smul]
  abel

/-- Two curves of the plane which differ from the straight lines `s ↦ s • a` and `s ↦ s • b` by
continuous functions of period one meet, if `a` and `b` are linearly independent: the map
`(s, s') ↦ c s - c' s'` is a bounded perturbation of a linear isomorphism, so it vanishes
somewhere by Brouwer's fixed point theorem. -/
theorem exists_eq_of_periodic_sub_smul {c c' : ℝ → ℝ × ℝ} {a b : ℝ × ℝ}
    (hc : Continuous c) (hc' : Continuous c')
    (hp : Function.Periodic (fun s => c s - s • a) 1)
    (hp' : Function.Periodic (fun s => c' s - s • b) 1)
    (hD : a.1 * b.2 - a.2 * b.1 ≠ 0) : ∃ s s', c s = c' s' := by
  set p : ℝ → ℝ × ℝ := fun s => c s - s • a with hpdef
  set p' : ℝ → ℝ × ℝ := fun s => c' s - s • b with hp'def
  have hpc : Continuous p := by fun_prop
  have hpc' : Continuous p' := by fun_prop
  -- the solution of `s • a - s' • b = y.2 - y.1`, as a complex number
  set ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun y =>
    (((y.2.1 - y.1.1) * b.2 - (y.2.2 - y.1.2) * b.1) / (a.1 * b.2 - a.2 * b.1) : ℝ) +
      (((y.2.1 - y.1.1) * a.2 - (y.2.2 - y.1.2) * a.1) / (a.1 * b.2 - a.2 * b.1) : ℝ) *
        Complex.I with hψdef
  have hψ : Continuous ψ := by fun_prop
  have hK : IsCompact (range p ×ˢ range p') :=
    (hp.compact_of_continuous one_ne_zero hpc).prod (hp'.compact_of_continuous one_ne_zero hpc')
  obtain ⟨R, hR⟩ := (hK.image hψ).isBounded.exists_norm_le
  set ρ : ℝ := max R 1
  have hρ : 0 < ρ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbound : ∀ s s', ‖ψ (p s, p' s')‖ ≤ ρ := fun s s' =>
    (hR _ (mem_image_of_mem ψ (mk_mem_prod (mem_range_self s) (mem_range_self s')))).trans
      (le_max_left _ _)
  set F : ℂ → ℂ := fun z => ρ⁻¹ • ψ (p (ρ * z.re), p' (ρ * z.im)) with hFdef
  have hF : Continuous F := by fun_prop
  have hmaps : MapsTo F (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
    intro z _
    rw [mem_closedBall_zero_iff, hFdef, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_le_iff₀ hρ, mul_one]
    exact hbound _ _
  obtain ⟨z, -, hz⟩ := Brouwer.exists_fixedPoint_closedBall hF.continuousOn hmaps
  refine ⟨ρ * z.re, ρ * z.im, ?_⟩
  have hz' : ψ (p (ρ * z.re), p' (ρ * z.im)) = ρ • z :=
    calc ψ (p (ρ * z.re), p' (ρ * z.im)) = ρ • F z := by
          simp only [hFdef]
          rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      _ = ρ • z := by rw [hz]
  have hre := congrArg Complex.re hz'
  have him := congrArg Complex.im hz'
  simp only [hψdef, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hre him
  rw [div_eq_iff hD] at hre him
  set s := ρ * z.re
  set s' := ρ * z.im
  have h1 : s * a.1 - s' * b.1 = (p' s').1 - (p s).1 :=
    mul_right_cancel₀ hD (by linear_combination (-a.1) * hre + b.1 * him)
  have h2 : s * a.2 - s' * b.2 = (p' s').2 - (p s).2 :=
    mul_right_cancel₀ hD (by linear_combination (-a.2) * hre + b.2 * him)
  have e1 : c s = p s + s • a := by simp [hpdef]
  have e2 : c' s' = p' s' + s' • b := by simp [hp'def]
  rw [e1, e2]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith

/-- Two disjoint lifted simple closed curves advance by linearly dependent vectors: otherwise
the map `(s, s') ↦ c s - c' s'` is a bounded perturbation of a linear isomorphism, hence onto. -/
theorem det_eq_zero_of_isPMulti {c c' : ℝ → ℝ × ℝ} {w w' : ℤ × ℤ} (h : IsPMulti ![c, c'])
    (hc : IsPLoop c w) (hc' : IsPLoop c' w') : w.1 * w'.2 - w.2 * w'.1 = 0 := by
  by_contra hD
  have hD' : ((w.1 : ℝ), (w.2 : ℝ)).1 * ((w'.1 : ℝ), (w'.2 : ℝ)).2 -
      ((w.1 : ℝ), (w.2 : ℝ)).2 * ((w'.1 : ℝ), (w'.2 : ℝ)).1 ≠ 0 := by
    simp only
    exact_mod_cast hD
  obtain ⟨s, s', hss⟩ := exists_eq_of_periodic_sub_smul hc.1.continuous hc'.1.continuous
    hc.periodic_sub_smul hc'.periodic_sub_smul hD'
  have := h.2 0 1 s s' (by simp [hss])
  exact zero_ne_one this

/-- Two pairs of coprime integers with vanishing determinant are equal or opposite. -/
theorem eq_or_eq_neg_of_det_eq_zero {u v : ℤ × ℤ} (hu : IsCoprime u.1 u.2)
    (hv : IsCoprime v.1 v.2) (h : u.1 * v.2 - u.2 * v.1 = 0) : u = v ∨ u = -v := by
  obtain ⟨x, y, hxy⟩ := hu
  obtain ⟨x', y', hxy'⟩ := hv
  have e1 : (x * v.1 + y * v.2) * u.1 = v.1 := by linear_combination v.1 * hxy + y * h
  have e2 : (x * v.1 + y * v.2) * u.2 = v.2 := by linear_combination v.2 * hxy - x * h
  have e3 : (x' * u.1 + y' * u.2) * v.1 = u.1 := by linear_combination u.1 * hxy' - y' * h
  have e4 : (x' * u.1 + y' * u.2) * v.2 = u.2 := by linear_combination u.2 * hxy' + x' * h
  have ht : (x * v.1 + y * v.2) * (x' * u.1 + y' * u.2) = 1 := by
    linear_combination (1 - (x * v.1 + y * v.2) * (x' * u.1 + y' * u.2)) * hxy' +
      (x * v.1 + y * v.2) * x' * e3 + (x * v.1 + y * v.2) * y' * e4 + x' * e1 + y' * e2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one ht with ht1 | ht1
  · left
    rw [ht1, one_mul] at e1 e2
    exact Prod.ext e1 e2
  · right
    rw [ht1] at e1 e2
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_neg]
      linarith
    · simp only [Prod.snd_neg]
      linarith

end Skein.Punctured
