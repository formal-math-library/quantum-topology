import Canon.Lemmas.Published5.PathCoefficient
import Canon.Published5.PathHolonomy
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The holonomy of a path as a function of its end

The terms of the holonomy `Published5.pathHolonomy` of the formal Knizhnik–Zamolodchikov connection
along a path, the differential equation that it satisfies when the end of the path moves along it,
and its value for two points.

## Main results

* `Published5.component_pathHolonomy`: the terms, for a part of a path.
* `Published5.hasDerivAt_pathHolonomy`: the differential equation.
* `Published5.component_pathHolonomy_two`, `Published5.pathHolonomy_two`,
  `Published5.pathHolonomy_lineMap_two`: the value for two points.
-/

namespace Published5

open StrandChord GradedCompletion

variable {n : ℕ}

/-- The terms of the holonomy are those of the series of iterated integrals in the opposite
algebra. -/
theorem component_pathHolonomy (c : ℝ → Fin n → ℂ) (m : ℕ) :
    component (ChordAlgebra.degreePart ℂ (Fin n)) m (pathHolonomy n c) =
      MulOpposite.unop (KZ.seriesTerm (KZ.pullbackCoeff n c)
        (fun p => MulOpposite.op (ChordAlgebra.of ℂ (Fin n) (Diagram.chord p.1.1 p.1.2)))
        0 1 m) := by
  rw [component_apply, pathHolonomy, PowerSeries.coeff_mk]

/-- The terms of the holonomy along the part of a path up to the time `t` are those of the series of
iterated integrals up to `t`, in the opposite algebra. -/
theorem component_pathHolonomy_comp_mul_left (c : ℝ → Fin n → ℂ) (t : ℝ) (m : ℕ) :
    component (ChordAlgebra.degreePart ℂ (Fin n)) m (pathHolonomy n fun s => c (t * s)) =
      MulOpposite.unop (KZ.seriesTerm (KZ.pullbackCoeff n c)
        (fun p => MulOpposite.op (ChordAlgebra.of ℂ (Fin n) (Diagram.chord p.1.1 p.1.2)))
        0 t m) := by
  rw [component_pathHolonomy, KZ.seriesTerm_pullbackCoeff_comp_mul_left]

/-- The term of degree zero of the holonomy is `1`. -/
theorem component_zero_pathHolonomy (c : ℝ → Fin n → ℂ) :
    component (ChordAlgebra.degreePart ℂ (Fin n)) 0 (pathHolonomy n c) = 1 := by
  rw [component_pathHolonomy]
  simp [KZ.seriesTerm, KZ.iteratedIntegral]

/-- Points that move together have the holonomy `1`. -/
theorem pathHolonomy_eq_one {c : ℝ → Fin n → ℂ} (h : ∀ s j k, c s j - c s k = c 0 j - c 0 k) :
    pathHolonomy n c = 1 := by
  have h0 : ∀ p s, KZ.pullbackCoeff n c p s = 0 := fun p s => by
    have h1 : deriv c s p.1.1 - deriv c s p.1.2 = 0 := by
      by_cases hc : DifferentiableAt ℝ c s
      · have h2 := (hasDerivAt_pi.1 hc.hasDerivAt p.1.1).sub (hasDerivAt_pi.1 hc.hasDerivAt p.1.2)
        refine h2.unique ((hasDerivAt_const s (c 0 p.1.1 - c 0 p.1.2)).congr_of_eventuallyEq ?_)
        exact .of_forall fun t => h t p.1.1 p.1.2
      · rw [deriv_zero_of_not_differentiableAt hc, Pi.zero_apply, Pi.zero_apply, sub_zero]
    rw [KZ.pullbackCoeff, h1, zero_div, mul_zero]
  refine GradedCompletion.ext fun m => ?_
  cases m with
  | zero => rw [component_zero_pathHolonomy, component_one, if_pos rfl]
  | succ m =>
    rw [component_pathHolonomy, component_one, if_neg m.succ_ne_zero]
    simp [KZ.seriesTerm, KZ.iteratedIntegral, h0]

/-- **The differential equation.** While the points stay distinct, the holonomy along the part of a
smooth path up to the time `t` is a solution of the formal Knizhnik–Zamolodchikov equation. -/
theorem hasDerivAt_pathHolonomy {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ 1 c) {t : ℝ}
    (ht : ∀ s ∈ Set.uIcc 0 t, Function.Injective (c s)) (m : ℕ)
    (φ : Module.Dual ℂ (ChordAlgebra ℂ (Fin n))) :
    HasDerivAt (fun t => φ (component (ChordAlgebra.degreePart ℂ (Fin n)) (m + 1)
        (pathHolonomy n fun s => c (t * s))))
      (∑ p, KZ.pullbackCoeff n c p t * φ (ChordAlgebra.of ℂ (Fin n) (Diagram.chord p.1.1 p.1.2) *
          component (ChordAlgebra.degreePart ℂ (Fin n)) m
            (pathHolonomy n fun s => c (t * s)))) t := by
  simp only [component_pathHolonomy_comp_mul_left]
  exact KZ.hasDerivAt_seriesTerm_pullbackCoeff hc ht
    (fun p => MulOpposite.op (ChordAlgebra.of ℂ (Fin n) (Diagram.chord p.1.1 p.1.2)))
    (φ ∘ₗ (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap) m

/-- The term of degree `m` of the holonomy of two points, from a primitive of the coefficient of the
form. -/
theorem component_pathHolonomy_two {c : ℝ → Fin 2 → ℂ} {G : ℝ → ℂ}
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (KZ.pullbackCoeff 2 c ⟨(0, 1), by decide⟩ s) s)
    (hc : ContinuousOn (KZ.pullbackCoeff 2 c ⟨(0, 1), by decide⟩) (Set.Icc 0 1)) (m : ℕ) :
    component (ChordAlgebra.degreePart ℂ (Fin 2)) m (pathHolonomy 2 c) =
      ((G 1 - G 0) ^ m / m.factorial) • ChordAlgebra.of ℂ (Fin 2) (Diagram.chord 0 1) ^ m := by
  rw [component_pathHolonomy, KZ.seriesTerm_pullbackCoeff_two hG hc]
  rfl

/-- **Two points.** The holonomy of two points is an exponential of a multiple of the chord: the
multiple is the integral of the coefficient of the form. -/
theorem pathHolonomy_two {c : ℝ → Fin 2 → ℂ} {G : ℝ → ℂ}
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (KZ.pullbackCoeff 2 c ⟨(0, 1), by decide⟩ s) s)
    (hc : ContinuousOn (KZ.pullbackCoeff 2 c ⟨(0, 1), by decide⟩) (Set.Icc 0 1)) :
    pathHolonomy 2 c =
      exp ((G 1 - G 0) • CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord (0 : Fin 2) 1)) := by
  refine GradedCompletion.ext fun m => ?_
  have e : CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord (0 : Fin 2) 1) =
      ofHomogeneous (ChordAlgebra.degreePart ℂ (Fin 2)) 1
        ⟨_, ChordAlgebra.of_chord_mem_degreePart ℂ 0 1⟩ := by
    refine GradedCompletion.ext fun d => ?_
    rw [CompletedChordAlgebra.component_ofDiagram, component_ofHomogeneous, Diagram.degree_chord]
  rw [component_pathHolonomy_two hG hc, e, ← map_smul, component_exp_ofHomogeneous_one,
    SetLike.val_smul, smul_pow, smul_smul, map_inv₀, map_natCast, div_eq_inv_mul]

/-- Two points that move along a line: the multiple of the chord is the logarithm of the quotient of
their differences, divided by `2πi`, while the difference does not turn by a half-turn. -/
theorem pathHolonomy_lineMap_two {z w : Fin 2 → ℂ} (hz : z 0 ≠ z 1)
    (hr : (w 0 - w 1) / (z 0 - z 1) ∈ Complex.slitPlane) :
    pathHolonomy 2 (fun t => AffineMap.lineMap z w t) = exp (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      Complex.log ((w 0 - w 1) / (z 0 - z 1))) •
        CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord (0 : Fin 2) 1)) := by
  set r := (w 0 - w 1) / (z 0 - z 1)
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 + (s : ℂ) * (r - 1) ∈ Complex.slitPlane := by
    intro s hs
    have h := Complex.starConvex_one_slitPlane.add_smul_mem (y := r - 1)
      (by rwa [add_sub_cancel]) hs.1 hs.2
    rwa [Complex.real_smul] at h
  have hf : KZ.pullbackCoeff 2 (fun t => AffineMap.lineMap z w t) ⟨(0, 1), by decide⟩ =
      fun s : ℝ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((r - 1) / (1 + s * (r - 1))) := by
    funext s
    have hd : z 0 - z 1 ≠ 0 := sub_ne_zero.2 hz
    have hw : w 0 - w 1 = r * (z 0 - z 1) := (div_mul_cancel₀ _ hd).symm
    rw [KZ.pullbackCoeff, (AffineMap.hasDerivAt_lineMap (a := z) (b := w) (x := s)).deriv,
      AffineMap.lineMap_apply_module']
    congr 1
    have h1 : (w - z) 0 - (w - z) 1 = (r - 1) * (z 0 - z 1) := by
      rw [sub_mul, ← hw, Pi.sub_apply, Pi.sub_apply]
      ring
    have h2 : (s • (w - z) + z) 0 - (s • (w - z) + z) 1 = (1 + s * (r - 1)) * (z 0 - z 1) := by
      rw [add_mul, mul_assoc, ← h1, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        Complex.real_smul, Complex.real_smul]
      ring
    rw [h1, h2, mul_div_mul_right _ _ hd]
  rw [pathHolonomy_two (G := fun s : ℝ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    Complex.log (1 + s * (r - 1))) (fun s hs => ?_) ?_]
  · simp
  · rw [hf]
    exact continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun s hs =>
      Complex.slitPlane_ne_zero (hseg s hs))
  · have h1 : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * (r - 1)) (r - 1) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (r - 1)).const_add 1
    rw [hf]
    exact (h1.clog_real (hseg s hs)).const_mul _

end Published5
