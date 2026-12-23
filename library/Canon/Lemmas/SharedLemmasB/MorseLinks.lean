import Canon.Lemmas.Tangle.SkeletonLink
import Canon.Tangle.Morse
import Canon.Topology.Knot.Invariant.Basic
import Canon.Topology.Knot.Kontsevich.Tangle
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Morse links and Morse tangles without arcs

That the height has only non-degenerate critical points is defined for links of circles in space,
`ParametrizedLink.IsMorse`, and for tangles in a box, `TangleB.IsMorse`. A tangle without arcs is
a link in its box, and the two conditions agree on it; as every link becomes one after shrinking
and moving, each of the two notions gives back the other.

## Main results

* `SharedLemmasB.MorseLinks.isMorse_toTangleB_iff`: on links in a box the two conditions agree.
* `SharedLemmasB.MorseLinks.exists_isMorse_iff`: every link, shrunk and moved, is a tangle without
  arcs, and is a Morse tangle exactly when it was a Morse link.
-/

open Set
open scoped ContDiff

namespace SharedLemmasB.MorseLinks

variable {n : ℕ}

/-- Changing the speed and the scale of a function and adding a constant keeps the critical points
and which of them are non-degenerate. -/
theorem deriv_deriv_scaled {f : ℝ → ℝ} {c r b : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) (s : ℝ) :
    (deriv (fun t => r * f (c * t) + b) s = 0 ↔ deriv f (c * s) = 0) ∧
      (deriv (deriv fun t => r * f (c * t) + b) s = 0 ↔ deriv (deriv f) (c * s) = 0) := by
  have h : (deriv fun t => r * f (c * t) + b) = fun t => r * (c * deriv f (c * t)) := by
    funext t
    rw [deriv_add_const, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have h' : deriv (fun t => r * (c * deriv f (c * t))) s =
      r * (c * (c * deriv (deriv f) (c * s))) := by
    rw [deriv_const_mul_field, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  rw [h, h']
  simp [hc, hr]

/-- A link in a box is a Morse tangle, as a tangle without arcs, exactly when it is a Morse
link. -/
theorem isMorse_toTangleB_iff (T : Tangle (TangleSkeleton.ofLink n)) :
    T.toTangleB.IsMorse ↔ T.toParametrizedLink.IsMorse := by
  have key : ∀ (i : Fin n) (s : ℝ), T.toTangleB.circleHeight i s =
      1 * T.circ i (Circle.exp (2 * Real.pi * s)) 2 + 0 := fun i s => by
    rw [one_mul, add_zero]
    rfl
  have hd := fun (i : Fin n) (s : ℝ) => deriv_deriv_scaled
    (f := fun θ => T.circ i (Circle.exp θ) 2) (b := 0) Real.two_pi_pos.ne' one_ne_zero s
  simp only [← key] at hd
  constructor
  · intro h i θ _ h0
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := mul_div_cancel₀ θ Real.two_pi_pos.ne'
    have h1 := hd i (θ / (2 * Real.pi))
    rw [e] at h1
    exact fun h2 => h.2 i (θ / (2 * Real.pi)) (h1.1.2 h0) (h1.2.2 h2)
  · intro h
    exact ⟨fun i => i.elim0, fun i s h0 h2 =>
      h i (2 * Real.pi * s) (mem_univ _) ((hd i s).1.1 h0) ((hd i s).2.1 h2)⟩

/-- Every link, shrunk by a factor and moved, lies in a box and is there a tangle without arcs; it
is a Morse tangle exactly when the link one started from is a Morse link. -/
theorem exists_isMorse_iff (L : ParametrizedLink n) :
    ∃ (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (T : TangleB 0 n), 0 < r ∧
      (∀ i t, T.circle i t =
        TangleB.tripleOfEuclid (r • L.toFun (i, Circle.exp (2 * Real.pi * t)) + v)) ∧
      (T.IsMorse ↔ L.IsMorse) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i t, ‖L.toFun (i, Circle.exp t)‖ ≤ M := by
    have hc : Continuous fun p : Fin n × ℝ => L.toFun (p.1, Circle.exp p.2) :=
      continuous_prod_of_discrete_left.2 fun i => (L.contDiff' i).continuous
    obtain ⟨M, hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ))
      (b := 2 * Real.pi))).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨M, fun i t => ?_⟩
    have ht := toIcoMod_mem_Ico' Real.two_pi_pos t
    have e : Circle.exp (toIcoMod Real.two_pi_pos 0 t) = Circle.exp t := by
      rw [← self_sub_toIcoDiv_zsmul]
      exact Circle.periodic_exp.sub_zsmul_eq _
    exact e ▸ hM (i, toIcoMod Real.two_pi_pos 0 t) ⟨mem_univ _, ht.1, ht.2.le⟩
  have hM' : ∀ i z, ‖L.toFun (i, z)‖ ≤ |M| := fun i z =>
    (Circle.exp_arg z ▸ hM i (Complex.arg z)).trans (le_abs_self M)
  obtain ⟨r, hr, hk⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i z (k : Fin 3), |r * L.toFun (i, z) k| < 1 := by
    refine ⟨(|M| + 1)⁻¹, by positivity, fun i z k => ?_⟩
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_lt_one₀ (by positivity)]
    exact ((PiLp.norm_apply_le (L.toFun (i, z)) k).trans (hM' i z)).trans_lt (lt_add_one _)
  let T : Tangle (TangleSkeleton.ofLink n) :=
    { width := 2
      height := 2
      width_pos := two_pos
      height_pos := two_pos
      circ := fun i z => r • L.toFun (i, z) + !₂[1, 0, 1]
      arc := fun i => i.elim0
      circ_contDiff := fun i => ((L.contDiff' i).const_smul _).add contDiff_const
      arc_contDiff := fun i => i.elim0
      circ_deriv_ne_zero := fun i t h => by
        rw [deriv_add_const, deriv_fun_const_smul _
          ((L.contDiff' i).differentiable (by simp)).differentiableAt] at h
        exact (smul_eq_zero.1 h).elim hr.ne' (L.deriv_ne_zero' i t)
      arc_deriv_ne_zero := fun i => i.elim0
      injective := by
        rintro (p | ⟨i, _⟩) (q | ⟨i', _⟩) h
        · exact congrArg Sum.inl
            (L.injective' (smul_right_injective _ hr.ne' (add_right_cancel h)))
        · exact i'.elim0
        · exact i.elim0
        · exact i.elim0
      topX := fun i => i.elim0
      bottomX := fun i => i.elim0
      topX_strictMono := fun i => i.elim0
      bottomX_strictMono := fun i => i.elim0
      topX_mem := fun i => i.elim0
      bottomX_mem := fun i => i.elim0
      arc_end := fun i => i.elim0
      circ_mem := fun i z => by
        have h0 := abs_lt.1 (hk i z 0)
        have h1 := abs_lt.1 (hk i z 1)
        have h2 := abs_lt.1 (hk i z 2)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
      arc_mem := fun i => i.elim0 }
  refine ⟨_, !₂[1, 0, 1], T.toTangleB, hr, fun i t => rfl, (isMorse_toTangleB_iff T).trans ?_⟩
  have hd := fun (i : Fin n) (s : ℝ) => deriv_deriv_scaled
    (f := fun θ => L.toFun (i, Circle.exp θ) 2) (b := 1) one_ne_zero hr.ne' s
  simp only [one_mul] at hd
  have key : ∀ i, (fun θ => T.toParametrizedLink.toFun (i, Circle.exp θ) 2) =
      fun θ => r * L.toFun (i, Circle.exp θ) 2 + 1 := fun i => funext fun θ => by
    simp [T, Tangle.toParametrizedLink]
  constructor
  · intro h i θ hθ h0 h2
    have h' := h i θ hθ
    rw [key] at h'
    exact h' ((hd i θ).1.2 h0) ((hd i θ).2.2 h2)
  · intro h i θ hθ h0 h2
    rw [key] at h0 h2
    exact h i θ hθ ((hd i θ).1.1 h0) ((hd i θ).2.1 h2)

end SharedLemmasB.MorseLinks
