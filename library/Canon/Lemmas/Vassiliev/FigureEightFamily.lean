/-
The figure-eight curve as a one-component curve with one marked double point, and the family that
separates its two branches as a family over `ℝ ^ 1`.
-/
import Canon.Lemmas.Vassiliev.FigureEightCurve
import Canon.Lemmas.Knot.SingularCurves

/-!
# The figure-eight family over `Fin 1 → ℝ`

The facts of `Canon.Lemmas.Vassiliev.FigureEightCurve` about the curves
`t ↦ (cos t, sin 2t, u sin t)`, restated for the family indexed by `u : Fin 1 → ℝ` with one
component, in the shape in which the conditions on a singular link with one double point and on a
family unfolding it are written: points of the circle are pairs `(i, t) : Fin 1 × ℝ`, and two of
them are the same point when the first entries agree and the second entries differ by an integer
multiple of `2π`.

## Main definitions

* `Vassiliev.figureEightFamily u i t = (cos t, sin 2t, u 0 * sin t)`.
* `Vassiliev.figureEightBranch j b`: the two parameters `π/2` (for `true`) and `3π/2` (for
  `false`) of the double point of the figure-eight curve.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Vassiliev

/-- The family `t ↦ (cos t, sin 2t, u sin t)` as a family of one-component curves indexed by
`u : Fin 1 → ℝ`. -/
def figureEightFamily (u : Fin 1 → ℝ) (_ : Fin 1) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  figureEight (u 0) t

/-- The two parameters of the double point of the figure-eight curve: `π/2` for `true` and
`3π/2` for `false`. -/
def figureEightBranch (_ : Fin 1) (b : Bool) : Fin 1 × ℝ :=
  (0, if b then Real.pi / 2 else 3 * Real.pi / 2)

theorem figureEightFamily_apply (u : Fin 1 → ℝ) (i : Fin 1) (t : ℝ) :
    figureEightFamily u i t = figureEight (u 0) t := rfl

theorem figureEightBranch_true (j : Fin 1) : figureEightBranch j true = (0, Real.pi / 2) := rfl

theorem figureEightBranch_false (j : Fin 1) :
    figureEightBranch j false = (0, 3 * Real.pi / 2) := rfl

/-- The family is smooth in the two variables together. -/
theorem contDiff_figureEightFamily (i : Fin 1) :
    ContDiff ℝ ∞ fun x : (Fin 1 → ℝ) × ℝ => figureEightFamily x.1 i x.2 := by
  have h0 : ContDiff ℝ ∞ fun u : Fin 1 → ℝ => u 0 := contDiff_apply ℝ ℝ (0 : Fin 1)
  have h1 : ContDiff ℝ ∞ fun x : (Fin 1 → ℝ) × ℝ => x.1 0 := h0.comp contDiff_fst
  have h : ContDiff ℝ ∞ fun x : (Fin 1 → ℝ) × ℝ => (x.1 0, x.2) := h1.prodMk contDiff_snd
  have h2 : ContDiff ℝ ∞ ((fun p : ℝ × ℝ => figureEight p.1 p.2) ∘
      fun x : (Fin 1 → ℝ) × ℝ => (x.1 0, x.2)) := contDiff_figureEight.comp h
  exact h2

/-- The family is smooth in the two variables together, as a map of manifolds. -/
theorem contMDiff_figureEightFamily (i : Fin 1) :
    ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun x : (Fin 1 → ℝ) × ℝ => figureEightFamily x.1 i x.2 :=
  Knot.contMDiff_pi_prod_iff_contDiff.2 (contDiff_figureEightFamily i)

/-- Each curve of the family is smooth, as a map of manifolds. -/
theorem contMDiff_figureEightFamily_right (u : Fin 1 → ℝ) (i : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (figureEightFamily u i) :=
  (contDiff_figureEight_right (u 0)).contMDiff

/-- The velocity of a curve of the family vanishes nowhere. -/
theorem deriv_figureEightFamily_ne_zero (u : Fin 1 → ℝ) (i : Fin 1) (t : ℝ) :
    deriv (figureEightFamily u i) t ≠ 0 :=
  deriv_figureEight_ne_zero (u 0) t

/-- The differential of a curve of the family vanishes nowhere. -/
theorem mfderiv_figureEightFamily_ne_zero (u : Fin 1 → ℝ) (i : Fin 1) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (figureEightFamily u i) t ≠ 0 := by
  intro h
  apply deriv_figureEightFamily_ne_zero u i t
  rw [← Knot.mfderiv_apply_one_eq_deriv, h]
  rfl

/-- The coincidences of the curve `figureEightFamily u`: two parameter points have the same image
exactly when they are the same point of the circle, or `u 0 = 0` and they are the two parameters
of the double point, in either order. -/
theorem figureEightFamily_eq_iff (u : Fin 1 → ℝ) (p q : Fin 1 × ℝ) :
    figureEightFamily u p.1 p.2 = figureEightFamily u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ j b, u j = 0 ∧
          (p.1 = (figureEightBranch j b).1 ∧
            ∃ m : ℤ, p.2 - (figureEightBranch j b).2 = m * (2 * Real.pi)) ∧
          (q.1 = (figureEightBranch j !b).1 ∧
            ∃ m : ℤ, q.2 - (figureEightBranch j !b).2 = m * (2 * Real.pi)) := by
  rw [figureEightFamily_apply, figureEightFamily_apply, figureEight_eq_iff]
  constructor
  · rintro (h | ⟨hu, ⟨k, l, hk, hl⟩ | ⟨k, l, hk, hl⟩⟩)
    · exact Or.inl ⟨Subsingleton.elim _ _, h⟩
    · exact Or.inr ⟨0, true, hu, ⟨Subsingleton.elim _ _, k, hk⟩, ⟨Subsingleton.elim _ _, l, hl⟩⟩
    · exact Or.inr ⟨0, false, hu, ⟨Subsingleton.elim _ _, k, hk⟩, ⟨Subsingleton.elim _ _, l, hl⟩⟩
  · rintro (⟨-, h⟩ | ⟨j, b, hu, ⟨-, k, hk⟩, ⟨-, l, hl⟩⟩)
    · exact Or.inl h
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      cases b
      · exact Or.inr ⟨hu, Or.inr ⟨k, l, hk, hl⟩⟩
      · exact Or.inr ⟨hu, Or.inl ⟨k, l, hk, hl⟩⟩

/-- The coincidences of the figure-eight curve: two parameter points have the same image exactly
when they are the same point of the circle or the two parameters of the double point. -/
theorem figureEightFamily_zero_eq_iff (p q : Fin 1 × ℝ) :
    figureEightFamily 0 p.1 p.2 = figureEightFamily 0 q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ j b,
          (p.1 = (figureEightBranch j b).1 ∧
            ∃ m : ℤ, p.2 - (figureEightBranch j b).2 = m * (2 * Real.pi)) ∧
          (q.1 = (figureEightBranch j !b).1 ∧
            ∃ m : ℤ, q.2 - (figureEightBranch j !b).2 = m * (2 * Real.pi)) := by
  rw [figureEightFamily_eq_iff]
  constructor
  · rintro (h | ⟨j, b, -, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, b, h⟩
  · rintro (h | ⟨j, b, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, b, rfl, h⟩

/-- The two parameters of the double point are different points of the circle. -/
theorem figureEightBranch_injective (j : Fin 1) (b : Bool) (j' : Fin 1) (b' : Bool)
    (h : (figureEightBranch j b).1 = (figureEightBranch j' b').1 ∧
      ∃ m : ℤ, (figureEightBranch j b).2 - (figureEightBranch j' b').2 = m * (2 * Real.pi)) :
    j = j' ∧ b = b' := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  obtain ⟨-, m, hm⟩ := h
  have hpi := Real.pi_pos
  cases b <;> cases b'
  · rfl
  · exfalso
    simp only [figureEightBranch, if_true, Bool.false_eq_true, if_false] at hm
    have h1 : (1 : ℝ) = 2 * m := by
      have h2 : Real.pi * 1 = Real.pi * (2 * m) := by linarith
      exact mul_left_cancel₀ hpi.ne' h2
    have h3 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega
  · exfalso
    simp only [figureEightBranch, if_true, Bool.false_eq_true, if_false] at hm
    have h1 : (-1 : ℝ) = 2 * m := by
      have h2 : Real.pi * (-1) = Real.pi * (2 * m) := by linarith
      exact mul_left_cancel₀ hpi.ne' h2
    have h3 : (-1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega
  · rfl

/-- The derivative of the family in the direction of the parameter `u` at a fixed point of the
circle. -/
theorem deriv_figureEight_left (u t : ℝ) :
    deriv (fun v => figureEight v t) u = !₂[0, 0, Real.sin t] :=
  (hasDerivAt_figureEight_left u t).deriv

/-- Three vectors of `ℝ³` of the shape `(-1, -2, 0)`, `(1, -2, 0)`, `(0, 0, c)` with `c ≠ 0` are
linearly independent. -/
theorem linearIndependent_figureEight_frame {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ ![(!₂[-1, -2, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, -2, 0], !₂[0, 0, c]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun (congrArg WithLp.ofLp hg) 0
  have h1 := congrFun (congrArg WithLp.ofLp hg) 1
  have h2 := congrFun (congrArg WithLp.ofLp hg) 2
  simp [Fin.sum_univ_three] at h0 h1 h2
  have hg2 : g 2 = 0 := by
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd h2 hc
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- The velocities of the two branches of a curve of the family at the two parameters of the
double point are linearly independent. -/
theorem linearIndependent_figureEightFamily (u : Fin 1 → ℝ) (j : Fin 1) :
    LinearIndependent ℝ
      ![deriv (figureEightFamily u (figureEightBranch j true).1) (figureEightBranch j true).2,
        deriv (figureEightFamily u (figureEightBranch j false).1) (figureEightBranch j false).2] := by
  have h : deriv (figureEightFamily u (figureEightBranch j true).1) (figureEightBranch j true).2
      = !₂[-1, -2, 0] := deriv_figureEight_pi_div_two (u 0)
  have h' : deriv (figureEightFamily u (figureEightBranch j false).1) (figureEightBranch j false).2
      = !₂[1, -2, 0] := deriv_figureEight_three_pi_div_two (u 0)
  rw [h, h']
  have h3 := linearIndependent_figureEight_frame one_ne_zero
  have h4 := h3.comp (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc_injective 2)
  convert h4 using 1
  ext i
  fin_cases i <;> rfl

/-- On the wall: the velocities of the two branches of a curve of the family at the two
parameters of the double point, and the difference of the velocities of these two points as the
parameter `u` varies, are linearly independent. -/
theorem linearIndependent_figureEightFamily_wall (u : Fin 1 → ℝ) (j : Fin 1) :
    LinearIndependent ℝ
      ![deriv (figureEightFamily u (figureEightBranch j true).1) (figureEightBranch j true).2,
        deriv (figureEightFamily u (figureEightBranch j false).1) (figureEightBranch j false).2,
        deriv (fun s => figureEightFamily (Function.update u j s) (figureEightBranch j true).1
            (figureEightBranch j true).2) 0 -
          deriv (fun s => figureEightFamily (Function.update u j s) (figureEightBranch j false).1
            (figureEightBranch j false).2) 0] := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have h : deriv (figureEightFamily u (figureEightBranch 0 true).1) (figureEightBranch 0 true).2
      = !₂[-1, -2, 0] := deriv_figureEight_pi_div_two (u 0)
  have h' : deriv (figureEightFamily u (figureEightBranch 0 false).1) (figureEightBranch 0 false).2
      = !₂[1, -2, 0] := deriv_figureEight_three_pi_div_two (u 0)
  have e1 : (fun s => figureEightFamily (Function.update u 0 s) (figureEightBranch 0 true).1
      (figureEightBranch 0 true).2) = fun s => figureEight s (Real.pi / 2) := by
    funext s
    simp [figureEightFamily, figureEightBranch]
  have e2 : (fun s => figureEightFamily (Function.update u 0 s) (figureEightBranch 0 false).1
      (figureEightBranch 0 false).2) = fun s => figureEight s (3 * Real.pi / 2) := by
    funext s
    simp [figureEightFamily, figureEightBranch]
  have hs : Real.sin (3 * Real.pi / 2) = -1 := by
    have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]
  have hw : deriv (fun s => figureEight s (Real.pi / 2)) 0 -
      deriv (fun s => figureEight s (3 * Real.pi / 2)) 0 = !₂[0, 0, 2] := by
    rw [deriv_figureEight_left, deriv_figureEight_left, Real.sin_pi_div_two, hs]
    ext i
    fin_cases i
    · simp
    · simp
    · change (1 : ℝ) - (-1) = 2
      norm_num
  rw [h, h', e1, e2, hw]
  exact linearIndependent_figureEight_frame two_ne_zero

end Vassiliev
