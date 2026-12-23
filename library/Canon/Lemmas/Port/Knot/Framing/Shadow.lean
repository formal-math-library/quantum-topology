import Canon.Lemmas.Port.Notions.Knot.Framed.Blackboard
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Framings of curves with immersed shadow

Along a curve with immersed vertical projection the velocity, the blackboard field and the
vertical vector form a basis, so every framing is deformed to the blackboard field turned by an
angle function, and only the number of turns of that function matters.
-/

noncomputable section

open scoped ContDiff
open Real

namespace Port

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {γ v : ℝ → E}

/-- A vertical component `c` and a component `b` along the blackboard field. -/
def normalField (γ : ℝ → E) (b c : ℝ → ℝ) (t : ℝ) : E :=
  b t • blackboardField γ t + c t • !₂[0, 0, 1]

/-- The blackboard field turned by the angle `θ` towards the vertical. -/
def turnedField (γ : ℝ → E) (θ : ℝ → ℝ) : ℝ → E :=
  normalField γ (fun t => cos (θ t)) fun t => sin (θ t)

/-- A smooth curve of period one with immersed vertical projection. -/
structure IsShadowImmersed (γ : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : Function.Periodic γ 1
  sq_pos : ∀ t, 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2

lemma Link.isShadowImmersed {L : Link} (h : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (i : Fin L.numComponents) : IsShadowImmersed (L.curve i) where
  smooth := L.smooth i
  periodic := L.periodic i
  sq_pos t := by
    have := h i t
    rw [L.deriv_shadow] at this
    by_contra hc
    refine this (Prod.ext ?_ ?_) <;> simp <;> nlinarith [sq_nonneg (deriv (L.curve i) t 0),
      sq_nonneg (deriv (L.curve i) t 1)]

namespace IsShadowImmersed

variable (hγ : IsShadowImmersed γ)
include hγ

lemma contDiff_deriv : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ.smooth).2

lemma periodic_deriv (t : ℝ) : deriv γ (t + 1) = deriv γ t := by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f t) (funext hγ.periodic)

lemma contDiff_normalField {b c : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      normalField γ (fun t => b (p.1, t)) (fun t => c (p.1, t)) p.2 := by
  have h := contDiff_euclidean.1 (hγ.contDiff_deriv.comp
    (contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := ∞)))
  refine (hb.smul (contDiff_euclidean.2 fun j => ?_)).add (hc.smul contDiff_const)
  have h0 := h 0
  have h1 := h 1
  fin_cases j <;> simp [blackboardField] <;>
    first | exact h1.neg | exact h0 | exact contDiff_const

lemma isFraming_normalField {b c : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hbp : Function.Periodic b 1) (hcp : Function.Periodic c 1)
    (hne : ∀ t, b t ≠ 0 ∨ c t ≠ 0) : IsFraming γ (normalField γ b c) where
  smooth := (hγ.contDiff_normalField (hb.comp contDiff_snd) (hc.comp contDiff_snd)).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  periodic t := by simp [normalField, blackboardField, hbp t, hcp t, hγ.periodic_deriv]
  ne_smul_deriv t a h := by
    have e0 := congrArg (fun x : E => x 0) h
    have e1 := congrArg (fun x : E => x 1) h
    have e2 := congrArg (fun x : E => x 2) h
    simp [normalField, blackboardField] at e0 e1 e2
    have ha : a * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) = 0 := by
      linear_combination -deriv γ t 0 * e0 - deriv γ t 1 * e1
    have hb0 : b t * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) = 0 := by
      linear_combination deriv γ t 0 * e1 - deriv γ t 1 * e0
    obtain rfl := (mul_eq_zero.1 ha).resolve_right (hγ.sq_pos t).ne'
    have hb1 := (mul_eq_zero.1 hb0).resolve_right (hγ.sq_pos t).ne'
    rcases hne t with h' | h'
    · exact h' hb1
    · exact h' (by simpa using e2)

lemma isFraming_turnedField {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ}
    (hk : ∀ t, θ (t + 1) = θ t + k * (2 * π)) : IsFraming γ (turnedField γ θ) :=
  hγ.isFraming_normalField hθ.cos hθ.sin
    (fun t => by show cos (θ (t + 1)) = _; rw [hk, cos_add_int_mul_two_pi])
    (fun t => by show sin (θ (t + 1)) = _; rw [hk, sin_add_int_mul_two_pi]) fun t => by
      by_contra h
      push Not at h
      have := sin_sq_add_cos_sq (θ t)
      simp [h.1, h.2] at this

end IsShadowImmersed

end Port
