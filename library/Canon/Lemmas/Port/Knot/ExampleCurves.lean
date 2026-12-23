import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Canon.Lemmas.Port.Analysis.TurnAngle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Explicit links with simple projections

Families of curves over unit circles of the plane, and a knot over a figure-eight curve, with
the elementary facts about their vertical projections.
-/

noncomputable section

open scoped ContDiff Real

namespace Port.KnotExample

lemma eq_of_eq_add_int {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    {k : ℤ} (h : t = s + k) : t = s := by
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨ht₀, ht₁⟩ := ht
  have h₁ : (k : ℝ) < (1 : ℤ) := by push_cast; linarith
  have h₂ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
  have : k = 0 := by
    have := Int.cast_lt.1 h₁
    have := Int.cast_lt.1 h₂
    omega
  simp [h, this]

lemma eq_of_cos_sin_eq {s t : ℝ} (hs' : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hc : Real.cos (2 * π * s) = Real.cos (2 * π * t))
    (hs : Real.sin (2 * π * s) = Real.sin (2 * π * t)) : s = t :=
  let ⟨_, hk⟩ := exists_int_of_cos_sin hc hs
  (eq_of_eq_add_int hs' ht hk).symm

lemma deriv_coord {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c) (j : Fin 3) (t : ℝ) :
    deriv (fun u => c u j) t = deriv c t j :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    (hc.differentiable (by simp) t).hasDerivAt).deriv

/-- The curve over the unit circle centred at `(a, b)`, at the height given by `z`. -/
def overCircle (a b : ℝ) (z : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a + Real.cos (2 * π * t), b + Real.sin (2 * π * t), z t]

/-- The plane velocity of a curve over a unit circle. -/
lemma deriv_circle_shadow (a b : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    deriv (fun u => ((overCircle a b z u) 0, (overCircle a b z u) 1)) t =
      (-(2 * π) * Real.sin (2 * π * t), 2 * π * Real.cos (2 * π * t)) := by
  simp only [overCircle]
  simp
  rw [(((hasDerivAt_two_pi_mul t).cos.const_add a).prodMk
    ((hasDerivAt_two_pi_mul t).sin.const_add b)).deriv]
  ext <;> simp <;> ring

/-- The knot `(cos 2πt, sin³ 2πt, sin 2πt)`, whose projection has a cusp at `(1, 0)`. -/
def cuspKnot : Link where
  numComponents := 1
  curve _ t := !₂[Real.cos (2 * π * t), Real.sin (2 * π * t) ^ 3, Real.sin (2 * π * t)]
  smooth _ := contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
  periodic _ t := by simp [mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  deriv_ne_zero _ t h := by
    have hc : ContDiff ℝ ∞ fun t : ℝ => (!₂[Real.cos (2 * π * t), Real.sin (2 * π * t) ^ 3,
        Real.sin (2 * π * t)] : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
    have e₀ := deriv_coord hc 0 t
    have e₂ := deriv_coord hc 2 t
    simp [h, (hasDerivAt_two_pi_mul t).cos.deriv, (hasDerivAt_two_pi_mul t).sin.deriv] at e₀ e₂
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    simp_all
  eq_imp i j s t h := by
    refine ⟨Subsingleton.elim _ _, exists_int_of_cos_sin ?_ ?_⟩
    · simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    · simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h

/-- The curve `(sin 4πt, sin 2πt, cos 2πt)`, an unknot over a figure-eight curve. -/
def curlCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin (2 * (2 * π * t)), Real.sin (2 * π * t), Real.cos (2 * π * t)]

/-- The unknot over a figure-eight curve of the plane. -/
def curlKnot : Link where
  numComponents := 1
  curve _ := curlCurve
  smooth _ := contDiff_euclidean.2 fun j => by fin_cases j <;> simp [curlCurve] <;> fun_prop
  periodic _ t := by
    simp only [curlCurve, mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
    rw [show 2 * (2 * π) = 2 * π + 2 * π by ring, ← add_assoc, Real.sin_add_two_pi,
      Real.sin_add_two_pi]
  deriv_ne_zero _ t h := by
    have hc : ContDiff ℝ ∞ curlCurve :=
      contDiff_euclidean.2 fun j => by fin_cases j <;> simp [curlCurve] <;> fun_prop
    have e₁ := deriv_coord hc 1 t
    have e₂ := deriv_coord hc 2 t
    simp [curlCurve, h, (hasDerivAt_two_pi_mul t).cos.deriv,
      (hasDerivAt_two_pi_mul t).sin.deriv] at e₁ e₂
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    simp_all
  eq_imp i j s t h := by
    refine ⟨Subsingleton.elim _ _, exists_int_of_cos_sin ?_ ?_⟩
    · simpa [curlCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    · simpa [curlCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h

/-- Two points of `[0, 1)` lie over the same point of the figure-eight curve only if they are
equal or are `0` and `1/2`. -/
lemma curl_shadow_eq {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (h₀ : Real.sin (2 * (2 * π * s)) = Real.sin (2 * (2 * π * t)))
    (h₁ : Real.sin (2 * π * s) = Real.sin (2 * π * t)) :
    s = t ∨ s = 0 ∧ t = 1 / 2 ∨ s = 1 / 2 ∧ t = 0 := by
  rcases eq_or_ne (Real.cos (2 * π * s)) (Real.cos (2 * π * t)) with hc | hc
  · exact Or.inl (eq_of_cos_sin_eq hs ht hc h₁)
  rw [Real.sin_two_mul, Real.sin_two_mul, h₁] at h₀
  have hst : Real.sin (2 * π * t) = 0 := by
    by_contra hne
    exact hc (mul_left_cancel₀ (mul_ne_zero two_ne_zero hne) h₀)
  have key : ∀ u ∈ Set.Ico (0 : ℝ) 1, Real.sin (2 * π * u) = 0 → u = 0 ∨ u = 1 / 2 := by
    intro u hu hsin
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
    have hu2 : (k : ℝ) = 2 * u :=
      mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hk)
    have h₂ : (k : ℝ) < (2 : ℤ) := by push_cast; linarith [hu.2]
    have h₃ : ((0 : ℤ) : ℝ) ≤ k := by push_cast; linarith [hu.1]
    have h₂' := Int.cast_lt.1 h₂
    have h₃' := Int.cast_le.1 h₃
    interval_cases k <;> push_cast at hu2
    · left; linarith
    · right; linarith
  rcases key s hs (h₁.trans hst) with rfl | rfl <;> rcases key t ht hst with rfl | rfl <;>
    simp at hc ⊢

/-- The plane velocity of the figure-eight curve. -/
lemma deriv_curl_shadow (t : ℝ) :
    deriv (fun u => (curlCurve u 0, curlCurve u 1)) t =
      (4 * π * Real.cos (2 * (2 * π * t)), 2 * π * Real.cos (2 * π * t)) := by
  simp only [curlCurve]
  simp
  rw [(((hasDerivAt_two_pi_mul t).const_mul 2).sin.prodMk (hasDerivAt_two_pi_mul t).sin).deriv]
  ext <;> simp <;> ring

/-- A link moved up by `h`. -/
def raise (L : Link) (h : ℝ) : Link where
  numComponents := L.numComponents
  curve i t := L.curve i t + !₂[0, 0, h]
  smooth i := (L.smooth i).add contDiff_const
  periodic i t := by simp [L.periodic i t]
  deriv_ne_zero i t := by rw [deriv_add_const]; exact L.deriv_ne_zero i t
  eq_imp i j s t hst := L.eq_imp i j s t (add_right_cancel hst)

end Port.KnotExample
