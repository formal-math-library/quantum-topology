import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Analysis.TurnAngle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Explicit links with simple projections

Families of curves over unit circles of the plane, and a knot over a figure-eight curve, with
the elementary facts about their vertical projections.
-/

noncomputable section

open scoped ContDiff Real

namespace Canon.KnotExample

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

lemma contDiff_overCircle {a b : ℝ} {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (overCircle a b z) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [overCircle] <;> fun_prop

lemma deriv_overCircle_ne_zero {a b : ℝ} {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) (t : ℝ) :
    deriv (overCircle a b z) t ≠ 0 := by
  intro h
  have e₀ := deriv_coord (contDiff_overCircle (a := a) (b := b) hz) 0 t
  have e₁ := deriv_coord (contDiff_overCircle (a := a) (b := b) hz) 1 t
  simp [overCircle, h, ((hasDerivAt_two_pi_mul t).cos.const_add a).deriv,
    ((hasDerivAt_two_pi_mul t).sin.const_add b).deriv] at e₀ e₁
  have := Real.sin_sq_add_cos_sq (2 * π * t)
  simp_all

/-- A link with one component over each circle of a family of unit circles of the plane, given
that the heights separate the components wherever their circles meet. -/
def circlesLink (n : ℕ) (a b : Fin n → ℝ) (z : Fin n → ℝ → ℝ) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hper : ∀ i, Function.Periodic (z i) 1)
    (hsep : ∀ i j s t, overCircle (a i) (b i) (z i) s = overCircle (a j) (b j) (z j) t → i = j) :
    Link where
  numComponents := n
  curve i := overCircle (a i) (b i) (z i)
  smooth i := contDiff_overCircle (hz i)
  periodic i t := by
    simp [overCircle, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi, hper i t]
  deriv_ne_zero i := deriv_overCircle_ne_zero (hz i)
  eq_imp i j s t h := by
    obtain rfl := hsep i j s t h
    refine ⟨rfl, exists_int_of_cos_sin ?_ ?_⟩
    · simpa [overCircle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    · simpa [overCircle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h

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

/-- The plane velocity of `cuspKnot` vanishes at the cusp. -/
lemma deriv_cusp_shadow_zero (i : Fin cuspKnot.numComponents) :
    deriv (fun u => (cuspKnot.curve i u 0, cuspKnot.curve i u 1)) 0 = 0 := by
  simp only [cuspKnot]
  simp
  have h : HasDerivAt (fun u : ℝ => (Real.cos (2 * π * u), Real.sin (2 * π * u) ^ 3)) _ 0 :=
    (hasDerivAt_two_pi_mul 0).cos.prodMk ((hasDerivAt_two_pi_mul 0).sin.pow 3)
  rw [h.deriv]
  simp

/-- The first and last points of the circle over which the Hopf link crosses. -/
lemma cos_sin_sixths :
    (Real.cos (2 * π * (1 / 6)) = 1 / 2 ∧ Real.sin (2 * π * (1 / 6)) = √3 / 2) ∧
    (Real.cos (2 * π * (1 / 3)) = -(1 / 2) ∧ Real.sin (2 * π * (1 / 3)) = √3 / 2) ∧
    (Real.cos (2 * π * (2 / 3)) = -(1 / 2) ∧ Real.sin (2 * π * (2 / 3)) = -(√3 / 2)) ∧
    Real.cos (2 * π * (5 / 6)) = 1 / 2 ∧ Real.sin (2 * π * (5 / 6)) = -(√3 / 2) := by
  rw [show 2 * π * (1 / 6) = π / 3 by ring, show 2 * π * (1 / 3) = π - π / 3 by ring,
    show 2 * π * (2 / 3) = π / 3 + π by ring, show 2 * π * (5 / 6) = 2 * π - π / 3 by ring]
  simp [Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_pi_sub, Real.cos_two_pi_sub,
    Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_sub, Real.cos_pi_sub]

/-- The parameters at which the two circles of the Hopf link meet in the plane. -/
lemma hopf_shadow_eq {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (h₀ : Real.cos (2 * π * s) = 1 + Real.cos (2 * π * t))
    (h₁ : Real.sin (2 * π * s) = Real.sin (2 * π * t)) :
    s = 1 / 6 ∧ t = 1 / 3 ∨ s = 5 / 6 ∧ t = 2 / 3 := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, d₁, d₂⟩ := cos_sin_sixths
  have hst := Real.sin_sq_add_cos_sq (2 * π * t)
  have hss := Real.sin_sq_add_cos_sq (2 * π * s)
  rw [h₁] at hss
  have hc : Real.cos (2 * π * t) = -(1 / 2) := by rw [h₀] at hss; nlinarith
  have hsq : Real.sin (2 * π * t) ^ 2 = (√3 / 2) ^ 2 := by
    rw [hc] at hst
    rw [div_pow, Real.sq_sqrt zero_le_three]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · left
    refine ⟨eq_of_cos_sin_eq hs (by norm_num) ?_ ?_, eq_of_cos_sin_eq ht (by norm_num) ?_ ?_⟩ <;>
      norm_num [a₁, a₂, b₁, b₂, h₀, h₁, hc, h]
  · right
    refine ⟨eq_of_cos_sin_eq hs (by norm_num) ?_ ?_, eq_of_cos_sin_eq ht (by norm_num) ?_ ?_⟩ <;>
      simp [c₁, c₂, d₁, d₂, h₀, h₁, hc, h] <;> norm_num

/-- Two horizontal unit circles, one above the other, whose projections touch at `(1, 0)`. -/
def tangentCircles : Link :=
  circlesLink 2 ![0, 2] 0 (fun i _ => (i : ℕ)) (fun _ => contDiff_const) (fun _ _ => rfl)
    fun i j _ _ h => Fin.ext <| by
      simpa [overCircle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h

/-- Three horizontal unit circles at different heights whose projections pass through the origin
in three different directions. -/
def threeCircles : Link :=
  circlesLink 3 ![1, 0, 3 / 5] ![0, 1, 4 / 5] (fun i _ => (i : ℕ)) (fun _ => contDiff_const)
    (fun _ _ => rfl) fun i j _ _ h => Fin.ext <| by
      simpa [overCircle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h

lemma hopfHeight_periodic (i : Fin 2) :
    Function.Periodic (![fun t => Real.sin (2 * π * t), fun _ => (0 : ℝ)] i) 1 := by
  intro t
  fin_cases i <;> simp [mul_add, Real.sin_add_two_pi]

lemma hopf_sep {s t : ℝ}
    (h : overCircle 0 0 (fun t => Real.sin (2 * π * t)) s = overCircle 1 0 (fun _ => 0) t) :
    False := by
  have h₀ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [overCircle] at h₀ h₁ h₂
  have hs := Real.sin_sq_add_cos_sq (2 * π * s)
  have ht := Real.sin_sq_add_cos_sq (2 * π * t)
  rw [← h₁, h₂] at ht
  rw [h₂, h₀] at hs
  have hc : Real.cos (2 * π * t) = -1 / 2 := by nlinarith
  rw [hc] at ht
  norm_num at ht

/-- The Hopf link: an ellipse in the plane `z = y` over the unit circle, and a unit circle in the
plane `z = 0` centred at `(1, 0)`. -/
def hopfLink : Link :=
  circlesLink 2 ![0, 1] 0 ![fun t => Real.sin (2 * π * t), fun _ => 0]
    (fun i => by fin_cases i <;> simp <;> fun_prop) hopfHeight_periodic
    fun i j s t h => by
      fin_cases i <;> fin_cases j <;> simp at h ⊢
      · exact hopf_sep h
      · exact hopf_sep h.symm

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

lemma raise_coord (L : Link) (h : ℝ) (i : Fin L.numComponents) (t : ℝ) :
    (raise L h).curve i t 0 = L.curve i t 0 ∧ (raise L h).curve i t 1 = L.curve i t 1 ∧
      (raise L h).curve i t 2 = L.curve i t 2 + h := by
  simp [raise]

/-- The projection of `cuspKnot` covers each point once. -/
lemma cusp_shadow_inj {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (h₀ : Real.cos (2 * π * s) = Real.cos (2 * π * t))
    (h₁ : Real.sin (2 * π * s) ^ 3 = Real.sin (2 * π * t) ^ 3) : s = t :=
  eq_of_cos_sin_eq hs ht h₀ ((Odd.strictMono_pow (by decide)).injective h₁)

/-- Unit circles whose centres are distinct and not two apart cross transversally. -/
lemma circle_transverse {a b a' b' s t : ℝ}
    (h₀ : a + Real.cos (2 * π * s) = a' + Real.cos (2 * π * t))
    (h₁ : b + Real.sin (2 * π * s) = b' + Real.sin (2 * π * t))
    (hne : (a - a') ^ 2 + (b - b') ^ 2 ≠ 0) (hne' : (a - a') ^ 2 + (b - b') ^ 2 ≠ 4) :
    Real.sin (2 * π * s) * Real.cos (2 * π * t) -
      Real.cos (2 * π * s) * Real.sin (2 * π * t) ≠ 0 := by
  intro h
  have hs := Real.sin_sq_add_cos_sq (2 * π * s)
  have ht := Real.sin_sq_add_cos_sq (2 * π * t)
  generalize Real.cos (2 * π * s) = c at *
  generalize Real.sin (2 * π * s) = u at *
  generalize Real.cos (2 * π * t) = c' at *
  generalize Real.sin (2 * π * t) = u' at *
  have hd : (a - a') ^ 2 + (b - b') ^ 2 = 2 - 2 * (c * c' + u * u') := by
    rw [show a - a' = c' - c by linarith, show b - b' = u' - u by linarith]
    linear_combination hs + ht
  have hsq : (c * c' + u * u') ^ 2 = 1 := by
    linear_combination (u' ^ 2 + c' ^ 2) * hs + ht - (u * c' - c * u') * h
  rcases sq_eq_one_iff.1 hsq with e | e
  · exact hne (by rw [hd, e]; norm_num)
  · exact hne' (by rw [hd, e]; norm_num)

end Canon.KnotExample
