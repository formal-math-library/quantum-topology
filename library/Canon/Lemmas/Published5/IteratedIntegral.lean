import Canon.KZ.Holonomy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iterated integrals as functions of their end

The iterated integral `KZ.iteratedIntegral k f a t` and the terms `KZ.seriesTerm f T a t k` of the
series of iterated integrals, under a change of scale of the parameter, and their derivatives in
`t`.

## Main results

* `KZ.iteratedIntegral_comp_mul_left`, `KZ.seriesTerm_comp_mul_left`: the change of scale.
* `KZ.hasDerivAt_iteratedIntegral`, `KZ.hasDerivAt_seriesTerm`: the derivatives.
* `KZ.iteratedIntegral_const_of_hasDerivAt`: the integral of one function repeated.
-/

open Set MeasureTheory

namespace KZ

/-- A change of scale of the parameter of an iterated integral from `0`. -/
theorem iteratedIntegral_comp_mul_left (c : ℝ) (k : ℕ) :
    ∀ (f : Fin k → ℝ → ℂ) (t : ℝ),
      iteratedIntegral k (fun i s => c * f i (c * s)) 0 t = iteratedIntegral k f 0 (c * t) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro f t
    have h : ∀ s, iteratedIntegral k (Fin.init fun i s => c * f i (c * s)) 0 s *
        (c * f (Fin.last k) (c * s)) =
        c • (iteratedIntegral k (Fin.init f) 0 (c * s) * f (Fin.last k) (c * s)) := fun s => by
      rw [← ih (Fin.init f) s, Complex.real_smul]
      exact mul_left_comm _ _ _
    rw [iteratedIntegral, iteratedIntegral, intervalIntegral.integral_congr fun s _ => h s,
      intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left
        (fun s => iteratedIntegral k (Fin.init f) 0 s * f (Fin.last k) s), mul_zero]

/-- The term of degree one of the series of iterated integrals. -/
theorem seriesTerm_one {P A : Type*} [Fintype P] [Ring A] [Algebra ℂ A] (f : P → ℝ → ℂ) (T : P → A)
    (a t : ℝ) : seriesTerm f T a t 1 = ∑ p, (∫ s in a..t, f p s) • T p := by
  rw [seriesTerm, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) P).symm]
  simp [iteratedIntegral]

/-- A change of scale of the parameter of the series of iterated integrals from `0`. -/
theorem seriesTerm_comp_mul_left {P A : Type*} [Fintype P] [Ring A] [Algebra ℂ A] (c : ℝ)
    (f : P → ℝ → ℂ) (T : P → A) (t : ℝ) (k : ℕ) :
    seriesTerm (fun p s => c * f p (c * s)) T 0 t k = seriesTerm f T 0 (c * t) k :=
  Finset.sum_congr rfl fun w _ =>
    congrArg (· • _) (iteratedIntegral_comp_mul_left c k (fun i => f (w i)) t)

/-- The derivative of an iterated integral in its end, for functions that are continuous on an open
interval. -/
theorem hasDerivAt_iteratedIntegral {S : Set ℝ} (hS : IsOpen S) [hc : S.OrdConnected] {a : ℝ}
    (ha : a ∈ S) (k : ℕ) : ∀ f : Fin (k + 1) → ℝ → ℂ, (∀ i, ContinuousOn (f i) S) → ∀ t ∈ S,
      HasDerivAt (iteratedIntegral (k + 1) f a)
        (iteratedIntegral k (Fin.init f) a t * f (Fin.last k) t) t := by
  have key : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ → ℂ), (∀ i, ContinuousOn (f i) S) →
      ContinuousOn (iteratedIntegral m (Fin.init f) a) S → ∀ t ∈ S,
      HasDerivAt (iteratedIntegral (m + 1) f a)
        (iteratedIntegral m (Fin.init f) a t * f (Fin.last m) t) t := by
    intro m f hf hm t ht
    have hg : ContinuousOn (fun s => iteratedIntegral m (Fin.init f) a s * f (Fin.last m) s) S :=
      hm.mul (hf _)
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.mono (hc.uIcc_subset ha ht)).intervalIntegrable
      (hg.stronglyMeasurableAtFilter hS t ht) (hg.continuousAt (hS.mem_nhds ht))
  induction k with
  | zero => exact fun f hf => key 0 f hf continuousOn_const
  | succ k ih => exact fun f hf => key (k + 1) f hf fun t ht =>
      (ih (Fin.init f) (fun i => hf _) t ht).continuousAt.continuousWithinAt

/-- The derivative of a term of the series of iterated integrals in its end, seen through a linear
form: the term before it, times the coefficients at the end on the right. -/
theorem hasDerivAt_seriesTerm {P A : Type*} [Fintype P] [Ring A] [Algebra ℂ A] {S : Set ℝ}
    (hS : IsOpen S) [S.OrdConnected] {a : ℝ} (ha : a ∈ S) {f : P → ℝ → ℂ}
    (hf : ∀ p, ContinuousOn (f p) S) (T : P → A) (φ : Module.Dual ℂ A) (k : ℕ) {t : ℝ}
    (ht : t ∈ S) :
    HasDerivAt (fun t => φ (seriesTerm f T a t (k + 1)))
      (∑ p, f p t * φ (seriesTerm f T a t k * T p)) t := by
  have hd : ∀ w : Fin (k + 1) → P, HasDerivAt (iteratedIntegral (k + 1) (fun i => f (w i)) a)
      (iteratedIntegral k (fun i => f (Fin.init w i)) a t * f (w (Fin.last k)) t) t := fun w =>
    hasDerivAt_iteratedIntegral hS ha k _ (fun i => hf (w i)) t ht
  simp only [seriesTerm, map_sum, map_smul, smul_eq_mul]
  refine (HasDerivAt.fun_sum fun w _ => (hd w).mul_const _).congr_deriv ?_
  rw [← Equiv.sum_comp (Fin.snocEquiv fun _ => P), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : (Fin.snocEquiv fun _ => P) (p, w) = Fin.snoc w p := rfl
  rw [e, Fin.init_snoc, Fin.snoc_last, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, smul_mul_assoc, map_smul, smul_eq_mul]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- The iterated integral of one function `g`, repeated, with a primitive `G`. -/
theorem iteratedIntegral_const_of_hasDerivAt {a b : ℝ} {g G : ℝ → ℂ}
    (hG : ∀ s ∈ uIcc a b, HasDerivAt G (g s) s) (hg : ContinuousOn g (uIcc a b)) (k : ℕ) :
    ∀ t ∈ uIcc a b, iteratedIntegral k (fun _ => g) a t = (G t - G a) ^ k / k.factorial := by
  induction k with
  | zero => exact fun _ _ => by simp [iteratedIntegral]
  | succ k ih =>
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc_left ht
    have hd : ∀ s ∈ uIcc a t, HasDerivAt (fun s => (G s - G a) ^ (k + 1) / (k + 1).factorial)
        ((G s - G a) ^ k / k.factorial * g s) s := fun s hs => by
      refine ((((hG s (hsub hs)).sub_const (G a)).fun_pow (k + 1)).div_const _).congr_deriv ?_
      have h1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
      have h2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      field_simp
    have hc : ContinuousOn (fun s => (G s - G a) ^ k / k.factorial * g s) (uIcc a t) :=
      ((((continuousOn_of_forall_continuousAt fun s hs => (hG s (hsub hs)).continuousAt).sub
        continuousOn_const).pow k).div_const _).mul (hg.mono hsub)
    have he : iteratedIntegral (k + 1) (fun _ => g) a t =
        ∫ s in a..t, (G s - G a) ^ k / k.factorial * g s :=
      intervalIntegral.integral_congr fun s hs => congrArg (· * g s) (ih s (hsub hs))
    rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    simp

end KZ
