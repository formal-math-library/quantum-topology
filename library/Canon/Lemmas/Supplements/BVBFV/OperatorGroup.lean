/-
Flows of operators on functions with series as values.
-/
import Canon.Lemmas.Supplements.BVBFV.OperatorSeries
import Canon.Lemmas.Supplements.BVBFV.SeriesGroup
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Flows of operators

Let `M` be a linear operator on functions whose values are series in `X`, with Laurent polynomials
as coefficients.  A one-parameter group `e t` of real series with the generator `g` gives the
one-parameter group of operators `e t (X M)`, with the generator `g (X M)`.  It solves linear
equations, and since the generator starts in order one, the solutions are unique.

## Main definitions

* `Supplements.HasStateDerivAt`: derivatives of series, coefficient by coefficient.
* `Supplements.realSeries`: the operator `f (X M)`.

## Main results

* `Supplements.IsSeriesGroup.hasStateDerivAt_conj`: conjugation of an operator by the group.
* `Supplements.IsSeriesGroup.exists_solution`: an inhomogeneous equation.
* `Supplements.eq_zero_of_hasStateDerivAt`, `Supplements.end_eq_zero_of_hasStateDerivAt`:
  **uniqueness.**

This file contains lemmas and auxiliary definitions only.
-/

open Finset PowerSeries

noncomputable section

namespace Supplements

section Derivatives

/-- The function `f` of a real variable, with series as values, has the derivative `f'` at `t`,
coefficient by coefficient. -/
def HasStateDerivAt (f : ℝ → PowerSeries (LaurentPolynomial ℂ))
    (f' : PowerSeries (LaurentPolynomial ℂ)) (t : ℝ) : Prop :=
  ∀ k e, HasDerivAt (fun s => (coeff k (f s)).coeff e) ((coeff k f').coeff e) t

/-- The coefficient of a Laurent polynomial. -/
def hbarCoeff (e : ℤ) : LaurentPolynomial ℂ →ₗ[ℝ] ℂ where
  toFun a := a.coeff e
  map_add' a b := by simp
  map_smul' c a := by simp

theorem hbarCoeff_apply (e : ℤ) (a : LaurentPolynomial ℂ) : hbarCoeff e a = a.coeff e :=
  rfl

variable {f g : ℝ → PowerSeries (LaurentPolynomial ℂ)} {f' g' : PowerSeries (LaurentPolynomial ℂ)}
  {t : ℝ}

theorem HasStateDerivAt.add (hf : HasStateDerivAt f f' t) (hg : HasStateDerivAt g g' t) :
    HasStateDerivAt (fun s => f s + g s) (f' + g') t := fun k e => by
  simpa using (hf k e).fun_add (hg k e)

theorem HasStateDerivAt.sub (hf : HasStateDerivAt f f' t) (hg : HasStateDerivAt g g' t) :
    HasStateDerivAt (fun s => f s - g s) (f' - g') t := fun k e => by
  simpa using (hf k e).fun_sub (hg k e)

/-- If the derivatives start in order `k`, so do the values. -/
theorem X_pow_dvd_of_hasStateDerivAt {k : ℕ} (h0 : f 0 = 0)
    (h : ∀ t, ∃ f', HasStateDerivAt f f' t ∧ X ^ k ∣ f') (t : ℝ) : X ^ k ∣ f t := by
  refine X_pow_dvd_iff.2 fun m hm => LaurentPolynomial.ext fun e => ?_
  have h1 : ∀ s, HasDerivAt (fun s => (coeff m (f s)).coeff e) 0 s := fun s => by
    obtain ⟨f', hf, hk⟩ := h s
    simpa [X_pow_dvd_iff.1 hk m hm] using hf m e
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) t 0
  simpa [h0] using h2

end Derivatives

variable {α : Type*}

section Series

variable {A : Type*} [CommRing A] [Algebra ℝ A] {H : Submodule (PowerSeries A) (α → PowerSeries A)}
  (hH : HasOrderSums H) (M : Module.End (PowerSeries A) H) (F : H)

/-- The operator `f (X M)` for a series with real coefficients. -/
def realSeries (f : PowerSeries ℝ) : Module.End (PowerSeries A) H :=
  operatorSeries hH M (map (algebraMap ℝ A) f)

theorem realSeries_mul (f g : PowerSeries ℝ) :
    realSeries hH M (f * g) = realSeries hH M f * realSeries hH M g :=
  LinearMap.ext fun F => by rw [realSeries, map_mul, operatorSeries_mul]; rfl

theorem realSeries_one : realSeries hH M 1 = 1 :=
  LinearMap.ext fun F => by rw [realSeries, map_one, operatorSeries_one]; rfl

theorem realSeries_add (f g : PowerSeries ℝ) :
    realSeries hH M (f + g) F = realSeries hH M f F + realSeries hH M g F := by
  rw [realSeries, map_add, operatorSeries_add]
  rfl

theorem realSeries_X : realSeries hH M X F = (X : PowerSeries A) • M F := by
  rw [realSeries, map_X, operatorSeries_X]

theorem realSeries_zero : realSeries hH M 0 F = 0 :=
  ext_coeff fun l k => by simp [realSeries, coeff_operatorSeries]

theorem realSeries_neg (f : PowerSeries ℝ) : realSeries hH M (-f) F = -realSeries hH M f F :=
  ext_coeff fun l k => by simp [realSeries, coeff_operatorSeries]

/-- Series without constant term give operators that start in order one. -/
theorem X_dvd_realSeries {f : PowerSeries ℝ} (hf : f.constantCoeff = 0) (l : α) :
    X ∣ (realSeries hH M f F).1 l := by
  rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, realSeries, coeff_operatorSeries]
  simp [hf]

/-- The coefficients of series in the operator with another operator between them. -/
theorem map_coeff_realSeries_comp (φ : A →ₗ[ℝ] ℂ) (T : Module.End (PowerSeries A) H)
    (f g : PowerSeries ℝ) (l : α) (k : ℕ) : φ (coeff k
      ((realSeries hH M f (T (realSeries hH M g F)) : α → PowerSeries A) l)) =
        ∑ p ∈ antidiagonal k, ∑ q ∈ antidiagonal p.2, (coeff p.1 f * coeff q.1 g) •
          φ (coeff q.2 (((M ^ p.1) (T ((M ^ q.1) F)) : α → PowerSeries A) l)) := by
  rw [realSeries, coeff_operatorSeries, map_sum]
  refine sum_congr rfl fun p _ => ?_
  have h := hH.map_sum hH ((M ^ p.1) ∘ₗ T) fun i => C (coeff i (map (algebraMap ℝ A) g)) • (M ^ i) F
  refine (congrArg (fun G : H => φ (_ * coeff p.2 ((G : α → PowerSeries A) l))) h).trans ?_
  rw [hH.coeff_sum, mul_sum, map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← LinearMap.map_smul φ, LinearMap.map_smul ((M ^ p.1) ∘ₗ T), Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, coeff_C_mul, ← mul_assoc, coeff_map, coeff_map, ← map_mul,
    ← Algebra.smul_def]
  rfl

end Series

variable {H : Submodule (PowerSeries (LaurentPolynomial ℂ)) (α → PowerSeries (LaurentPolynomial ℂ))}

section Flow

variable (hH : HasOrderSums H) (M : Module.End (PowerSeries (LaurentPolynomial ℂ)) H)

/-- **The product rule** for series in the operator that depend on a parameter. -/
theorem hasStateDerivAt_realSeries_comp {f g : ℝ → PowerSeries ℝ} {f' g' : PowerSeries ℝ} {t : ℝ}
    (hf : ∀ n, HasDerivAt (fun s => coeff n (f s)) (coeff n f') t)
    (hg : ∀ n, HasDerivAt (fun s => coeff n (g s)) (coeff n g') t)
    (T : Module.End (PowerSeries (LaurentPolynomial ℂ)) H) (F : H) (l : α) :
    HasStateDerivAt (fun s => (realSeries hH M (f s) (T (realSeries hH M (g s) F))).1 l)
      ((realSeries hH M f' (T (realSeries hH M (g t) F))).1 l +
        (realSeries hH M (f t) (T (realSeries hH M g' F))).1 l) t := fun k e => by
  have h := fun f g => map_coeff_realSeries_comp hH M F (hbarCoeff e) T f g l k
  simp only [hbarCoeff_apply] at h
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, h]
  simp only [h, ← sum_add_distrib, ← add_smul]
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
    ((hf p.1).mul (hg q.1)).smul_const _

namespace IsSeriesGroup

variable {e : ℝ → PowerSeries ℝ} {g : PowerSeries ℝ} (h : IsSeriesGroup e g) (F : H) (l : α) (t : ℝ)

include h

theorem hasStateDerivAt : HasStateDerivAt (fun s => (realSeries hH M (e s) F).1 l)
    ((realSeries hH M g (realSeries hH M (e t) F)).1 l) t := by
  have h1 := hasStateDerivAt_realSeries_comp hH M (fun n => h.hasDerivAt n t) (g := fun _ => 1)
    (g' := 0) (fun n => by simpa using hasDerivAt_const t _) 1 F l
  simpa [realSeries_one, realSeries_zero, realSeries_mul] using h1

/-- **Conjugation of an operator** by the group. -/
theorem hasStateDerivAt_conj (T : Module.End (PowerSeries (LaurentPolynomial ℂ)) H) :
    HasStateDerivAt (fun s => (realSeries hH M (e s) (T (realSeries hH M (e (-s)) F))).1 l)
      ((realSeries hH M g (realSeries hH M (e t) (T (realSeries hH M (e (-t)) F)))).1 l -
        (realSeries hH M (e t) (T (realSeries hH M (e (-t)) (realSeries hH M g F)))).1 l) t := by
  have h1 := hasStateDerivAt_realSeries_comp hH M (fun n => h.hasDerivAt n t)
    (fun n => h.hasDerivAt_neg n t) T F l
  rw [neg_mul, realSeries_neg, map_neg, map_neg, mul_comm g (e (-t)), realSeries_mul,
    realSeries_mul, Submodule.coe_neg, Pi.neg_apply, ← sub_eq_add_neg] at h1
  exact h1

/-- **An inhomogeneous equation.** -/
theorem exists_solution : ∃ j : PowerSeries ℝ, IsUnit j ∧
    ∀ (D : Module.End (PowerSeries (LaurentPolynomial ℂ)) H) (Ψ χ : H), ∃ ψ : ℝ → H, ψ 0 = Ψ ∧
      ψ 1 = realSeries hH M (e 1) Ψ +
        realSeries hH M (e 1) (D (realSeries hH M (e (-1)) (realSeries hH M j χ))) ∧
      ∀ t l, HasStateDerivAt (fun s => (ψ s).1 l)
        ((realSeries hH M (e t) (D (realSeries hH M (e (-t)) χ))).1 l +
          (realSeries hH M g (ψ t)).1 l) t := by
  obtain ⟨j, h0, h1, hj⟩ := h.exists_integral
  have hu : IsUnit (e 1) := IsUnit.of_mul_eq_one _ (h.mul_neg 1)
  refine ⟨e 1 * j 1, hu.mul h1, fun D Ψ χ => ⟨fun t =>
    realSeries hH M (e t) Ψ + realSeries hH M (e t) (D (realSeries hH M (j t) χ)), ?_, ?_,
    fun t l => ?_⟩⟩
  · simp [h0, h.zero, realSeries_one, realSeries_zero]
  · have h2 : realSeries hH M (e (-1)) (realSeries hH M (e 1 * j 1) χ) =
        realSeries hH M (j 1) χ := by
      rw [← Module.End.mul_apply, ← realSeries_mul, ← mul_assoc, mul_comm (e (-1)), h.mul_neg,
        one_mul]
    rw [h2]
  · have h3 := (h.hasStateDerivAt hH M Ψ l t).add
      (hasStateDerivAt_realSeries_comp hH M (fun n => h.hasDerivAt n t) (fun n => hj n t) D χ l)
    refine (congrArg (HasStateDerivAt _ · t) ?_).mp h3
    rw [map_add, Submodule.coe_add, Pi.add_apply, realSeries_mul, Module.End.mul_apply]
    ring

end IsSeriesGroup

end Flow

section Uniqueness

variable (hX : ∀ F, (X : PowerSeries (LaurentPolynomial ℂ)) • F ∈ H → F ∈ H)
  {T : Module.End (PowerSeries (LaurentPolynomial ℂ)) H} (hT : ∀ F l, X ∣ (T F).1 l)

include hX

/-- Functions that start in order `k` are multiples of `X ^ k`. -/
theorem exists_eq_X_pow_smul {k : ℕ} {F : H} (hF : ∀ l, X ^ k ∣ F.1 l) :
    ∃ G : H, F = (X ^ k : PowerSeries (LaurentPolynomial ℂ)) • G := by
  have hX' : ∀ (k : ℕ) F, (X ^ k : PowerSeries (LaurentPolynomial ℂ)) • F ∈ H → F ∈ H := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun F hF => ih F (hX _ (by rwa [smul_smul, ← pow_succ']))
  choose G hG using hF
  have h : F.1 = (X ^ k : PowerSeries (LaurentPolynomial ℂ)) • G := funext hG
  exact ⟨⟨G, hX' k G (h ▸ F.2)⟩, Subtype.ext h⟩

include hT

/-- An operator that starts in order one raises the order. -/
theorem X_pow_succ_dvd_apply {k : ℕ} {F : H} (hF : ∀ l, X ^ k ∣ F.1 l) (l : α) :
    X ^ (k + 1) ∣ (T F).1 l := by
  obtain ⟨G, rfl⟩ := exists_eq_X_pow_smul hX hF
  rw [map_smul, pow_succ]
  exact mul_dvd_mul_left _ (hT G l)

omit hX hT in
theorem eq_zero_of_forall_X_pow_dvd {F : H} (h : ∀ (k : ℕ) l, X ^ k ∣ F.1 l) : F = 0 :=
  ext_coeff fun l k => by
    simpa using X_pow_dvd_iff.1 (h (k + 1) l) k k.lt_succ_self

/-- **Uniqueness of solutions.** -/
theorem eq_zero_of_hasStateDerivAt {V : ℝ → H} (h0 : V 0 = 0)
    (h : ∀ t l, HasStateDerivAt (fun s => (V s).1 l) ((T (V t)).1 l) t) (t : ℝ) : V t = 0 := by
  have h1 : ∀ (k : ℕ) t l, X ^ k ∣ (V t).1 l := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro t l
      refine X_pow_dvd_of_hasStateDerivAt (f := fun s => (V s).1 l) (by simp [h0]) (fun s => ?_) t
      exact ⟨_, h s l, X_pow_succ_dvd_apply hX hT (ih s) l⟩
  exact eq_zero_of_forall_X_pow_dvd fun k => h1 k t

/-- **Uniqueness for families of operators.** -/
theorem end_eq_zero_of_hasStateDerivAt {B : ℝ → Module.End (PowerSeries (LaurentPolynomial ℂ)) H}
    (h0 : B 0 = 0) (h : ∀ F t l, HasStateDerivAt (fun s => (B s F).1 l)
      ((T (B t F)).1 l - (B t (T F)).1 l) t) (t : ℝ) : B t = 0 := by
  have h1 : ∀ (k : ℕ) F t l, X ^ k ∣ (B t F).1 l := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun F t l => X_pow_dvd_of_hasStateDerivAt (f := fun s => (B s F).1 l) (by simp [h0])
        (fun s => ⟨_, h F s l, dvd_sub (X_pow_succ_dvd_apply hX hT (ih F s) l) ?_⟩) t
      obtain ⟨G, hG⟩ := exists_eq_X_pow_smul hX (k := 1) (F := T F) (by simpa using hT F)
      rw [hG, map_smul, pow_succ', pow_one]
      exact mul_dvd_mul_left _ (ih G s l)
  exact LinearMap.ext fun F => eq_zero_of_forall_X_pow_dvd fun k => h1 k F t

end Uniqueness

end Supplements
