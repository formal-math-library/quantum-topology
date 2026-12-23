/-
The formal Gaussian transform of combinations of exponentials.
-/
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Order

/-!
# The Gaussian transform `y ^ e ↦ q ^ (-e² / 4f)`

A Laurent polynomial in `y` whose coefficients are rational power series in `X = q - 1` stands for
a combination of the functions `n ↦ q ^ (e n)`. Its transform for the framing `f` replaces `y ^ e`
by `q ^ (-e² / 4f)`, the series `(1 + X) ^ (-e² / 4f)`: this is what a quadratic Gauss sum does.
A factor `y q ^ α - y⁻¹ q ^ (-α)` raises by one the degree below which all moments vanish, and a
combination with vanishing moments below `2 m` has a transform divisible by `X ^ m`.
-/

noncomputable section

open Finset LaurentPolynomial

namespace OhtsukiLaplace

/-- The series `q ^ r = (1 + X) ^ r`. -/
abbrev qPow (r : ℚ) : PowerSeries ℚ := PowerSeries.binomialSeries ℚ r

/-- The linear map that replaces `y ^ e` by the series `g e`. -/
def substExp (g : ℤ → PowerSeries ℚ) :
    LaurentPolynomial (PowerSeries ℚ) →+ PowerSeries ℚ where
  toFun a := a.coeff.sum fun e c => c * g e
  map_zero' := by simp
  map_add' a b := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun e => zero_mul _) fun e c d => add_mul c d _

/-- The substitution on one term. -/
theorem substExp_C_mul_T (g : ℤ → PowerSeries ℚ) (c : PowerSeries ℚ) (e : ℤ) :
    substExp g (C c * T e) = c * g e := by
  rw [← single_eq_C_mul_T]
  change (AddMonoidAlgebra.single e c).coeff.sum (fun e c => c * g e) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

/-- The transform for the framing `f`: `y ^ e` becomes `q ^ (-e² / 4f)`. -/
def laplace (f : ℚ) : LaurentPolynomial (PowerSeries ℚ) →+ PowerSeries ℚ :=
  substExp fun e => qPow (-((e : ℚ) ^ 2) / (4 * f))

/-- The coefficient of `X ^ i` of the moment `∑ a_e P(e)`. -/
def moment (a : LaurentPolynomial (PowerSeries ℚ)) (i : ℕ) (P : Polynomial ℚ) : ℚ :=
  PowerSeries.coeff i (substExp (fun e => PowerSeries.C (P.eval (e : ℚ))) a)

/-- All moments `i`, `P` with `deg P + i < d` vanish. -/
def VanishesBelow (a : LaurentPolynomial (PowerSeries ℚ)) (d : ℕ) : Prop :=
  ∀ (i : ℕ) (P : Polynomial ℚ), P.natDegree + i < d → moment a i P = 0

/-- Everything vanishes below order zero. -/
theorem vanishesBelow_zero (a : LaurentPolynomial (PowerSeries ℚ)) : VanishesBelow a 0 :=
  fun _ _ h => absurd h (by omega)

/-- The substitution on a product with two terms shifts the exponents. -/
theorem substExp_mul_add {g g₁ g₂ : ℤ → PowerSeries ℚ} {c₁ c₂ : PowerSeries ℚ} {s₁ s₂ : ℤ}
    (h₁ : ∀ e, g₁ e = g (e + s₁)) (h₂ : ∀ e, g₂ e = g (e + s₂))
    (a : LaurentPolynomial (PowerSeries ℚ)) :
    substExp g ((C c₁ * T s₁ - C c₂ * T s₂) * a) =
      c₁ * substExp g₁ a - c₂ * substExp g₂ a := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, map_add]; ring
  | C_mul_T e c =>
    rw [show (C c₁ * T s₁ - C c₂ * T s₂) * (C c * T e) =
        C (c₁ * c) * T (e + s₁) - C (c₂ * c) * T (e + s₂) by
      rw [map_mul, map_mul, T_add, T_add]; ring, map_sub, substExp_C_mul_T, substExp_C_mul_T,
      substExp_C_mul_T, substExp_C_mul_T, h₁, h₂]
    ring

/-- A factor `y q ^ α - y⁻¹ q ^ (-α)` raises the degree of vanishing by one. -/
theorem VanishesBelow.mul_factor {a : LaurentPolynomial (PowerSeries ℚ)} {d : ℕ}
    (h : VanishesBelow a d) (α : ℚ) :
    VanishesBelow ((C (qPow α) * T 1 - C (qPow (-α)) * T (-1)) * a) (d + 1) := by
  intro i P hP
  set g : ℤ → ℤ → PowerSeries ℚ := fun s e => PowerSeries.C (P.eval ((e + s : ℤ) : ℚ)) with hg
  rw [moment, substExp_mul_add (g₁ := g 1) (g₂ := g (-1)) (fun e => rfl) fun e => rfl,
    map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← sum_sub_distrib]
  refine sum_eq_zero fun jl hjl => ?_
  have hjl' := mem_antidiagonal.1 hjl
  have hmom : ∀ s : ℤ, PowerSeries.coeff jl.2 (substExp (g s) a) =
      moment a jl.2 (Polynomial.taylor (s : ℚ) P) := fun s => by
    simp [hg, moment, Polynomial.taylor_eval, add_comm]
  rw [hmom, hmom]
  rcases Nat.eq_zero_or_pos jl.1 with h0 | hpos
  · have hc : ∀ r : ℚ, PowerSeries.coeff jl.1 (qPow r) = 1 := fun r => by simp [h0]
    rw [hc, hc, one_mul, one_mul]
    have hsub : moment a jl.2 (Polynomial.taylor ((1 : ℤ) : ℚ) P) -
        moment a jl.2 (Polynomial.taylor ((-1 : ℤ) : ℚ) P) =
        moment a jl.2 (Polynomial.taylor ((1 : ℤ) : ℚ) P - Polynomial.taylor ((-1 : ℤ) : ℚ) P) := by
      simp only [moment]
      rw [← map_sub]
      congr 1
      clear h hmom
      induction a using LaurentPolynomial.induction_on' with
      | add a b ha hb => simp only [map_add]; rw [← ha, ← hb]; ring
      | C_mul_T e c => simp only [substExp_C_mul_T, Polynomial.eval_sub, map_sub]; ring
    rw [hsub]
    set R := Polynomial.taylor ((1 : ℤ) : ℚ) P - Polynomial.taylor ((-1 : ℤ) : ℚ) P with hR
    rcases Nat.eq_zero_or_pos P.natDegree with hn | hn
    · have : R = 0 := by
        rw [hR, Polynomial.eq_C_of_natDegree_eq_zero hn]
        simp
      rw [this]
      simp only [moment]
      clear h hmom hsub
      induction a using LaurentPolynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | C_mul_T e c => simp [substExp_C_mul_T]
    · refine h _ _ ?_
      have hlt : R.natDegree < P.natDegree := by
        by_contra hge
        rw [not_lt] at hge
        have hle : R.natDegree ≤ P.natDegree := (Polynomial.natDegree_sub_le _ _).trans
          (by simp [Polynomial.natDegree_taylor])
        have htop : R.coeff P.natDegree = 0 := by
          rw [hR, Polynomial.coeff_sub, Polynomial.taylor_coeff, Polynomial.taylor_coeff,
            Polynomial.eq_C_of_natDegree_le_zero
              (p := (Polynomial.hasseDeriv P.natDegree) P)
              (le_trans (Polynomial.natDegree_hasseDeriv_le _ _) (by simp))]
          simp
        have heq : R.natDegree = P.natDegree := le_antisymm hle hge
        have hR0 : R ≠ 0 := fun h0 => by rw [h0] at heq; simp at heq; omega
        exact hR0 (Polynomial.leadingCoeff_eq_zero.1 (by rw [Polynomial.leadingCoeff, heq, htop]))
      omega
  · rw [h _ _ (by simp only [Polynomial.natDegree_taylor]; omega),
      h _ _ (by simp only [Polynomial.natDegree_taylor]; omega)]
    ring

/-- A product of `d` factors `y q ^ α - y⁻¹ q ^ (-α)` has vanishing moments below `d`. -/
theorem vanishesBelow_prod {ι : Type*} (s : Finset ι) (α : ι → ℚ)
    (a : LaurentPolynomial (PowerSeries ℚ)) :
    VanishesBelow ((∏ i ∈ s, (C (qPow (α i)) * T 1 - C (qPow (-α i)) * T (-1))) * a) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact vanishesBelow_zero _
  | insert j s hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj, mul_assoc]
    exact ih.mul_factor (α j)

/-- Vanishing moments below `2 m` make the transform divisible by `X ^ m`. -/
theorem VanishesBelow.X_pow_dvd_laplace {a : LaurentPolynomial (PowerSeries ℚ)} {m : ℕ}
    (h : VanishesBelow a (2 * m)) (f : ℚ) : PowerSeries.X ^ m ∣ laplace f a := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro N hN
  set Q : ℕ → Polynomial ℚ := fun k => Polynomial.C ((k.factorial : ℚ)⁻¹) *
    ((descPochhammer ℚ k).comp (Polynomial.C (-1 / (4 * f)) * Polynomial.X ^ 2)) with hQ
  have key : ∀ e : ℤ, ∀ k, PowerSeries.coeff k (qPow (-((e : ℚ) ^ 2) / (4 * f))) =
      (Q k).eval (e : ℚ) := fun e k => by
    rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_eq_smul, hQ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, smul_eq_mul]
    rw [← descPochhammer_map (Int.castRingHom ℚ) k, Polynomial.eval_map,
      ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
      show -((e : ℚ) ^ 2) / (4 * f) = -1 / (4 * f) * (e : ℚ) ^ 2 by ring,
      algebraMap_int_eq]
  have hsum : ∀ b : LaurentPolynomial (PowerSeries ℚ), PowerSeries.coeff N (laplace f b) =
      ∑ ik ∈ antidiagonal N, moment b ik.1 (Q ik.2) := fun b => by
    induction b using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, ← sum_add_distrib]
      exact sum_congr rfl fun ik _ => by simp [moment]
    | C_mul_T e c =>
      rw [laplace, substExp_C_mul_T, PowerSeries.coeff_mul]
      refine sum_congr rfl fun ik _ => ?_
      rw [moment, substExp_C_mul_T, PowerSeries.coeff_mul_C, key]
  rw [hsum]
  refine sum_eq_zero fun ik hik => h _ _ ?_
  have := mem_antidiagonal.1 hik
  have hdeg : (Q ik.2).natDegree ≤ 2 * ik.2 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
    rw [descPochhammer_natDegree, mul_comm]
    exact Nat.mul_le_mul_right _
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow _).le)
  omega

end OhtsukiLaplace
