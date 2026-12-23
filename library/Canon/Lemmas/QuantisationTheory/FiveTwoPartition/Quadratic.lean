import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Real.Basic

/-!
# Real functions given by polynomials of bounded degree

## Main results

* `QuantisationTheory.FiveTwo.HasPolynomialDegree`: the functions with a polynomial of bounded
  degree, with their closure under sums and products.
-/

open MvPolynomial

namespace QuantisationTheory.FiveTwo

variable {σ : Type*} {m n : ℕ} {f g : (σ → ℝ) → ℝ}

/-- The function is given by a real polynomial of total degree at most `n`. -/
def HasPolynomialDegree (n : ℕ) (f : (σ → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ n ∧ ∀ x, eval x p = f x

/-- Constants. -/
theorem hasPolynomialDegree_const (n : ℕ) (r : ℝ) :
    HasPolynomialDegree n fun _ : σ → ℝ => r :=
  ⟨C r, by simp, fun x => by simp⟩

/-- A variable. -/
theorem hasPolynomialDegree_apply (i : σ) : HasPolynomialDegree 1 fun x : σ → ℝ => x i :=
  ⟨X i, by simp, fun x => by simp⟩

/-- A larger bound. -/
theorem HasPolynomialDegree.mono (hf : HasPolynomialDegree m f) (h : m ≤ n) :
    HasPolynomialDegree n f :=
  hf.imp fun _ hp => ⟨hp.1.trans h, hp.2⟩

/-- A sum. -/
theorem HasPolynomialDegree.add (hf : HasPolynomialDegree n f) (hg : HasPolynomialDegree n g) :
    HasPolynomialDegree n fun x => f x + g x := by
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨q, hq, hqg⟩ := hg
  exact ⟨p + q, (totalDegree_add p q).trans (max_le hp hq), fun x => by simp [hpf, hqg]⟩

/-- A difference. -/
theorem HasPolynomialDegree.sub (hf : HasPolynomialDegree n f) (hg : HasPolynomialDegree n g) :
    HasPolynomialDegree n fun x => f x - g x := by
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨q, hq, hqg⟩ := hg
  exact ⟨p - q, (totalDegree_sub p q).trans (max_le hp hq), fun x => by simp [hpf, hqg]⟩

/-- A product with a constant. -/
theorem HasPolynomialDegree.const_mul (r : ℝ) (hf : HasPolynomialDegree n f) :
    HasPolynomialDegree n fun x => r * f x := by
  obtain ⟨p, hp, hpf⟩ := hf
  exact ⟨C r * p, (totalDegree_mul _ p).trans (by simpa using hp), fun x => by simp [hpf]⟩

/-- A product of two functions of degree one. -/
theorem HasPolynomialDegree.mul (hf : HasPolynomialDegree 1 f) (hg : HasPolynomialDegree 1 g) :
    HasPolynomialDegree 2 fun x => f x * g x := by
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨q, hq, hqg⟩ := hg
  exact ⟨p * q, (totalDegree_mul p q).trans (by omega), fun x => by simp [hpf, hqg]⟩

/-- A sum over three indices. -/
theorem HasPolynomialDegree.sum_three {F : Fin 3 → (σ → ℝ) → ℝ}
    (h : ∀ k, HasPolynomialDegree n (F k)) : HasPolynomialDegree n fun x => ∑ k, F k x := by
  simpa only [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

/-- A linear form. -/
theorem hasPolynomialDegree_linearMap [Fintype σ] (l : (σ → ℝ) →ₗ[ℝ] ℝ) :
    HasPolynomialDegree 1 l := by
  classical
  refine ⟨∑ i, C (l (Pi.single i 1)) * X i, totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by simp), fun x => ?_⟩
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_C, eval_X, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul,
    mul_one]

/-- Functions of degree one do not raise the degree when they are inserted. -/
theorem HasPolynomialDegree.comp {τ : Type*} {g : (τ → ℝ) → σ → ℝ} (hf : HasPolynomialDegree n f)
    (hg : ∀ i, HasPolynomialDegree 1 fun x => g x i) : HasPolynomialDegree n fun x => f (g x) := by
  classical
  obtain ⟨p, hp, hpf⟩ := hf
  choose q hq hqg using hg
  refine ⟨bind₁ q p, le_trans ?_ hp, fun x => ?_⟩
  · conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine totalDegree_finsetSum_le fun m hm => ?_
    rw [bind₁_monomial]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (le_totalDegree hm))
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hq i))
  · refine Eq.trans ?_ (hpf (g x))
    rw [← show (fun i => eval x (q i)) = g x from funext fun i => hqg i x]
    exact eval₂Hom_bind₁ _ _ _ _

end QuantisationTheory.FiveTwo
