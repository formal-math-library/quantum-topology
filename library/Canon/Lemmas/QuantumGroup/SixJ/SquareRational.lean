/-
The square of a quantum 6j-symbol is a rational function of the parameter.
-/
import Canon.Lemmas.QuantumGroup.SixJ.LeadingCoefficient

/-!
# Rationality of the square of the symbol

Away from finitely many values of `t = q^{1/2}` the square of the `6j`-symbol of any six rationals
is a quotient of two polynomials in `t`, whatever branches of the square roots are taken.

* `QuantumGroup.exists_rational_racahFunction_sq`: the square is rational.
-/

open Filter Polynomial Finset

noncomputable section

namespace QuantumGroup

/-- A complex function agreeing with a quotient of polynomials at all but finitely many points. -/
def IsRationalFunction (f : ℂ → ℂ) : Prop :=
  ∃ P Q : ℂ[X], Q ≠ 0 ∧ f =ᶠ[cofinite] fun t => P.eval t / Q.eval t

namespace IsRationalFunction

variable {f g : ℂ → ℂ}

/-- A nonzero polynomial vanishes at finitely many points only. -/
theorem eventually_eval_ne_zero {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∀ᶠ t in cofinite, Q.eval t ≠ 0 := by
  simpa [eventually_cofinite] using Q.finite_setOfPred_isRoot hQ

/-- Equality outside a finite set keeps rationality. -/
theorem congr (hf : IsRationalFunction f) (h : g =ᶠ[cofinite] f) : IsRationalFunction g :=
  let ⟨P, Q, hQ, hfe⟩ := hf
  ⟨P, Q, hQ, h.trans hfe⟩

/-- Constants are rational. -/
theorem const (c : ℂ) : IsRationalFunction fun _ => c :=
  ⟨C c, 1, one_ne_zero, .of_forall fun t => by simp⟩

/-- The variable is rational. -/
theorem id : IsRationalFunction fun t => t :=
  ⟨X, 1, one_ne_zero, .of_forall fun t => by simp⟩

/-- Products of rational functions are rational. -/
theorem mul (hf : IsRationalFunction f) (hg : IsRationalFunction g) :
    IsRationalFunction fun t => f t * g t := by
  obtain ⟨P, Q, hQ, hfe⟩ := hf
  obtain ⟨P', Q', hQ', hge⟩ := hg
  refine ⟨P * P', Q * Q', mul_ne_zero hQ hQ', ?_⟩
  filter_upwards [hfe, hge] with t h h'
  simp [h, h', div_mul_div_comm]

/-- Inverses of rational functions are rational. -/
theorem inv (hf : IsRationalFunction f) : IsRationalFunction fun t => (f t)⁻¹ := by
  obtain ⟨P, Q, hQ, hfe⟩ := hf
  rcases eq_or_ne P 0 with rfl | hP
  · exact (const 0).congr <| hfe.mono fun t h => by simp [h]
  · exact ⟨Q, P, hP, hfe.mono fun t h => by simp [h]⟩

/-- Sums of rational functions are rational. -/
theorem add (hf : IsRationalFunction f) (hg : IsRationalFunction g) :
    IsRationalFunction fun t => f t + g t := by
  obtain ⟨P, Q, hQ, hfe⟩ := hf
  obtain ⟨P', Q', hQ', hge⟩ := hg
  refine ⟨P * Q' + Q * P', Q * Q', mul_ne_zero hQ hQ', ?_⟩
  filter_upwards [hfe, hge, eventually_eval_ne_zero hQ, eventually_eval_ne_zero hQ'] with
    t h h' hn hn'
  simp [h, h', div_add_div _ _ hn hn']

/-- Finite products of rational functions are rational. -/
theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, IsRationalFunction (F i)) :
    IsRationalFunction fun t => ∏ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Finite sums of rational functions are rational. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, IsRationalFunction (F i)) :
    IsRationalFunction fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Powers of rational functions are rational. -/
theorem pow (hf : IsRationalFunction f) (n : ℕ) : IsRationalFunction fun t => f t ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

end IsRationalFunction

/-- The quantum factorial, as a function of the parameter, is rational. -/
theorem isRationalFunction_balancedFactorial (k : ℕ) :
    IsRationalFunction fun t => if h : t = 0 then 0 else balancedFactorial (Units.mk0 t h) k := by
  have hq : ∀ j, IsRationalFunction (quantumQuotient j) := fun j => by
    have h := fun m : ℕ => ((IsRationalFunction.id.pow m).add
      ((IsRationalFunction.const (-1)).mul (IsRationalFunction.id.pow m).inv))
    exact ((h j).mul (h 1).inv).congr <| .of_forall fun t => by
      simp [quantumQuotient, div_eq_mul_inv, sub_eq_add_neg]
  refine (IsRationalFunction.prod (range k) fun j _ => hq (j + 1)).congr ?_
  have h : ∀ᶠ t : ℂ in cofinite, t ≠ 0 ∧ t - t⁻¹ ≠ 0 := by
    filter_upwards [(Set.toFinite ({0, 1, -1} : Set ℂ)).compl_mem_cofinite] with t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    refine ⟨ht.1, sub_ne_zero.2 fun h => ?_⟩
    rcases mul_self_eq_one_iff.1 (by rw [← mul_inv_cancel₀ ht.1, ← h] : t * t = 1) with h | h
    exacts [ht.2.1 h, ht.2.2 h]
  filter_upwards [h] with t ht
  rw [dif_neg ht.1, balancedFactorial_mk0_eq ht.1 ht.2]

/-- Racah's sum is a rational function of the parameter. -/
theorem isRationalFunction_racahSumFunction (b : Fin 6 → ℚ) :
    IsRationalFunction (racahSumFunction b) := by
  have hP := isRationalFunction_balancedFactorial
  refine IsRationalFunction.congr (f := fun t => racahSum
    (fun k => if h : t = 0 then 0 else balancedFactorial (Units.mk0 t h) k)
    ⌊2 * b 0⌋₊ ⌊2 * b 1⌋₊ ⌊2 * b 2⌋₊ ⌊2 * b 3⌋₊ ⌊2 * b 4⌋₊ ⌊2 * b 5⌋₊) ?_ ?_
  · simp only [racahSum, div_eq_mul_inv]
    exact IsRationalFunction.sum _ fun z _ => ((IsRationalFunction.const _).mul (hP _)).mul
      ((IsRationalFunction.prod _ fun a _ => hP _).mul
        (IsRationalFunction.prod _ fun a _ => hP _)).inv
  · filter_upwards [(Set.toFinite ({0} : Set ℂ)).compl_mem_cofinite] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [racahSumFunction, dif_neg ht]

/-- The square of a triangle coefficient is a rational function of the parameter. -/
theorem isRationalFunction_triangleSqFunction (b₀ b₁ b₂ : ℚ) :
    IsRationalFunction (triangleSqFunction b₀ b₁ b₂) := by
  have hP := isRationalFunction_balancedFactorial
  refine ((((hP ⌊b₀ + b₁ - b₂⌋₊).mul (hP ⌊b₀ + b₂ - b₁⌋₊)).mul (hP ⌊b₁ + b₂ - b₀⌋₊)).mul
    (hP (⌊b₀ + b₁ + b₂⌋₊ + 1)).inv).congr ?_
  filter_upwards [(Set.toFinite ({0} : Set ℂ)).compl_mem_cofinite] with t ht
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  simp only [triangleSqFunction, dif_neg ht, spinTriangleCoefficient, cpow_half_sq]
  ring

/-- **The square of the `6j`-symbol is a rational function of `t = q^{1/2}`**: two polynomials
give it outside a finite set. -/
theorem exists_rational_racahFunction_sq (b : Fin 6 → ℚ) :
    ∃ P Q : ℂ[X], Q ≠ 0 ∧ ∀ᶠ t in cofinite, racahFunction b t ^ 2 = P.eval t / Q.eval t := by
  by_cases hb : IsAdmissibleSpinTuple b
  swap
  · exact ⟨0, 1, one_ne_zero, .of_forall fun t => by simp [racahFunction, hb]⟩
  refine IsRationalFunction.congr ((IsRationalFunction.const
    ((Complex.I ^ (-⌊2 * (b 0 + b 1 + b 2 + b 3 + b 4 + b 5)⌋)) ^ 2)).mul
      (((isRationalFunction_racahSumFunction b).pow 2).mul
        ((((isRationalFunction_triangleSqFunction (b 0) (b 1) (b 2)).mul
          (isRationalFunction_triangleSqFunction (b 0) (b 4) (b 5))).mul
            (isRationalFunction_triangleSqFunction (b 3) (b 1) (b 5))).mul
              (isRationalFunction_triangleSqFunction (b 3) (b 4) (b 2))))) ?_
  filter_upwards [(Set.toFinite ({0} : Set ℂ)).compl_mem_cofinite] with t ht
  exact racahFunction_sq hb ht

end QuantumGroup
