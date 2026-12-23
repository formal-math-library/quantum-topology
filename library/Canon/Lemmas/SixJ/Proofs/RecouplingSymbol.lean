/-
The `6j`-symbols are the coefficients of the recoupling of three modules of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumSl2.VerlindePositivity
import Canon.Lemmas.SixJ.Normalisation
import Canon.Lemmas.SixJ.Proofs.Recoupling

/-!
# The `6j`-symbols as recoupling coefficients

The morphism from `V_d` to `V_a ⊗ V_b ⊗ V_c` through `V_a ⊗ V_n` is a combination of the morphisms
through `V_m ⊗ V_c`, in one way only.  In the normalisation with tetrahedral symmetry its
coefficients are the values of Racah's formula: the classical symbols at `q = 1`, and the quantum
ones in the Verlinde category at `q = e^{πi/r}`.

* `SixJ.Normalisation.rightTree_eq_sum_iff_wignerSixJ`
* `SixJ.Normalisation.rightTree_eq_sum_iff_unitarySixJ`
-/

noncomputable section

namespace SixJ.Normalisation

open CategoryTheory MonoidalCategory QuantumGroup Published3.QuantumSl2
open _root_.QuantumSl2 (TiltingCat VerlindeCat)
open TuraevViro (Admissible theta tet)

/-- The coefficients of a recoupling, in the normalisation with tetrahedral symmetry. -/
theorem eq_iff_racahFormula_eq {fact : ℕ → ℝ} {r : ℕ} (hpos : ∀ j < r, 0 < fact j) {A : ℂˣ}
    (hfact : ∀ j, QuantumGroup.qFactorial (A ^ 2) j = (fact j : ℂ)) {a b c d m n : ℕ}
    (h₁ : Admissible r a b m) (h₂ : Admissible r m c d) (h₃ : Admissible r b c n)
    (h₄ : Admissible r a n d)
    (hq : ∀ j : ℕ, 0 < j → j < r → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0) (x : ℂ) :
    x = (-1) ^ m * QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) * tet A m c d n a b /
        (theta A a b m * theta A m c d) ↔
      (racahFormula fact ![(a : ℚ) / 2, b / 2, m / 2, c / 2, d / 2, n / 2] : ℂ) =
        (-1) ^ ((a + b + c + d) / 2) / QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) *
          √‖theta A a b m * theta A m c d / (theta A b c n * theta A a n d)‖ * x := by
  have hm : QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) ≠ 0 := hq _ m.succ_pos h₁.2.2.1
  rw [racahFormula_eq_mul hpos hfact h₁ h₂ h₃ h₄ hm, eq_comm]
  refine (mul_right_inj' (mul_ne_zero (div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hm)
    (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (norm_pos_iff.2 ?_))))).symm
  exact div_ne_zero (mul_ne_zero (theta_ne_zero hq h₁) (theta_ne_zero hq h₂))
    (mul_ne_zero (theta_ne_zero hq h₃) (theta_ne_zero hq h₄))

section Level

variable {r : ℕ} {A : ℂˣ}

/-- The quantum integers at `e^{πi/r}` are quotients of sines. -/
theorem qInt_eq_sin (hr : 2 ≤ r) (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / r))
    (n : ℤ) : QuantumGroup.qInt (A ^ 2) n =
      ((Real.sin (n * (Real.pi / r)) / Real.sin (Real.pi / r) : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) < r := by positivity
  refine qInt_eq_sin_div_sin _ _ ?_ (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos (by exact_mod_cast hr))).ne' n
  rw [Units.val_pow_eq_pow_val, hA]
  congr 1
  push_cast
  ring

/-- The quantum factorials at `e^{πi/r}`. -/
theorem qFactorial_eq_sineFactorial (hr : 2 ≤ r)
    (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / r)) (n : ℕ) :
    QuantumGroup.qFactorial (A ^ 2) n = (sineFactorial r n : ℂ) := by
  rw [QuantumGroup.qFactorial, sineFactorial, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [qInt_eq_sin hr hA]
  congr 3
  push_cast
  ring

/-- The quantum factorials below the level are positive. -/
theorem sineFactorial_pos (n : ℕ) (hn : n < r) : 0 < sineFactorial r n := by
  refine Finset.prod_pos fun m hm => ?_
  have hm' : m + 1 < r := by have := Finset.mem_range.1 hm; omega
  have h1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos h1))
  rw [div_lt_iff₀ (by linarith)]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hm') Real.pi_pos

variable {a b c d n : ℕ}
  {ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hd : ∀ j : ℕ, 1 ≤ j → j ≤ d → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hm : ∀ m : Fin r, ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}

/-- **The quantum `6j`-symbols are the recoupling coefficients** of the Verlinde category at
`q = e^{πi/r}`, in the normalisation with tetrahedral symmetry. -/
theorem rightTree_eq_sum_iff_unitarySixJ (hr : 2 ≤ r)
    (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / r))
    (h₁ : Admissible r b c n) (h₂ : Admissible r a n d) (C : Fin r → ℂ) :
    (VerlindeCat.functor A).map (rightTree (A ^ 2) ha hb hc hd hn) =
      ∑ m ∈ {m : Fin r | Admissible r a b m ∧ Admissible r m c d},
        C m • (VerlindeCat.functor A).map (leftTree (A ^ 2) ha hb hc hd (hm m)) ↔
    ∀ m : Fin r, Admissible r a b m → Admissible r m c d →
      (unitarySixJ r ![(a : ℚ) / 2, b / 2, m / 2, c / 2, d / 2, n / 2] : ℂ) =
        (-1) ^ ((a + b + c + d) / 2) / QuantumGroup.qInt (A ^ 2) (m + 1 : ℕ) *
          √‖theta A a b m * theta A m c d / (theta A b c n * theta A a n d)‖ * C m := by
  have hA' : IsPrimitiveRoot ((A : ℂ) ^ 4) r := by
    rw [show (A : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r) by
      rw [show (A : ℂ) ^ 4 = ((A : ℂ) ^ 2) ^ 2 by ring, hA, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring]
    exact Complex.isPrimitiveRoot_exp r (by omega)
  rw [functor_map_rightTree_eq_sum_iff hr hA' h₁ h₂]
  exact forall_congr' fun m => forall_congr' fun h₃ => forall_congr' fun h₄ =>
    eq_iff_racahFormula_eq sineFactorial_pos (qFactorial_eq_sineFactorial hr hA) h₃ h₄ h₁ h₂
      (qInt_ne_zero_of_isPrimitiveRoot hr hA') (C m)

end Level

section Classical

/-- Halves of three natural numbers are admissible spins exactly if the numbers are admissible at a
high level. -/
theorem isAdmissibleSpinTriple_half_iff_admissible {i j k r : ℕ} (h : i + j + 2 ≤ r) :
    IsAdmissibleSpinTriple ((i : ℚ) / 2) (j / 2) (k / 2) ↔ Admissible r i j k := by
  constructor
  · rintro ⟨-, h1, h2, h3, N, hN⟩
    have e1 : k ≤ i + j := by exact_mod_cast (by linarith : (k : ℚ) ≤ i + j)
    have e2 : j ≤ i + k := by exact_mod_cast (by linarith : (j : ℚ) ≤ i + k)
    have e3 : i ≤ j + k := by exact_mod_cast (by linarith : (i : ℚ) ≤ j + k)
    have e4 : i + j + k = N + N := by exact_mod_cast (by linarith : (i : ℚ) + j + k = N + N)
    exact ⟨by omega, by omega, by omega, e1, e3, by omega, ⟨N, e4⟩, by omega⟩
  · rintro ⟨-, -, -, h4, h5, h6, ⟨N, hN⟩, -⟩
    have e1 : (k : ℚ) ≤ i + j := by exact_mod_cast h4
    have e2 : (i : ℚ) ≤ j + k := by exact_mod_cast h5
    have e3 : (j : ℚ) ≤ k + i := by exact_mod_cast h6
    have e4 : (i : ℚ) + j + k = N + N := by exact_mod_cast hN
    exact ⟨⟨i, j, k, by ring, by ring, by ring⟩, by linarith, by linarith, by linarith, N,
      by linarith⟩

/-- The vertex of three colours that are not admissible is zero. -/
theorem weylVertex_eq_zero {k : Type*} [Field k] {q : kˣ} {a b c r : ℕ} (h : a + b + 2 ≤ r)
    (habc : ¬ Admissible r a b c)
    {ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    {hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → QuantumGroup.qInt q (j : ℤ) ≠ 0} :
    weylVertex q ha hb hc = 0 := by
  have h0 : ¬ GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c] := by
    rintro ⟨-, h2, s, h3⟩
    have h4 : (a : ℤ) ≤ b + c := h2 0
    have h5 : (b : ℤ) ≤ c + a := h2 1
    have h6 : (c : ℤ) ≤ a + b := h2 2
    have h7 : (a : ℤ) + b + c = s + s := h3
    refine habc ?_
    simp only [Admissible, Nat.even_iff]
    omega
  have key : ∀ {B C D E : TiltingCat q} (i : B ⟶ C) {x : C ⟶ D} (f : D ⟶ E), x = 0 →
      i ≫ x ≫ f = 0 := fun i x f h => by rw [h, Limits.zero_comp, Limits.comp_zero]
  exact key _ _ ((congrArg (diagramHom q) (dif_neg h0)).trans (map_zero (diagramHom q)))

/-- Recoupling of small colours, as a sum over all colours. -/
theorem rightTree_eq_sum_range_iff {k : Type*} [Field k] {q A : kˣ} (hA : A ^ 2 = q)
    {a b c d n r : ℕ}
    {ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    {hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    {hd : ∀ j : ℕ, 1 ≤ j → j ≤ d → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    {hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    {hm : ∀ m j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt q (j : ℤ) ≠ 0}
    (habc : a + b + c + 1 < r) (h₁ : Admissible r b c n) (h₂ : Admissible r a n d)
    (C : ℕ → k) :
    rightTree q ha hb hc hd hn =
      ∑ m ∈ Finset.range (a + b + 1), C m • leftTree q ha hb hc hd (hm m) ↔
    ∀ m : ℕ, Admissible r a b m → Admissible r m c d →
      C m = (-1) ^ m * QuantumGroup.qInt q (m + 1 : ℕ) * tet A m c d n a b /
        (theta A a b m * theta A m c d) := by
  subst hA
  have h0 : ∑ m ∈ Finset.range (a + b + 1), C m • leftTree (A ^ 2) ha hb hc hd (hm m) =
      ∑ m ∈ {m : Fin r | Admissible r a b m ∧ Admissible r m c d},
        C m • leftTree (A ^ 2) ha hb hc hd (hm m) := by
    have hz : ∀ m, ¬ (Admissible r a b m ∧ Admissible r m c d) →
        C m • leftTree (A ^ 2) ha hb hc hd (hm m) = 0 := fun m h => by
      by_cases h3 : Admissible r a b m
      · rw [leftTree, weylVertex_eq_zero (by have := h3.2.2.2.1; omega) (fun h4 => h ⟨h3, h4⟩),
          Limits.zero_comp, smul_zero]
      · rw [leftTree, weylVertex_eq_zero (by omega) h3, MonoidalPreadditive.zero_whiskerRight,
          Limits.zero_comp, Limits.comp_zero, smul_zero]
    refine Eq.trans ?_ (Finset.sum_filter_of_ne fun (m : Fin r) _ h =>
      not_imp_comm.1 (hz m) h).symm
    rw [Fin.sum_univ_eq_sum_range fun m => C m • leftTree (A ^ 2) ha hb hc hd (hm m)]
    exact Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m _ h =>
      hz m fun h3 => h (Finset.mem_range.2 (by have := h3.1.2.2.2.1; omega))
  rw [h0, rightTree_eq_sum_iff (fun j h1 _ => hm j j h1 le_rfl) habc h₁ h₂ fun m => C m]
  exact ⟨fun h m h3 h4 => h ⟨m, by have := h3.2.2.1; omega⟩ h3 h4, fun h m => h m⟩

variable {a b c d n : ℕ}
  {ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt (1 : ℂˣ) (j : ℤ) ≠ 0}
  {hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → QuantumGroup.qInt (1 : ℂˣ) (j : ℤ) ≠ 0}
  {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → QuantumGroup.qInt (1 : ℂˣ) (j : ℤ) ≠ 0}
  {hd : ∀ j : ℕ, 1 ≤ j → j ≤ d → QuantumGroup.qInt (1 : ℂˣ) (j : ℤ) ≠ 0}
  {hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (1 : ℂˣ) (j : ℤ) ≠ 0}
  {hm : ∀ m j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt (1 : ℂˣ) (j : ℤ) ≠ 0}

/-- **The classical `6j`-symbols are the recoupling coefficients** of the irreducible
representations of `sl₂`, in the normalisation with tetrahedral symmetry. -/
theorem rightTree_eq_sum_iff_wignerSixJ
    (h₁ : IsAdmissibleSpinTriple ((b : ℚ) / 2) (c / 2) (n / 2))
    (h₂ : IsAdmissibleSpinTriple ((a : ℚ) / 2) (n / 2) (d / 2)) (C : ℕ → ℂ) :
    rightTree (1 : ℂˣ) ha hb hc hd hn =
      ∑ m ∈ Finset.range (a + b + 1), C m • leftTree (1 : ℂˣ) ha hb hc hd (hm m) ↔
    ∀ m : ℕ, IsAdmissibleSpinTriple ((a : ℚ) / 2) (b / 2) (m / 2) →
      IsAdmissibleSpinTriple ((m : ℚ) / 2) (c / 2) (d / 2) →
      (wignerSixJ ![(a : ℚ) / 2, b / 2, m / 2, c / 2, d / 2, n / 2] : ℂ) =
        (-1) ^ ((a + b + c + d) / 2) / (m + 1) *
          √‖theta (1 : ℂˣ) a b m * theta 1 m c d / (theta 1 b c n * theta 1 a n d)‖ * C m := by
  have hr : b + c + 2 ≤ a + b + c + 2 := by omega
  rw [isAdmissibleSpinTriple_half_iff_admissible hr] at h₁
  rw [isAdmissibleSpinTriple_half_iff_admissible (r := a + b + c + 2)
    (by have := h₁.2.2.2.1; omega)] at h₂
  have hfact : ∀ j, QuantumGroup.qFactorial ((1 : ℂˣ) ^ 2) j = ((j.factorial : ℝ) : ℂ) :=
    fun j => by
      rw [one_pow, QuantumGroup.qFactorial, ← Finset.prod_range_add_one_eq_factorial]
      push_cast
      exact Finset.prod_congr rfl fun i _ => by rw [qInt_one_unit]; push_cast; rfl
  have hq : ∀ j : ℕ, 0 < j → j < a + b + c + 2 →
      QuantumGroup.qInt ((1 : ℂˣ) ^ 2) (j : ℤ) ≠ 0 := fun j h0 _ => by
    rw [one_pow]
    exact hm j j h0 le_rfl
  rw [rightTree_eq_sum_range_iff (one_pow 2) (r := a + b + c + 2) (by omega) h₁ h₂]
  refine forall_congr' fun m => ?_
  rw [isAdmissibleSpinTriple_half_iff_admissible (r := a + b + c + 2) (by omega)]
  refine forall_congr' fun h₃ => ?_
  rw [isAdmissibleSpinTriple_half_iff_admissible (r := a + b + c + 2)
    (by have := h₃.2.2.2.1; omega)]
  refine forall_congr' fun h₄ => ?_
  have h5 := eq_iff_racahFormula_eq (fun j _ => by positivity) hfact h₃ h₄ h₁ h₂ hq (C m)
  rw [one_pow, qInt_one_unit] at h5
  rw [qInt_one_unit, h5, wignerSixJ]
  push_cast
  rfl

end Classical

end SixJ.Normalisation
