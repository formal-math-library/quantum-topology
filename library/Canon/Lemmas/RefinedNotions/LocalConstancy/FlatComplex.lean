/-
Complexes of differential operators on the maps of the line that vanish near a point.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.FlatLine

/-!
# Complexes on flat maps of the line

Up to the operators `u ↦ (∫_a β ⬝ u) c` and their sums, `r` integrals undo `r` derivatives and kill
fewer ones.  So a complex of differential operators whose leading coefficients split is
contractible on the maps that vanish near `a`.

## Main definitions

* `RefinedNotions.FlatLine.HasSymbol`: products with a matrix up to these operators.

## Main results

* `RefinedNotions.FlatLine.hasSymbol_pow`: integrals undo derivatives.
* `RefinedNotions.FlatLine.exists_contraction`: the contraction.
-/

open scoped ContDiff Topology Matrix
open Set Filter MeasureTheory

noncomputable section

namespace RefinedNotions.FlatLine

variable {N : ℕ} {a : ℝ}

/-- An operator is the product with a smooth matrix up to operators in `volterra`. -/
def HasSymbol (M : smoothMatrices N) (X : Module.End ℝ (flatMaps N a)) : Prop :=
  ∃ R ∈ volterra N a, X = multiply M + R

namespace HasSymbol

variable {M M' : smoothMatrices N} {X X' : Module.End ℝ (flatMaps N a)}

/-- The operators in `volterra` have symbol zero. -/
theorem of_mem (hX : X ∈ volterra N a) : HasSymbol 0 X := ⟨X, hX, by simp⟩

/-- The symbol of a product is the matrix. -/
theorem multiply (M : smoothMatrices N) : HasSymbol (a := a) M (multiply M) :=
  ⟨0, zero_mem _, (add_zero _).symm⟩

/-- Symbols add. -/
theorem add (h : HasSymbol M X) (h' : HasSymbol M' X') : HasSymbol (M + M') (X + X') := by
  obtain ⟨R, hR, rfl⟩ := h
  obtain ⟨R', hR', rfl⟩ := h'
  exact ⟨R + R', add_mem hR hR', by rw [map_add, add_add_add_comm]⟩

/-- The symbol of a finite sum. -/
theorem sum {ι : Type*} (s : Finset ι) {M : ι → smoothMatrices N}
    {X : ι → Module.End ℝ (flatMaps N a)} (h : ∀ i ∈ s, HasSymbol (M i) (X i)) :
    HasSymbol (∑ i ∈ s, M i) (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_mem (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Symbols multiply. -/
theorem mul (h : HasSymbol M X) (h' : HasSymbol M' X') : HasSymbol (M * M') (X * X') := by
  obtain ⟨R, hR, rfl⟩ := h
  obtain ⟨R', hR', rfl⟩ := h'
  exact ⟨FlatLine.multiply M * R' + (R * FlatLine.multiply M' + R * R'),
    add_mem (multiply_mul_mem M hR') (add_mem (mul_multiply_mem M' hR) (mul_mem hR hR')),
    by rw [map_mul]; noncomm_ring⟩

end HasSymbol

/-- The derivative of a smooth matrix. -/
def derivMatrix (M : smoothMatrices N) : smoothMatrices N :=
  ⟨fun t => Matrix.of fun i j => deriv (fun s => M.1 s i j) t, fun i j =>
    (contDiff_infty_iff_deriv.1 (M.2 i j)).2⟩

/-- The product rule. -/
theorem derivative_mul_multiply (M : smoothMatrices N) :
    (derivative * multiply M : Module.End ℝ (flatMaps N a)) =
      multiply M * derivative + multiply (derivMatrix M) := by
  refine LinearMap.ext fun u => Subtype.ext <| funext fun t => ?_
  have h : ∀ i, HasDerivAt (fun t => ∑ j, M.1 t i j * u.1 t j)
      (∑ j, (deriv (fun s => M.1 s i j) t * u.1 t j + M.1 t i j * deriv u.1 t j)) t := fun i =>
    HasDerivAt.fun_sum fun j _ => ((contDiff_infty_iff_deriv.1 (M.2 i j)).1 t).hasDerivAt.fun_mul
      (hasDerivAt_pi.1 ((contDiff_infty_iff_deriv.1 u.2.1).1 t).hasDerivAt j)
  refine (hasDerivAt_pi.2 h).deriv.trans ?_
  funext i
  rw [Finset.sum_add_distrib, add_comm]
  rfl

/-- Integrals with a matrix undo as many derivatives up to `volterra`. -/
theorem hasSymbol_pow {k r : ℕ} (hk : k ≤ r) (M : smoothMatrices N) :
    HasSymbol (a := a) (if k = r then M else 0) (primitive ^ r * multiply M * derivative ^ k) := by
  induction k generalizing r M with
  | zero =>
    rcases r.eq_zero_or_pos with rfl | hr
    · simpa using HasSymbol.multiply M
    · rw [if_neg hr.ne, pow_zero, mul_one]
      refine HasSymbol.of_mem (mul_multiply_mem M ?_)
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      clear hr hk
      induction s with
      | zero => simpa using primitive_mem
      | succ s ih =>
        rw [pow_succ]
        exact mul_mem ih primitive_mem
  | succ k ih =>
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h : (primitive ^ (s + 1) * multiply M * derivative ^ (k + 1) :
        Module.End ℝ (flatMaps N a)) = primitive ^ s * multiply M * derivative ^ k +
          primitive ^ (s + 1) * multiply (-derivMatrix M) * derivative ^ k := by
      have h1 : (multiply M * derivative : Module.End ℝ (flatMaps N a)) =
          derivative * multiply M + multiply (-derivMatrix M) := by
        rw [derivative_mul_multiply, add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
      rw [pow_succ' derivative, mul_assoc, ← mul_assoc (multiply M), h1, add_mul, mul_add,
        pow_succ primitive, mul_assoc _ primitive, ← mul_assoc primitive, ← mul_assoc primitive,
        primitive_mul_derivative]
      simp only [one_mul, mul_assoc]
    have h2 := (ih (Nat.succ_le_succ_iff.1 hk) M).add (ih (by omega : k ≤ s + 1) (-derivMatrix M))
    rw [if_neg (by omega : k ≠ s + 1), add_zero, ← h] at h2
    simpa using h2

/-- Derivatives undo integrals up to `volterra`. -/
theorem hasSymbol_derivative_pow_mul {k r : ℕ} (hk : k ≤ r) :
    HasSymbol (N := N) (a := a) (if k = r then 1 else 0) (derivative ^ k * primitive ^ r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : (derivative ^ k * primitive ^ (k + m) : Module.End ℝ (flatMaps N a)) =
      primitive ^ m := by
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, add_right_comm, pow_succ', mul_assoc, ← mul_assoc derivative,
        derivative_mul_primitive, one_mul, ih]
  rw [h]
  simpa [eq_comm] using hasSymbol_pow (N := N) (a := a) (Nat.zero_le m) 1

/-- A complex on the flat maps with a splitting of its leading coefficients is contractible, by an
operator that is a product up to `volterra`. -/
theorem exists_contraction {S : Finset ℤ} {r : ℤ → ℕ} {A : ℤ → ℕ → smoothMatrices N}
    {π : ℤ → smoothMatrices N} {P τ : smoothMatrices N} {q : Module.End ℝ (flatMaps N a)}
    (hπJ : ∀ p, multiply (π p) * primitive =
      (primitive * multiply (π p) : Module.End ℝ (flatMaps N a)))
    (hq : ∀ p, q * multiply (π p) = ∑ k ∈ Finset.range (r p + 1), multiply (A p k) * derivative ^ k)
    (hπq : ∀ p, multiply (π (p + 1)) * q = q * multiply (π p))
    (hτ : ∀ p, π p * τ = τ * π (p + 1))
    (hτP : (∑ p ∈ S, A p (r p)) * τ + τ * ∑ p ∈ S, A p (r p) = P)
    (hPq : multiply P * q = q) (hqP : q * multiply P = q) (hqq : q * q = 0) (hPP : P * P = P) :
    ∃ M h, HasSymbol M h ∧ q * h + h * q = multiply P := by
  let h₀ : Module.End ℝ (flatMaps N a) := ∑ p ∈ S, primitive ^ r p * multiply (π p * τ)
  have hr : ∀ p, ∀ k ∈ Finset.range (r p + 1), k ≤ r p := fun p k hk =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hsum : ∀ p (f : ℕ → smoothMatrices N),
      ∑ k ∈ Finset.range (r p + 1), (if k = r p then f k else 0) = f (r p) := fun p f => by simp
  have h1 : HasSymbol ((∑ p ∈ S, A p (r p)) * τ) (q * h₀) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine HasSymbol.sum _ fun p _ => ?_
    have h : q * (primitive ^ r p * multiply (π p * τ)) = (∑ k ∈ Finset.range (r p + 1),
        multiply (A p k) * (derivative ^ k * primitive ^ r p)) * multiply τ := by
      have h' : (primitive ^ r p * multiply (π p) : Module.End ℝ (flatMaps N a)) =
          multiply (π p) * primitive ^ r p := (Commute.pow_right (hπJ p) (r p)).symm
      rw [map_mul, ← mul_assoc, ← mul_assoc, mul_assoc q, h', ← mul_assoc, hq, Finset.sum_mul]
      simp only [mul_assoc]
    rw [h, ← hsum p (A p)]
    refine (HasSymbol.sum _ fun k hk => ?_).mul (.multiply τ)
    simpa using (HasSymbol.multiply (A p k)).mul (hasSymbol_derivative_pow_mul (hr p k hk))
  have h2 : HasSymbol (τ * ∑ p ∈ S, A p (r p)) (h₀ * q) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine HasSymbol.sum _ fun p _ => ?_
    have h : primitive ^ r p * multiply (π p * τ) * q = ∑ k ∈ Finset.range (r p + 1),
        primitive ^ r p * multiply (τ * A p k) * derivative ^ k := by
      rw [hτ, map_mul, mul_assoc, mul_assoc, hπq, hq, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc, map_mul]
    rw [h, ← hsum p fun k => τ * A p k]
    exact HasSymbol.sum _ fun k hk => hasSymbol_pow (hr p k hk) _
  obtain ⟨R, hR, hK⟩ := h1.add h2
  obtain ⟨R', hR', hRR', hR'R⟩ := exists_inverse hR
  rw [hτP] at hK
  have hc : (1 + R) * q = q * (1 + R) := by
    have h3 : (multiply P + R) * q = q * (multiply P + R) := by
      rw [← hK, add_mul, mul_add, mul_assoc h₀, hqq, ← mul_assoc q q, hqq]
      simp [mul_assoc]
    rw [add_mul, mul_add, hPq, hqP] at h3
    rw [add_mul, mul_add, one_mul, mul_one, h3]
  have hc' : q * (1 + R') = (1 + R') * q := by
    calc q * (1 + R') = (1 + R') * ((1 + R) * q) * (1 + R') := by
          rw [← mul_assoc, hR'R, one_mul]
      _ = _ := by rw [hc, mul_assoc, mul_assoc, hRR', mul_one]
  have hs : HasSymbol (∑ p ∈ S, if 0 = r p then π p * τ else 0) h₀ :=
    HasSymbol.sum _ fun p _ => by simpa using hasSymbol_pow (Nat.zero_le (r p)) (π p * τ)
  have h1' : HasSymbol (a := a) 1 (1 + R') := ⟨R', hR', by rw [map_one]⟩
  refine ⟨_, (1 + R') * h₀ * multiply P, (h1'.mul hs).mul (.multiply P), ?_⟩
  have h3 : (multiply P + R) * multiply P = (1 + R) * multiply P := by
    rw [add_mul, add_mul, one_mul, ← map_mul, hPP]
  generalize 1 + R' = T at hc' hR'R ⊢
  calc q * (T * h₀ * multiply P) + T * h₀ * multiply P * q
      = q * T * (h₀ * multiply P) + T * (h₀ * (multiply P * q)) := by simp only [mul_assoc]
    _ = T * ((q * h₀ + h₀ * q) * multiply P) := by
        rw [hc', hPq]
        nth_rw 2 [← hqP]
        simp only [mul_assoc, add_mul, mul_add]
    _ = multiply P := by rw [hK, h3, ← mul_assoc, hR'R, one_mul]

end RefinedNotions.FlatLine
