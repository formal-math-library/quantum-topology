import Canon.Lemmas.TemperleyLieb.TraceJonesWenzl

/-!
# The closure of Temperley–Lieb diagrams in an annulus

A diagram on `n` strands is closed up in an annulus by joining its `i`-th bottom point to its
`i`-th top point around the hole, for every `i`.  The result is a family of disjoint simple
loops; each of them either bounds a disc in the annulus (a trivial loop) or runs once around the
hole (an essential loop, parallel to the core).  In the Kauffman bracket skein module of the
annulus times an interval, a solid torus, a trivial loop is worth the loop value `δ` and `j`
essential loops are the `j`-th power of the core, so the closure of a diagram with `t` trivial
and `e` essential loops is `δ ^ t * X ^ e` in the polynomial ring in the core.

The two numbers are read off the double cover of the annulus.  The preimage of the closure of a
diagram `a` in the double cover is the closure of `a` stacked on `a`; a trivial loop has two
preimages and an essential loop has one.  So with `c` the number of loops of the closure of `a`
and `d` the number of loops of the closure of `a` stacked on `a`, there are `d - c` trivial and
`2 * c - d` essential loops.

## Main statements

* `TemperleyLiebB.Diagram.trivialLoops`, `TemperleyLiebB.Diagram.essentialLoops`: the numbers
  of trivial and of essential loops of the closure of a diagram in the annulus;
* `TemperleyLiebB.annularClosure`: the closure in the annulus as a linear map from the
  combinations of diagrams on `n` strands to the polynomials in the core;
* `TemperleyLiebB.annularClosure_compose_comm`: it does not see the order of a composite;
* `TemperleyLiebB.annularClosure_jonesWenzl`: the closure of the Jones–Wenzl element on `n`
  strands is the Chebyshev polynomial `S n` of the core.
-/

namespace TemperleyLiebB

open Polynomial

section Raw

variable {m n : ℕ}

/-- The closure of a pairing stacked on itself has at least as many loops, those closed in the
middle included, as the closure of the pairing. -/
theorem closureLoops_le_stack_self {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hf : IsPairing f ∅) :
    closureLoops f ≤ (stack f f).2 + closureLoops (stack f f).1 := by
  have e1 : (colMatrix Bool f * colMatrix Bool f).trace =
      2 ^ ((stack f f).2 + closureLoops (stack f f).1) := by
    rw [colMatrix_mul hf hf, Matrix.trace_smul, trace_colMatrix (isPairing_stack hf hf),
      Fintype.card_bool, smul_eq_mul, pow_add]
  have e0 : (colMatrix Bool f).trace = 2 ^ closureLoops f := by
    rw [trace_colMatrix hf, Fintype.card_bool]
  have hle : (colMatrix Bool f).trace ≤ (colMatrix Bool f * colMatrix Bool f).trace := by
    unfold Matrix.trace
    refine Finset.sum_le_sum fun Y _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply]
    calc colMatrix Bool f Y Y ≤ colMatrix Bool f Y Y * colMatrix Bool f Y Y := Nat.le_mul_self _
      _ ≤ ∑ Z, colMatrix Bool f Y Z * colMatrix Bool f Z Y :=
        Finset.single_le_sum (f := fun Z => colMatrix Bool f Y Z * colMatrix Bool f Z Y)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ Y)
  rw [e0, e1] at hle
  exact (Nat.pow_le_pow_iff_right (le_refl 2)).1 hle

/-- The closure of a stack of two strips, taken twice, does not depend on which of the two strips
is on top: the loops closed in the middle, counted twice, those closed when the stack is put on
itself and those of the closure are as many either way. -/
theorem stack_stack_self_comm {a : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    {b : Fin n ⊕ Fin m → Fin n ⊕ Fin m} (ha : IsPairing a ∅) (hb : IsPairing b ∅) :
    2 * (stack a b).2 + ((stack (stack a b).1 (stack a b).1).2 +
        closureLoops (stack (stack a b).1 (stack a b).1).1) =
      2 * (stack b a).2 + ((stack (stack b a).1 (stack b a).1).2 +
        closureLoops (stack (stack b a).1 (stack b a).1).1) := by
  have key : ∀ {m n : ℕ} {a : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
      {b : Fin n ⊕ Fin m → Fin n ⊕ Fin m} (_ : IsPairing a ∅) (_ : IsPairing b ∅),
      ((colMatrix Bool a * colMatrix Bool b) * (colMatrix Bool a * colMatrix Bool b)).trace =
        2 ^ (2 * (stack a b).2 + ((stack (stack a b).1 (stack a b).1).2 +
          closureLoops (stack (stack a b).1 (stack a b).1).1)) := by
    intro m n a b ha hb
    have hab := isPairing_stack ha hb
    rw [colMatrix_mul ha hb, Matrix.smul_mul, Matrix.mul_smul, colMatrix_mul hab hab,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_colMatrix (isPairing_stack hab hab), Fintype.card_bool]
    simp only [smul_eq_mul]
    rw [two_mul, pow_add, pow_add, pow_add]
    ring
  have e1 := key ha hb
  have e2 := key hb ha
  have e3 : ((colMatrix Bool a * colMatrix Bool b) * (colMatrix Bool a * colMatrix Bool b)).trace =
      ((colMatrix Bool b * colMatrix Bool a) * (colMatrix Bool b * colMatrix Bool a)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e1, e2] at e3
  exact Nat.pow_right_injective (le_refl 2) e3

end Raw

namespace Diagram

variable {m n : ℕ}

/-- The number of loops of the closure of a diagram stacked on itself, with the loops closed in
the middle: the number of loops of the preimage, in the double cover of the annulus, of the
closure of the diagram in the annulus. -/
def doubleLoops (a : Diagram n n) : ℕ :=
  a.loops a + (a.comp a).closureLoops

/-- The number of essential loops of the closure of a diagram in the annulus: the loops that run
once around the hole.  Each of them has one preimage in the double cover of the annulus and each
trivial loop has two, so this is twice the number of loops less the number of loops in the
double cover. -/
def essentialLoops (a : Diagram n n) : ℕ :=
  2 * a.closureLoops - a.doubleLoops

/-- The number of trivial loops of the closure of a diagram in the annulus: the loops that bound
a disc.  It is the number of loops in the double cover less the number of loops. -/
def trivialLoops (a : Diagram n n) : ℕ :=
  a.doubleLoops - a.closureLoops

/-- The double cover of the closure has at least as many loops as the closure. -/
theorem closureLoops_le_doubleLoops (a : Diagram n n) : a.closureLoops ≤ a.doubleLoops :=
  closureLoops_le_stack_self a.isPairing

/-- The loops in the double cover of the closure of a stack of two diagrams, with twice the
loops closed in the middle, do not depend on which of the two diagrams is on top. -/
theorem two_mul_loops_add_doubleLoops_comm (a : Diagram m n) (b : Diagram n m) :
    2 * a.loops b + (a.comp b).doubleLoops = 2 * b.loops a + (b.comp a).doubleLoops :=
  stack_stack_self_comm a.isPairing b.isPairing

/-- The essential loops of the closure of a stack of two diagrams do not depend on which of the
two is on top. -/
theorem essentialLoops_comp_comm (a : Diagram m n) (b : Diagram n m) :
    (a.comp b).essentialLoops = (b.comp a).essentialLoops := by
  have h1 := loops_add_closureLoops_comm a b
  have h2 := two_mul_loops_add_doubleLoops_comm a b
  unfold essentialLoops
  omega

/-- The loops closed by stacking `b` on `a` together with the trivial loops of the closure of
the result are as many as for `a` stacked on `b`. -/
theorem loops_add_trivialLoops_comm (a : Diagram m n) (b : Diagram n m) :
    a.loops b + (a.comp b).trivialLoops = b.loops a + (b.comp a).trivialLoops := by
  have h1 := loops_add_closureLoops_comm a b
  have h2 := two_mul_loops_add_doubleLoops_comm a b
  have h3 := closureLoops_le_doubleLoops (a.comp b)
  have h4 := closureLoops_le_doubleLoops (b.comp a)
  unfold trivialLoops
  omega

/-- The double cover of the closure of the identity diagram on `n` strands has `n` loops. -/
theorem doubleLoops_id (n : ℕ) : (Diagram.id n).doubleLoops = n := by
  unfold doubleLoops
  rw [loops_id_left, id_comp, closureLoops_id, zero_add]

/-- The closure of the identity diagram on `n` strands in the annulus has `n` essential
loops. -/
theorem essentialLoops_id (n : ℕ) : (Diagram.id n).essentialLoops = n := by
  unfold essentialLoops
  rw [doubleLoops_id, closureLoops_id]
  omega

/-- The closure of the identity diagram in the annulus has no trivial loop. -/
theorem trivialLoops_id (n : ℕ) : (Diagram.id n).trivialLoops = 0 := by
  unfold trivialLoops
  rw [doubleLoops_id, closureLoops_id, Nat.sub_self]

end Diagram

universe u

variable {k : Type u} [CommRing k]

/-- The closure in the annulus, as a linear map from the combinations of Temperley–Lieb diagrams
on `n` strands to the polynomials in one variable, the core of the annulus: a diagram whose
closure has `t` trivial and `e` essential loops goes to `δ ^ t * X ^ e`, where `δ` is the loop
value. -/
noncomputable def annularClosure (δ : k) (n : ℕ) : (Diagram n n →₀ k) →ₗ[k] k[X] :=
  Finsupp.lift k[X] k (Diagram n n) fun a => C (δ ^ a.trivialLoops) * X ^ a.essentialLoops

/-- The closure in the annulus of a multiple of a diagram. -/
theorem annularClosure_single (δ : k) {n : ℕ} (a : Diagram n n) (r : k) :
    annularClosure δ n (Finsupp.single a r) =
      C (r * δ ^ a.trivialLoops) * X ^ a.essentialLoops := by
  simp [annularClosure, Polynomial.smul_eq_C_mul, mul_assoc]

/-- The closure in the annulus of the identity diagram on `n` strands is the `n`-th power of the
core: `n` parallel copies of it. -/
theorem annularClosure_single_id (δ : k) (n : ℕ) :
    annularClosure δ n (Finsupp.single (Diagram.id n) 1) = X ^ n := by
  rw [annularClosure_single, Diagram.trivialLoops_id, Diagram.essentialLoops_id, pow_zero,
    mul_one, C_1, one_mul]

/-- The closure in the annulus of the unit of the Temperley–Lieb algebra on `n` strands is the
`n`-th power of the core. -/
theorem annularClosure_one (δ : k) (n : ℕ) : annularClosure δ n (1 : TL k δ n) = X ^ n :=
  annularClosure_single_id δ n

/-- The closure in the annulus of a composite of two combinations of diagrams does not depend on
the order of the factors. -/
theorem annularClosure_compose_comm (δ : k) {m n : ℕ} (x : Diagram m n →₀ k)
    (y : Diagram n m →₀ k) :
    annularClosure δ m (compose δ x y) = annularClosure δ n (compose δ y x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    rw [LinearMap.map_add₂, map_add, map_add, map_add, h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      rw [LinearMap.map_add₂, map_add, map_add, map_add, h₁, h₂]
    | single b s =>
      rw [compose_single_single, compose_single_single, annularClosure_single,
        annularClosure_single, Diagram.essentialLoops_comp_comm a b]
      congr 2
      calc r * s * δ ^ a.loops b * δ ^ (a.comp b).trivialLoops
          = r * s * δ ^ (a.loops b + (a.comp b).trivialLoops) := by rw [pow_add]; ring
        _ = s * r * δ ^ (b.loops a + (b.comp a).trivialLoops) := by
          rw [Diagram.loops_add_trivialLoops_comm a b, mul_comm r s]
        _ = s * r * δ ^ b.loops a * δ ^ (b.comp a).trivialLoops := by rw [pow_add]; ring

/-- The closure in the annulus is a trace on the Temperley–Lieb algebra: it takes the same
value on `x * y` and on `y * x`. -/
theorem annularClosure_mul_comm (δ : k) {n : ℕ} (x y : TL k δ n) :
    annularClosure δ n (x * y) = annularClosure δ n (y * x) :=
  annularClosure_compose_comm δ y x

/-- The linear form with the value `1` on `X ^ j` and `0` on the other powers of the variable
is the coefficient at `X ^ j`. -/
theorem traceSum_coeff_X_pow (j : ℕ) (p : k[X]) :
    traceSum (fun i => (X ^ i : k[X]).coeff j) p = p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, coeff_add]
  | monomial i a =>
    rw [traceSum_monomial, coeff_X_pow, coeff_monomial]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]

/-- **The closure of the Jones–Wenzl element in the annulus.**  When the Chebyshev values
`Δ 0, …, Δ (n - 1)` at the loop value are units, the closure in the annulus of the Jones–Wenzl
element on `n` strands is the Chebyshev polynomial `S n` of the core. -/
theorem annularClosure_jonesWenzl (δ : k) (n : ℕ)
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Chebyshev.S k j).eval δ)) :
    annularClosure δ n (jonesWenzl k δ n) = Chebyshev.S k n := by
  ext j
  have h := trace_jonesWenzl (δ := δ) n
    (fun m => (Polynomial.lcoeff k j).comp (annularClosure δ m))
    (fun m i hi x => congrArg (Polynomial.lcoeff k j)
      (annularClosure_compose_comm δ (Finsupp.single (Diagram.cupCap i hi) 1) x))
    (fun m i hi a => congrArg (Polynomial.lcoeff k j)
      (annularClosure_compose_comm δ a (Finsupp.single (Diagram.cupAt i hi) 1)))
    hΔ
  simp only [LinearMap.comp_apply, Polynomial.lcoeff_apply, annularClosure_single_id] at h
  exact h.trans (traceSum_coeff_X_pow j _)

end TemperleyLiebB
