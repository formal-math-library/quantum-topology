import Canon.Lemmas.RingTheory.GradedCompletionSum
import Canon.Lemmas.RingTheory.PowerSeries.ExpFormula

/-!
# The exponential of an operator that raises the degree of a graded completion

Let `E` be a linear operator on the graded completion of a graded algebra over a field of
characteristic zero that raises the degree: it sends the elements without terms of degree
below `n` to elements without terms of degree below `n + 1`. Then the series
`exp E = ∑ E ^ n / n!` of operators can be summed.

## Main definitions

* `GradedCompletion.RaisesDegree E`: the operator `E` raises the degree.
* `GradedCompletion.expOp E`: the operator `exp E`.

## Main statements

* `GradedCompletion.expOp_mul`, `GradedCompletion.expOp_exp`: the exponential of a derivation
  that raises the degree is multiplicative and commutes with the exponential of the completion.
* `GradedCompletion.expOp_add_mulLeft`: for a derivation `d` that raises the degree and an
  element `c` without a term of degree `0` whose iterated derivatives commute with each other,
  `exp (d + c ·) a = exp (∑ (d ^ m) c / (m + 1)!) * exp d a`.
* `GradedCompletion.map_expOp`: a linear map of completions that does not lower the starting
  degree and intertwines two operators intertwines their exponentials.
-/

open Finset

namespace PowerSeries

variable {k : Type*} [Field k] [CharZero k] {R : Type*} [Ring R] [Algebra k R]

/-- The Leibniz rule for the iterates of a linear map `d` with the Leibniz rule:
`exp (t d) (a * b) = exp (t d) a * exp (t d) b` as formal series in `t`. -/
theorem flow_mul (d : R →ₗ[k] R) (hd : ∀ a b, d (a * b) = d a * b + a * d b) (a b : R) :
    flow d (a * b) = flow d a * flow d b := by
  refine eq_of_ncDerivative_eq_mapCoeff d (ncDerivative_flow _ _) ?_ ?_
  · rw [ncDerivative_mul, ncDerivative_flow, ncDerivative_flow, mapCoeff_mul hd]
  · simp [coeff_flow, coeff_mul]

end PowerSeries

namespace GradedCompletion

open PowerSeries

variable {k : Type*} [Field k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜]
  {ℬ : ℕ → Submodule k B} [SetLike.GradedMonoid ℬ]

/-- A linear operator on a graded completion raises the degree when it sends every element
without terms of degree below `n` to an element without terms of degree below `n + 1`. -/
def RaisesDegree (E : Module.End k (GradedCompletion 𝒜)) : Prop :=
  ∀ n, ∀ x ∈ degreeGE 𝒜 n, E x ∈ degreeGE 𝒜 (n + 1)

/-- The `m`-th iterate of an operator that raises the degree raises the starting degree by
`m`. -/
theorem RaisesDegree.pow_apply_mem {E : Module.End k (GradedCompletion 𝒜)} (hE : RaisesDegree E)
    (m : ℕ) {n : ℕ} {x : GradedCompletion 𝒜} (hx : x ∈ degreeGE 𝒜 n) :
    (E ^ m) x ∈ degreeGE 𝒜 (n + m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ← add_assoc]
    exact hE _ _ ih

/-- The `m`-th iterate of an operator that raises the degree takes values without terms of
degree below `m`. -/
theorem RaisesDegree.pow_apply_mem_self {E : Module.End k (GradedCompletion 𝒜)}
    (hE : RaisesDegree E) (m : ℕ) (x : GradedCompletion 𝒜) : (E ^ m) x ∈ degreeGE 𝒜 m := by
  have h := hE.pow_apply_mem m (x := x) (n := 0) (by rw [degreeGE_zero]; exact Submodule.mem_top)
  rwa [zero_add] at h

/-- The sum of two operators that raise the degree raises the degree. -/
theorem RaisesDegree.add {E E' : Module.End k (GradedCompletion 𝒜)} (hE : RaisesDegree E)
    (hE' : RaisesDegree E') : RaisesDegree (E + E') := fun n x hx =>
  Submodule.add_mem _ (hE n x hx) (hE' n x hx)

/-- The multiplication on the left by an element without a term of degree `0` raises the
degree. -/
theorem raisesDegree_mulLeft {c : GradedCompletion 𝒜} (hc : c ∈ degreeGE 𝒜 1) :
    RaisesDegree (LinearMap.mulLeft k c) := fun n x hx => by
  have h := mul_mem_degreeGE hc hx
  rwa [add_comm] at h

/-- The exponential `exp E = ∑ E ^ n / n!` of a linear operator `E` on a graded completion that
raises the degree: the term of degree `d` of `exp E (x)` is the sum of the terms of degree `d`
of the elements `E ^ n x / n!` with `n ≤ d`. For other operators the same finite sums are
used. -/
noncomputable def expOp (E : Module.End k (GradedCompletion 𝒜)) :
    Module.End k (GradedCompletion 𝒜) :=
  sumSeq 𝒜 ∘ₗ LinearMap.pi fun n => (n.factorial : k)⁻¹ • E ^ n

/-- The value of `exp E` as the sum of a sequence. -/
theorem expOp_apply (E : Module.End k (GradedCompletion 𝒜)) (x : GradedCompletion 𝒜) :
    expOp E x = sumSeq 𝒜 fun n => (n.factorial : k)⁻¹ • (E ^ n) x :=
  rfl

/-- The value of `exp E` is the sum at `t = 1` of the formal series `exp (t E)`. -/
theorem expOp_eq_seriesSum_flow (E : Module.End k (GradedCompletion 𝒜))
    (x : GradedCompletion 𝒜) : expOp E x = seriesSum (flow E x) := by
  rw [expOp_apply, seriesSum]
  congr 1
  funext n
  rw [coeff_flow]

/-- The term of degree `d` of `exp E (x)`. -/
theorem component_expOp (E : Module.End k (GradedCompletion 𝒜)) (x : GradedCompletion 𝒜)
    (d : ℕ) : component 𝒜 d (expOp E x) =
      ∑ n ∈ range (d + 1), (n.factorial : k)⁻¹ • component 𝒜 d ((E ^ n) x) := by
  rw [expOp_apply, component_sumSeq]
  simp only [map_smul]

/-- For an operator `E` that raises the degree, the formal series `exp (t E) x` is filtered. -/
theorem flow_mem_filteredSeries {E : Module.End k (GradedCompletion 𝒜)} (hE : RaisesDegree E)
    (x : GradedCompletion 𝒜) : flow E x ∈ filteredSeries 𝒜 := fun n => by
  rw [coeff_flow]
  exact Submodule.smul_mem _ _ (hE.pow_apply_mem_self n x)

/-- The exponential of an operator that raises the degree does not lower the starting
degree. -/
theorem expOp_mem_degreeGE {E : Module.End k (GradedCompletion 𝒜)} (hE : RaisesDegree E)
    {x : GradedCompletion 𝒜} {n : ℕ} (hx : x ∈ degreeGE 𝒜 n) : expOp E x ∈ degreeGE 𝒜 n :=
  sumSeq_mem_degreeGE fun m => Submodule.smul_mem _ _
    (degreeGE_antitone 𝒜 (Nat.le_add_right n m) (hE.pow_apply_mem m hx))

/-- A linear map of graded completions that does not lower the starting degree and intertwines
an operator `E` that raises the degree with an operator `E'` intertwines `exp E` with
`exp E'`. -/
theorem map_expOp {T : GradedCompletion 𝒜 →ₗ[k] GradedCompletion ℬ}
    (hT : ∀ n, ∀ x ∈ degreeGE 𝒜 n, T x ∈ degreeGE ℬ n) {E : Module.End k (GradedCompletion 𝒜)}
    {E' : Module.End k (GradedCompletion ℬ)} (hE : RaisesDegree E)
    (h : ∀ x, T (E x) = E' (T x)) (x : GradedCompletion 𝒜) :
    T (expOp E x) = expOp E' (T x) := by
  have hpow : ∀ (n : ℕ) (x : GradedCompletion 𝒜), T ((E ^ n) x) = (E' ^ n) (T x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ, Module.End.mul_apply]
  rw [expOp_apply, map_sumSeq hT
    (fun n => Submodule.smul_mem _ _ (hE.pow_apply_mem_self n x)), expOp_apply]
  congr 1
  funext n
  rw [map_smul, hpow]

variable [CharZero k]

/-- The exponential of a derivation that raises the degree is multiplicative. -/
theorem expOp_mul {d : Module.End k (GradedCompletion 𝒜)}
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) (hE : RaisesDegree d)
    (a b : GradedCompletion 𝒜) : expOp d (a * b) = expOp d a * expOp d b := by
  rw [expOp_eq_seriesSum_flow, flow_mul d hd,
    seriesSum_mul (flow_mem_filteredSeries hE a) (flow_mem_filteredSeries hE b),
    ← expOp_eq_seriesSum_flow, ← expOp_eq_seriesSum_flow]

omit [CharZero k] in
/-- The exponential of a derivation fixes `1`. -/
theorem expOp_one {d : Module.End k (GradedCompletion 𝒜)}
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) : expOp d (1 : GradedCompletion 𝒜) = 1 := by
  have h1 : d 1 = 0 := by
    have h := hd 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  refine GradedCompletion.ext fun e => ?_
  rw [component_expOp, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, Module.End.one_apply, add_eq_right]
  refine sum_eq_zero fun m _ => ?_
  rw [pow_succ, Module.End.mul_apply, h1, map_zero, map_zero, smul_zero]

/-- The exponential of a derivation that raises the degree commutes with the exponential of the
elements without a term of degree `0`. -/
theorem expOp_exp {d : Module.End k (GradedCompletion 𝒜)}
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) (hE : RaisesDegree d)
    {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0) : expOp d (exp x) = exp (expOp d x) :=
  map_exp_of_filtered (expOp_one hd) (expOp_mul hd hE) (fun _ _ hy => expOp_mem_degreeGE hE hy)
    hx

/-- **The exponential formula in a graded completion.** Let `d` be a derivation that raises the
degree and `c` an element without a term of degree `0` whose iterated derivatives `(d ^ m) c`
commute with each other. Then `exp (d + c ·) a = exp (∑ (d ^ m) c / (m + 1)!) * exp d a` for
every `a`. -/
theorem expOp_add_mulLeft {d : Module.End k (GradedCompletion 𝒜)}
    (hd : ∀ a b, d (a * b) = d a * b + a * d b) (hE : RaisesDegree d)
    {c : GradedCompletion 𝒜} (hc : c ∈ degreeGE 𝒜 1)
    (hcomm : ∀ i j, Commute ((d ^ i) c) ((d ^ j) c)) (a : GradedCompletion 𝒜) :
    expOp (d + LinearMap.mulLeft k c) a =
      exp (sumSeq 𝒜 fun m => ((m + 1).factorial : k)⁻¹ • (d ^ m) c) * expOp d a := by
  have hN : RaisesDegree (d + LinearMap.mulLeft k c) := hE.add (raisesDegree_mulLeft hc)
  have hm : ∀ m, (d ^ m) c ∈ degreeGE 𝒜 (m + 1) := fun m => by
    have h := hE.pow_apply_mem m hc
    rwa [add_comm] at h
  have hH : flowIntegral d c ∈ filteredSeries 𝒜 := by
    intro n
    cases n with
    | zero =>
      rw [coeff_zero_flowIntegral]
      exact Submodule.zero_mem _
    | succ m =>
      rw [coeff_succ_flowIntegral]
      exact Submodule.smul_mem _ _ (hm m)
  have h0 : constantCoeff (flowIntegral d c) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_flowIntegral]
  have hS : seriesSum (flowIntegral d c) =
      sumSeq 𝒜 fun m => ((m + 1).factorial : k)⁻¹ • (d ^ m) c := by
    refine GradedCompletion.ext fun e => ?_
    rw [component_seriesSum, component_sumSeq, sum_range_succ', coeff_zero_flowIntegral,
      map_zero, add_zero, sum_range_succ, map_smul, mem_degreeGE.mp (hm e) e (Nat.lt_succ_self e),
      smul_zero, add_zero]
    refine sum_congr rfl fun m _ => ?_
    rw [coeff_succ_flowIntegral]
  rw [expOp_eq_seriesSum_flow, flow_add_mulLeft d hd c a,
    seriesSum_mul (flow_mem_filteredSeries hN 1) (flow_mem_filteredSeries hE a),
    flow_add_mulLeft_one d hd c hcomm, ← exp_seriesSum hH h0, hS, ← expOp_eq_seriesSum_flow]

end GradedCompletion
