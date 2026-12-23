/-
The commutator equation between the coefficients of a polynomial family.
-/
import Mathlib.Algebra.Polynomial.Roots
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.TimeDerivative

/-!
# The coefficients of `Ω' = τ Ω - Ω τ`

Along a polynomial family of propagators and of fields `τ` the operators on a formal functional are
polynomials in the parameter, coefficient by coefficient.  So the commutator equation at all
parameters gives, to the order, `(p + 1) Ω_{p+1} = ∑ (τ_i Ω_{p-i} - Ω_{p-i} τ_i)` between the
coefficients.

## Main definitions

* `QuantisationTheory.BVBFV.IsPolynomialFamily`: a polynomial in the parameter with given
  coefficients.
* `QuantisationTheory.BVBFV.coefficientOperator`: the coefficients of `Ω` along a family.
* `QuantisationTheory.BVBFV.truncateSeries`: a series up to an order in the vertices.

## Main results

* `QuantisationTheory.BVBFV.isPolynomialFamily_truncatedOperator`
* `QuantisationTheory.BVBFV.coeff_commutator_coefficient`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- The family `φ` is a polynomial in the parameter with the coefficients `a`. -/
def IsPolynomialFamily (φ : ℝ → StateRing) (a : ℕ → StateRing) : Prop :=
  ∃ P : Polynomial StateRing, P.coeff = a ∧ ∀ t, φ t = P.eval (algebraMap ℝ StateRing t)

/-- The terms of a series with at most `j` vertices. -/
def truncateSeries (j : ℕ) : StateRing →ₗ[ℝ] StateRing where
  toFun x := PowerSeries.mk fun i => if i ≤ j then PowerSeries.coeff i x else 0
  map_add' x y := by
    ext1 i
    by_cases h : i ≤ j <;> simp [h]
  map_smul' c x := by
    ext1 i
    by_cases h : i ≤ j <;> simp [h]

/-- A series agrees with its terms up to that order. -/
theorem agreeUpTo_truncateSeries (j : ℕ) (x : StateRing) :
    AgreeUpTo j (truncateSeries j x) x :=
  fun i hi => by simp [truncateSeries, hi]

/-- Series that agree have the same terms up to the order. -/
theorem truncateSeries_congr {j : ℕ} {x y : StateRing} (h : AgreeUpTo j x y) :
    truncateSeries j x = truncateSeries j y := by
  ext1 i
  by_cases hi : i ≤ j <;> simp [truncateSeries, hi, h i]

namespace IsPolynomialFamily

variable {φ ψ : ℝ → StateRing} {a b : ℕ → StateRing}

/-- A constant family. -/
theorem const (c : StateRing) :
    IsPolynomialFamily (fun _ => c) fun p => if p = 0 then c else 0 :=
  ⟨Polynomial.C c, funext fun _ => Polynomial.coeff_C, fun _ => (Polynomial.eval_C).symm⟩

/-- The zero family. -/
theorem zero : IsPolynomialFamily (fun _ => 0) fun _ => 0 :=
  ⟨0, rfl, fun _ => Polynomial.eval_zero.symm⟩

/-- The sum of two families. -/
theorem add (hφ : IsPolynomialFamily φ a) (hψ : IsPolynomialFamily ψ b) :
    IsPolynomialFamily (fun t => φ t + ψ t) fun p => a p + b p := by
  obtain ⟨P, rfl, hP⟩ := hφ
  obtain ⟨Q, rfl, hQ⟩ := hψ
  exact ⟨P + Q, funext fun p => Polynomial.coeff_add P Q p,
    fun t => by simp only [Polynomial.eval_add, hP, hQ]⟩

/-- The difference of two families. -/
theorem sub (hφ : IsPolynomialFamily φ a) (hψ : IsPolynomialFamily ψ b) :
    IsPolynomialFamily (fun t => φ t - ψ t) fun p => a p - b p := by
  obtain ⟨P, rfl, hP⟩ := hφ
  obtain ⟨Q, rfl, hQ⟩ := hψ
  exact ⟨P - Q, funext fun p => Polynomial.coeff_sub P Q p,
    fun t => by simp only [Polynomial.eval_sub, hP, hQ]⟩

/-- A constant factor. -/
theorem constMul (c : StateRing) (hφ : IsPolynomialFamily φ a) :
    IsPolynomialFamily (fun t => c * φ t) fun p => c * a p := by
  obtain ⟨P, rfl, hP⟩ := hφ
  exact ⟨Polynomial.C c * P, funext fun p => Polynomial.coeff_C_mul P,
    fun t => by simp only [Polynomial.eval_mul, Polynomial.eval_C, hP]⟩

/-- A power of the parameter. -/
theorem powSMul (k : ℕ) (hφ : IsPolynomialFamily φ a) :
    IsPolynomialFamily (fun t => t ^ k • φ t) fun p => if k ≤ p then a (p - k) else 0 := by
  obtain ⟨P, rfl, hP⟩ := hφ
  exact ⟨Polynomial.X ^ k * P, funext fun p => Polynomial.coeff_X_pow_mul' P k p, fun t => by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow, hP,
      Algebra.smul_def]⟩

/-- The sum over a list of families. -/
theorem listSum {α : Type*} (L : List α) {φ : ℝ → α → StateRing} {a : ℕ → α → StateRing}
    (h : ∀ x ∈ L, IsPolynomialFamily (fun t => φ t x) fun p => a p x) :
    IsPolynomialFamily (fun t => (L.map (φ t)).sum) fun p => (L.map (a p)).sum := by
  induction L with
  | nil => simpa using zero
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The sum over a finite set of families. -/
theorem sum {α : Type*} (A : Finset α) {φ : ℝ → α → StateRing} {a : ℕ → α → StateRing}
    (h : ∀ x ∈ A, IsPolynomialFamily (fun t => φ t x) fun p => a p x) :
    IsPolynomialFamily (fun t => ∑ x ∈ A, φ t x) fun p => ∑ x ∈ A, a p x := by
  simp only [← Finset.sum_map_toList]
  exact listSum _ fun x hx => h x (Finset.mem_toList.1 hx)

/-- A family that vanishes to an order at the natural parameters has coefficients that vanish to
it. -/
theorem coeff_eq_zero (hφ : IsPolynomialFamily φ a) {j : ℕ}
    (h : ∀ r : ℕ, PowerSeries.coeff j (φ r) = 0) (p : ℕ) : PowerSeries.coeff j (a p) = 0 := by
  obtain ⟨P, rfl, hP⟩ := hφ
  refine LaurentPolynomial.ext fun e => ?_
  set q : Polynomial ℂ := ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial i ((PowerSeries.coeff j (P.coeff i)).coeff e) with hq
  have hroot : ∀ r : ℕ, q.IsRoot ((r : ℝ) : ℂ) := fun r => by
    have h₁ := congrArg (fun z : LaurentPolynomial ℂ => z.coeff e) (h r)
    rw [hP, Polynomial.eval_eq_sum_range] at h₁
    simp only [← map_pow, mul_comm _ (algebraMap ℝ StateRing _), ← Algebra.smul_def, map_sum,
      PowerSeries.coeff_smul, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Complex.real_smul,
      Complex.ofReal_pow, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h₁
    simp only [hq, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      mul_comm _ (((r : ℝ) : ℂ) ^ _)]
    exact h₁
  have h0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    ((Set.infinite_range_of_injective
        (Complex.ofReal_injective.comp (Nat.cast_injective (R := ℝ)))).mono
      (Set.range_subset_iff.2 hroot))
  by_cases hp : p ∈ Finset.range (P.natDegree + 1)
  · have := congrArg (Polynomial.coeff · p) h0
    simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hp,
      if_true, Polynomial.coeff_zero] at this
    simpa using this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hp), map_zero]

/-- A linear map of the values. -/
theorem mapLinear (L : StateRing →ₗ[ℝ] StateRing) (hφ : IsPolynomialFamily φ a) :
    IsPolynomialFamily (fun t => L (φ t)) fun p => L (a p) := by
  obtain ⟨P, rfl, hP⟩ := hφ
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (L (P.coeff i)),
    funext fun p => ?_, fun t => ?_⟩
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hp
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · dsimp only
    rw [hP, Polynomial.eval_eq_sum_range (p := P), Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial, map_sum, ← map_pow,
      mul_comm _ (algebraMap ℝ StateRing _), ← Algebra.smul_def, map_smul]

/-- The convolution of finitely many families shifted by their index. -/
theorem sum_powSMul {ψ : ℕ → ℝ → StateRing} {b : ℕ → ℕ → StateRing} {B : ℕ}
    (h : ∀ k, IsPolynomialFamily (ψ k) (b k)) (hB : ∀ k, B ≤ k → ∀ p, b k p = 0) :
    IsPolynomialFamily (fun t => ∑ k ∈ Finset.range B, t ^ k • ψ k t)
      fun p => ∑ k ∈ Finset.range (p + 1), b k (p - k) := by
  have e : (fun p => ∑ k ∈ Finset.range (p + 1), b k (p - k)) =
      fun p => ∑ k ∈ Finset.range B, if k ≤ p then b k (p - k) else 0 := funext fun p => by
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · obtain ⟨-, hkp⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_range.2 (Nat.lt_succ_of_le hkp)
    · refine hB k (not_lt.1 fun hlt => hk' (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt,
        Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)⟩)) _
  rw [e]
  exact sum _ fun k _ => (h k).powSMul k

end IsPolynomialFamily

section Fields

variable {W : GradedSpace.{0}} {f : ℝ → List W.Point → StateRing}
  {A : ℕ → List W.Point → StateRing}

/-- Formal coefficients give formal values. -/
theorem mem_formalFunctionals_of_isPolynomialFamily
    (hA : ∀ i, A i ∈ formalFunctionals W StateRing)
    (h : ∀ m, IsPolynomialFamily (fun t => f t m) fun i => A i m) (t : ℝ) :
    f t ∈ formalFunctionals W StateRing := by
  choose P hP hev using h
  replace hev : ∀ m, f t m = (P m).eval (algebraMap ℝ StateRing t) := fun m => hev m t
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · have e : P (pre ++ ⟨i, v + v'⟩ :: post) =
        P (pre ++ ⟨i, v⟩ :: post) + P (pre ++ ⟨i, v'⟩ :: post) := Polynomial.ext fun k => by
      rw [Polynomial.coeff_add, congrFun (hP _) k, congrFun (hP _) k, congrFun (hP _) k]
      exact (hA k).1 pre post i v v'
    rw [hev, hev, hev, e, Polynomial.eval_add]
  · have e : P (pre ++ ⟨i, c • v⟩ :: post) =
        Polynomial.C (algebraMap ℝ StateRing c) * P (pre ++ ⟨i, v⟩ :: post) :=
      Polynomial.ext fun k => by
        rw [Polynomial.coeff_C_mul, congrFun (hP _) k, congrFun (hP _) k, ← Algebra.smul_def]
        exact (hA k).2.1 pre post i c v
    rw [hev, hev, e, Polynomial.eval_mul, Polynomial.eval_C, Algebra.smul_def]
  · have e : P (pre ++ x :: y :: post) =
        Polynomial.C (koszulSign StateRing (W.degree x.1) (W.degree y.1)) *
          P (pre ++ y :: x :: post) := Polynomial.ext fun k => by
      rw [Polynomial.coeff_C_mul, congrFun (hP _) k, congrFun (hP _) k]
      exact (hA k).2.2 pre post x y
    rw [hev, hev, e, Polynomial.eval_mul, Polynomial.eval_C]

/-- Derivations of families. -/
theorem isPolynomialFamily_derivation {d : ℤ} (L : GradedMap W W d)
    (h : ∀ m, IsPolynomialFamily (fun t => f t m) fun i => A i m) (l : List W.Point) :
    IsPolynomialFamily (fun t => derivation L (f t) l) fun i => derivation L (A i) l := by
  induction l generalizing f A with
  | nil => exact IsPolynomialFamily.zero
  | cons x l ih =>
    simp only [derivation_cons]
    exact (IsPolynomialFamily.listSum _ fun y _ => h (y :: l)).add
      ((ih (f := fun t => insertion x (f t)) (A := fun i => insertion x (A i))
        fun m => h (x :: m)).constMul _)

end Fields

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} (G : GaugeData n M N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Lifted fields of polynomial values applied to polynomial families.** -/
theorem isPolynomialFamily_collapse_lift
    {X : ℝ → List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point)}
    {χ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    {m : List ((G.boundaryData G.eta).variables ι).Point → ℕ}
    (hm : ∀ S i, m S ≤ i → χ i S = [])
    {f : ℝ → List (G.variables ι).Point → StateRing}
    {A : ℕ → List (G.variables ι).Point → StateRing}
    (hres : ∀ t S, (∃ x ∈ S, CompositeIndex.block? x.1 = none) → X t S = [])
    (hval : ∀ t S T, listKernelValue (X t (S.map (boundaryInclusion G G.eta)))
        (fun k => f t (k ++ T)) = ∑ i ∈ Finset.range (m S), t ^ i •
          listKernelValue (χ i S) fun k => f t (k.map (boundaryInclusion G G.eta) ++ T))
    (hf : ∀ k, IsPolynomialFamily (fun t => f t k) fun i => A i k)
    (l : List (G.variables ι).Point) :
    IsPolynomialFamily (fun t => collapseField (X t) (f t) l)
      fun p => ∑ i ∈ Finset.range (p + 1), collapseField (liftKernel G (χ i)) (A (p - i)) l := by
  have hterm : ∀ S T : List (G.variables ι).Point,
      IsPolynomialFamily (fun t => listKernelValue (X t S) fun k => f t (k ++ T))
        fun p => ∑ i ∈ Finset.range (p + 1),
          listKernelValue (liftKernel G (χ i) S) fun k => A (p - i) (k ++ T) := by
    intro S T
    by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
    · simp only [hres _ S hS, liftKernel_eq_nil_of_mem _ hS, listKernelValue_nil,
        Finset.sum_const_zero]
      exact IsPolynomialFamily.zero
    obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
    simp only [hval _ S' T, listKernelValue_liftKernel]
    refine IsPolynomialFamily.sum_powSMul
      (ψ := fun i t => listKernelValue (χ i S')
        fun k => f t (k.map (boundaryInclusion G G.eta) ++ T))
      (b := fun i p => listKernelValue (χ i S')
        fun k => A p (k.map (boundaryInclusion G G.eta) ++ T))
      (fun i => ?_) fun i hi p => by rw [hm S' i hi, listKernelValue_nil]
    simp only [listKernelValue]
    exact IsPolynomialFamily.listSum _ fun e _ => (hf _).constMul _
  have hsum : IsPolynomialFamily
      (fun t => ((splits StateRing l).map fun x =>
        x.2.2 * listKernelValue (X t x.1) fun k => f t (k ++ x.2.1)).sum)
      fun p => ((splits StateRing l).map fun x => x.2.2 * ∑ i ∈ Finset.range (p + 1),
        listKernelValue (liftKernel G (χ i) x.1) fun k => A (p - i) (k ++ x.2.1)).sum :=
    IsPolynomialFamily.listSum _ fun x _ => (hterm x.1 x.2.1).constMul x.2.2
  have e : ∀ p, ∑ i ∈ Finset.range (p + 1), collapseField (liftKernel G (χ i)) (A (p - i)) l =
      ((splits StateRing l).map fun x => x.2.2 * ∑ i ∈ Finset.range (p + 1),
        listKernelValue (liftKernel G (χ i) x.1) fun k => A (p - i) (k ++ x.2.1)).sum := fun p => by
    simp only [collapseField, splitSum, Finset.mul_sum]
    induction splits StateRing l with
    | nil => simp
    | cons x L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [funext e]
  exact hsum

variable [T2Space N] [CompactSpace N] [Fintype ι] (V : Interaction n M ι) (hA : IsClopen G.aPart)
  (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)
  {η : ℝ → (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {κ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
    List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
  {m : List ((G.boundaryData G.eta).variables ι).Point → ℕ}

/-- The coefficient of `t ^ i` of `Ω` along the family with the kernel coefficients `κ`. -/
def coefficientOperator
    (κ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (i : ℕ) (F : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing := fun l =>
  (if i = 0 then constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      derivation (boundaryMap G hA) F l else 0) +
    collapseField (liftKernel G (κ i)) F l

variable (hκ : ∀ S : List ((G.boundaryData G.eta).variables ι).Point,
    (∀ i, m S ≤ i → κ i S = []) ∧
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ s : ℝ,
        listKernelValue (operatorKernel V (G.boundaryData (η s)) oN K S) g =
          ∑ i ∈ Finset.range (m S), s ^ i • listKernelValue (κ i S) g)

include hκ

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω` along the family on a polynomial family of formal functionals.** -/
theorem isPolynomialFamily_truncatedOperator
    {f : ℝ → List (G.variables ι).Point → StateRing}
    {A : ℕ → List (G.variables ι).Point → StateRing}
    (hAf : ∀ i, A i ∈ formalFunctionals (G.variables ι) StateRing)
    (hf : ∀ k, IsPolynomialFamily (fun t => f t k) fun i => A i k)
    (l : List (G.variables ι).Point) :
    IsPolynomialFamily (fun t => truncatedOperator { G with eta := η t } V hA oN K (f t) l)
      fun p => ∑ i ∈ Finset.range (p + 1), coefficientOperator G hA κ i (A (p - i)) l := by
  have h₁ := (isPolynomialFamily_derivation (boundaryMap G hA) hf l).constMul
    (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1)
  have h₂ := isPolynomialFamily_collapse_lift G
    (X := fun t => operatorKernel V { G with eta := η t } oN K) (χ := κ) (m := m)
    (fun S => (hκ S).1) (fun t S hS => operatorKernel_eq_nil_of_mem V { G with eta := η t } oN K hS)
    (fun t S T => by
      rw [listKernelValue_operatorKernel_with_eta_inclusion]
      exact (hκ S).2 _ (mem_formalFunctionals_inclusion_append G
        (mem_formalFunctionals_of_isPolynomialFamily hAf hf t) T) t) hf l
  have e : ∀ p, ∑ i ∈ Finset.range (p + 1), coefficientOperator G hA κ i (A (p - i)) l =
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation (boundaryMap G hA) (A p) l +
        ∑ i ∈ Finset.range (p + 1), collapseField (liftKernel G (κ i)) (A (p - i)) l := fun p => by
    simp only [coefficientOperator, Finset.sum_add_distrib]
    simp
  rw [funext e]
  simpa only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    derivation_boundaryMap_with_eta] using h₁.add h₂

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The commutator equation between the coefficients**, to the order. -/
theorem coeff_commutator_coefficient
    {τ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    {mτ : List ((G.boundaryData G.eta).variables ι).Point → ℕ}
    (hτ : ∀ S i, mτ S ≤ i → τ i S = [])
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing)
    {j : ℕ} (hτF : ∀ i, (fun k => truncateSeries j (collapseField (liftKernel G (τ i)) F k)) ∈
      formalFunctionals (G.variables ι) StateRing)
    (l : List (G.variables ι).Point)
    (h : ∀ r : ℕ, PowerSeries.coeff j (collapseField (liftKernel G (derivativeKernel κ (r : ℝ) m)) F l) =
      PowerSeries.coeff j (collapseField (liftKernel G (weightedKernel τ (fun i => (r : ℝ) ^ i) mτ))
          (truncatedOperator { G with eta := η r } V hA oN K F) l -
        truncatedOperator { G with eta := η r } V hA oN K
          (collapseField (liftKernel G (weightedKernel τ (fun i => (r : ℝ) ^ i) mτ)) F) l))
    (p : ℕ) :
    PowerSeries.coeff j (((p + 1 : ℕ) : ℝ) • collapseField (liftKernel G (κ (p + 1))) F l) =
      PowerSeries.coeff j (∑ i ∈ Finset.range (p + 1),
        (collapseField (liftKernel G (τ i)) (coefficientOperator G hA κ (p - i) F) l -
          coefficientOperator G hA κ (p - i) (collapseField (liftKernel G (τ i)) F) l)) := by
  classical
  have hconst : ∀ k, IsPolynomialFamily (fun _ => F k)
      fun i => if i = 0 then F k else 0 := fun k => IsPolynomialFamily.const _
  have hτval : ∀ (g : List (G.variables ι).Point → StateRing) (t : ℝ) S T,
      listKernelValue (liftKernel G (weightedKernel τ (fun i => t ^ i) mτ)
        (S.map (boundaryInclusion G G.eta))) (fun k => g (k ++ T)) =
      ∑ i ∈ Finset.range (mτ S), t ^ i •
        listKernelValue (τ i S) fun k => g (k.map (boundaryInclusion G G.eta) ++ T) :=
    fun g t S T => by rw [listKernelValue_liftKernel, listKernelValue_weightedKernel]
  have hsingle : ∀ (Φ : ℕ → (List (G.variables ι).Point → StateRing) → StateRing),
      (∀ i, Φ i 0 = 0) → ∀ q, ∑ i ∈ Finset.range (q + 1),
        Φ i (fun k => if q - i = 0 then F k else 0) = Φ q F := fun Φ hΦ q => by
    rw [Finset.sum_eq_single q (fun i hi hne => ?_)
      (fun h => absurd (Finset.self_mem_range_succ q) h)]
    · simp
    · have : q - i ≠ 0 := by
        have := Finset.mem_range.1 hi
        omega
      simp only [if_neg this]
      exact hΦ i
  have hz : ∀ (χ : List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point)) k,
      collapseField χ 0 k = 0 := fun χ k => by
    simp [collapseField, splitSum, listKernelValue]
  -- the derivative of the kernel
  have hd : ∀ k, IsPolynomialFamily
      (fun t => collapseField (liftKernel G (derivativeKernel κ t m)) F k)
      fun q => ((q + 1 : ℕ) : ℝ) • collapseField (liftKernel G (κ (q + 1))) F k := by
    intro k
    have h₀ := isPolynomialFamily_collapse_lift G
      (X := fun t => liftKernel G (derivativeKernel κ t m))
      (χ := fun i S => (κ (i + 1) S).map fun c =>
        (algebraMap ℝ StateRing ((i + 1 : ℕ) : ℝ) * c.1, c.2)) (m := m) (f := fun _ => F)
      (A := fun i k => if i = 0 then F k else 0)
      (fun S i hi => by rw [(hκ S).1 (i + 1) (hi.trans (Nat.le_succ i)), List.map_nil])
      (fun t S hS => liftKernel_eq_nil_of_mem _ hS)
      (fun t S T => by
        rw [listKernelValue_liftKernel, derivativeKernel, listKernelValue_weightedKernel]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [listKernelValue, List.map_map, Function.comp_def, mul_assoc,
          List.sum_map_mul_left, Algebra.smul_def, map_mul, map_pow]
        ring) hconst k
    convert h₀ using 1
    funext q
    rw [hsingle (fun i g => collapseField (liftKernel G fun S => (κ (i + 1) S).map fun c =>
        (algebraMap ℝ StateRing ((i + 1 : ℕ) : ℝ) * c.1, c.2)) g k)
      (fun i => hz _ k), Algebra.smul_def]
    simp only [collapseField, ← splitSum_const_mul]
    refine splitSum_congr fun S T _ => ?_
    by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
    · simp [liftKernel_eq_nil_of_mem _ hS]
    obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
    simp only [liftKernel_map_inclusion, listKernelValue, List.map_map, Function.comp_def,
      mul_assoc, List.sum_map_mul_left]
  -- `τ` and `Ω` on `F`
  have hτ₁ : ∀ k, IsPolynomialFamily
      (fun t => collapseField (liftKernel G (weightedKernel τ (fun i => t ^ i) mτ)) F k)
      fun q => collapseField (liftKernel G (τ q)) F k := by
    intro k
    have h₀ := isPolynomialFamily_collapse_lift G
      (X := fun t => liftKernel G (weightedKernel τ (fun i => t ^ i) mτ)) (χ := τ) (m := mτ)
      (f := fun _ => F) (A := fun i k => if i = 0 then F k else 0) hτ
      (fun t S hS => liftKernel_eq_nil_of_mem _ hS) (hτval F) hconst k
    convert h₀ using 1
    funext q
    exact (hsingle (fun i g => collapseField (liftKernel G (τ i)) g k)
      (fun i => hz _ k) q).symm
  have hΩ : ∀ k, IsPolynomialFamily (fun t => truncatedOperator { G with eta := η t } V hA oN K F k)
      fun q => coefficientOperator G hA κ q F k := by
    intro k
    have h₀ := isPolynomialFamily_truncatedOperator G V hA oN K hκ (f := fun _ => F)
      (A := fun i k => if i = 0 then F k else 0) (fun i => by
        split_ifs
        · exact hF
        · exact Submodule.zero_mem _) hconst k
    convert h₀ using 1
    funext q
    refine (hsingle (fun i g => coefficientOperator G hA κ i g k) (fun i => ?_) q).symm
    simp [coefficientOperator, derivation_zero_functional, hz]
  have hτΩ := isPolynomialFamily_collapse_lift G
    (X := fun t => liftKernel G (weightedKernel τ (fun i => t ^ i) mτ)) (χ := τ) (m := mτ)
    (f := fun t => truncatedOperator { G with eta := η t } V hA oN K F)
    (A := fun i => coefficientOperator G hA κ i F) hτ
    (fun t S hS => liftKernel_eq_nil_of_mem _ hS) (fun t => hτval _ t) hΩ l
  have hΩτ := isPolynomialFamily_truncatedOperator G V hA oN K hκ
    (f := fun t k => truncateSeries j
      (collapseField (liftKernel G (weightedKernel τ (fun i => t ^ i) mτ)) F k))
    (A := fun i k => truncateSeries j (collapseField (liftKernel G (τ i)) F k)) hτF
    (fun k => (hτ₁ k).mapLinear _) l
  have hcut : ∀ (g : List (G.variables ι).Point → StateRing) (t : ℝ),
      PowerSeries.coeff j (truncatedOperator { G with eta := η t } V hA oN K
        (fun k => truncateSeries j (g k)) l) =
      PowerSeries.coeff j (truncatedOperator { G with eta := η t } V hA oN K g l) := fun g t => by
    have hg := fun k => agreeUpTo_truncateSeries j (g k)
    simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
    exact congrArg₂ (· + ·) ((AgreeUpTo.derivation _ hg l).mul_left _ j le_rfl)
      (AgreeUpTo.collapseField _ hg l j le_rfl)
  have h0 := ((hd l).sub (hτΩ.sub hΩτ)).coeff_eq_zero
    (fun r => by rw [map_sub, h r, map_sub, map_sub,
      hcut (collapseField (liftKernel G (weightedKernel τ (fun i => (r : ℝ) ^ i) mτ)) F) r,
      sub_self]) p
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, Finset.sum_sub_distrib]
  simp only [map_sub, map_sum]
  refine congrArg _ ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [show p + 1 - 1 - i = p - i by omega, show p - (p - i) = i by omega]
  have hg := fun k => agreeUpTo_truncateSeries j (collapseField (liftKernel G (τ i)) F k)
  have h₂ := AgreeUpTo.collapseField (liftKernel G (κ (p - i))) hg l j le_rfl
  simp only [coefficientOperator, map_add, h₂]
  split_ifs
  · rw [(AgreeUpTo.derivation (boundaryMap G hA) hg l).mul_left _ j le_rfl]
  · rfl

end QuantisationTheory.BVBFV
