/-
The master equation differentiated along a family of propagators.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Coefficientwise
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Vanishing

/-!
# Derivatives of the boundary operator along a family of propagators

Coefficients of series differentiate through sums, constant factors, derivations and collapsing
fields.  If along a family of propagators the values of the kernel of `Ω_pert` are polynomials in
the parameter with collapsing fields as coefficients, the derivative of `Ω ψ` is `Ω' ψ + Ω ψ'` with
`Ω'` the collapsing field of the derivatives; so a family of closed states satisfies
`Ω' ψ + M ψ' = 0`.

## Main definitions

* `QuantisationTheory.BVBFV.HasCoefficientDerivAt`: a derivative, coefficient by coefficient.
* `QuantisationTheory.BVBFV.weightedKernel`: a weighted sum of collapsing fields.
* `QuantisationTheory.BVBFV.derivativeKernel`: the derivative of a polynomial family of fields.

## Main results

* `QuantisationTheory.BVBFV.listKernelValue_operatorKernel_with_eta_inclusion`
* `QuantisationTheory.BVBFV.hasCoefficientDerivAt_truncatedOperator`
* `QuantisationTheory.BVBFV.coeff_differentiated_master`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- Every coefficient of the family `F` has that of `F'` as derivative at `t`. -/
def HasCoefficientDerivAt (F : ℝ → StateRing) (F' : StateRing) (t : ℝ) : Prop :=
  ∀ j e, HasDerivAt (fun s => seriesCoefficient j e (F s)) (seriesCoefficient j e F') t

namespace HasCoefficientDerivAt

variable {F G : ℝ → StateRing} {F' G' : StateRing} {t : ℝ}

/-- A constant family. -/
theorem const (a : StateRing) : HasCoefficientDerivAt (fun _ => a) 0 t := fun j e => by
  simpa [seriesCoefficient] using hasDerivAt_const t (seriesCoefficient j e a)

/-- The sum of two families. -/
theorem add (hF : HasCoefficientDerivAt F F' t) (hG : HasCoefficientDerivAt G G' t) :
    HasCoefficientDerivAt (fun s => F s + G s) (F' + G') t := fun j e => by
  simpa [seriesCoefficient] using (hF j e).fun_add (hG j e)

/-- The sum over a list of families. -/
theorem listSum {α : Type*} (L : List α) {F : ℝ → α → StateRing} {F' : α → StateRing}
    (h : ∀ a ∈ L, HasCoefficientDerivAt (fun s => F s a) (F' a) t) :
    HasCoefficientDerivAt (fun s => (L.map (F s)).sum) (L.map F').sum t := by
  induction L with
  | nil => simpa using const (t := t) 0
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The sum over a finite set of families. -/
theorem sum {α : Type*} (A : Finset α) {F : ℝ → α → StateRing} {F' : α → StateRing}
    (h : ∀ a ∈ A, HasCoefficientDerivAt (fun s => F s a) (F' a) t) :
    HasCoefficientDerivAt (fun s => ∑ a ∈ A, F s a) (∑ a ∈ A, F' a) t := by
  simp only [← Finset.sum_map_toList]
  exact listSum _ fun a ha => h a (Finset.mem_toList.1 ha)

/-- A constant factor. -/
theorem constMul (a : StateRing) (hF : HasCoefficientDerivAt F F' t) :
    HasCoefficientDerivAt (fun s => a * F s) (a * F') t := fun j e => by
  classical
  have hmul : ∀ x : StateRing, seriesCoefficient j e (a * x) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, ∑ d ∈ (PowerSeries.coeff p.1 a).coeff.support,
        (PowerSeries.coeff p.1 a).coeff d * seriesCoefficient p.2 (e - d) x := fun x => by
    simp only [seriesCoefficient, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply, AddMonoidAlgebra.coeff_mul_apply_left,
      neg_add_eq_sub]
    rfl
  simp only [hmul]
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun d _ => (hF _ _).const_mul _

/-- A real factor depending on the parameter. -/
theorem realSMul {w : ℝ → ℝ} {w' : ℝ} (hw : HasDerivAt w w' t)
    (hF : HasCoefficientDerivAt F F' t) :
    HasCoefficientDerivAt (fun s => w s • F s) (w' • F t + w t • F') t := fun j e => by
  have hsmul : ∀ (r : ℝ) (x : StateRing),
      seriesCoefficient j e (r • x) = r • seriesCoefficient j e x := fun r x => by
    simp [seriesCoefficient]
  simp only [hsmul, (isLinearMap_seriesCoefficient j e).map_add, add_comm (w' • _)]
  exact hw.smul (hF j e)

/-- A family has one derivative. -/
theorem unique (hF : HasCoefficientDerivAt F F' t) (hG : HasCoefficientDerivAt F G' t) :
    F' = G' :=
  ext_seriesCoefficient fun j e => (hF j e).unique (hG j e)

end HasCoefficientDerivAt

section Field

variable {W : GradedSpace.{0}} {f : ℝ → List W.Point → StateRing}
  {f' : List W.Point → StateRing} {t : ℝ}

/-- Derivations commute with the derivative. -/
theorem hasCoefficientDerivAt_derivation {d : ℤ} (L : GradedMap W W d)
    (h : ∀ m, HasCoefficientDerivAt (fun s => f s m) (f' m) t) (l : List W.Point) :
    HasCoefficientDerivAt (fun s => derivation L (f s) l) (derivation L f' l) t := by
  induction l generalizing f f' with
  | nil => exact HasCoefficientDerivAt.const 0
  | cons x l ih =>
    simp only [derivation_cons]
    exact (HasCoefficientDerivAt.listSum _ fun y _ => h (y :: l)).add
      ((ih (f := fun s => insertion x (f s)) (f' := insertion x f')
        fun m => h (x :: m)).constMul _)

/-- The derivative of formal functionals is formal. -/
theorem mem_formalFunctionals_of_hasCoefficientDerivAt
    (hf : ∀ s, f s ∈ formalFunctionals W StateRing)
    (h : ∀ m, HasCoefficientDerivAt (fun s => f s m) (f' m) t) :
    f' ∈ formalFunctionals W StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · refine (h _).unique ?_
    simp only [fun s => (hf s).1 pre post i v v']
    exact (h _).add (h _)
  · refine (h _).unique ?_
    simp only [fun s => (hf s).2.1 pre post i c v]
    simpa using (h (pre ++ ⟨i, v⟩ :: post)).realSMul (hasDerivAt_const t c)
  · refine (h _).unique ?_
    simp only [fun s => (hf s).2.2 pre post x y]
    exact (h _).constMul _

/-- The fields `κ i`, `i < m S`, with the weights `w i`. -/
def weightedKernel (κ : ℕ → List W.Point → List (StateRing × List W.Point)) (w : ℕ → ℝ)
    (m : List W.Point → ℕ) (S : List W.Point) : List (StateRing × List W.Point) :=
  (List.range (m S)).flatMap fun i =>
    (κ i S).map fun c => (algebraMap ℝ StateRing (w i) * c.1, c.2)

/-- The derivative at `t` of the family with the coefficients `κ i`. -/
def derivativeKernel (κ : ℕ → List W.Point → List (StateRing × List W.Point)) (t : ℝ)
    (m : List W.Point → ℕ) : List W.Point → List (StateRing × List W.Point) :=
  weightedKernel (fun i => κ (i + 1)) (fun i => ((i + 1 : ℕ) : ℝ) * t ^ i) m

/-- Its values are the weighted sums. -/
theorem listKernelValue_weightedKernel
    (κ : ℕ → List W.Point → List (StateRing × List W.Point)) (w : ℕ → ℝ) (m : List W.Point → ℕ)
    (S : List W.Point) (g : List W.Point → StateRing) :
    listKernelValue (weightedKernel κ w m S) g =
      ∑ i ∈ Finset.range (m S), w i • listKernelValue (κ i S) g := by
  rw [weightedKernel, listKernelValue_flatMap, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [listKernelValue, List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left,
    Algebra.smul_def]

/-- The values of the derivative, with the vanishing of the coefficients from `m` on. -/
theorem listKernelValue_derivativeKernel
    (κ : ℕ → List W.Point → List (StateRing × List W.Point)) (t : ℝ) {m : List W.Point → ℕ}
    {S : List W.Point} (hm : ∀ i, m S ≤ i → κ i S = []) (g : List W.Point → StateRing) :
    listKernelValue (derivativeKernel κ t m S) g =
      ∑ i ∈ Finset.range (m S), ((i : ℝ) * t ^ (i - 1)) • listKernelValue (κ i S) g := by
  rw [derivativeKernel, listKernelValue_weightedKernel]
  have h := Finset.sum_range_succ' (fun i => ((i : ℝ) * t ^ (i - 1)) •
    listKernelValue (κ i S) g) (m S)
  rw [Finset.sum_range_succ, hm (m S) le_rfl] at h
  simpa using h.symm

end Field

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Weighted and derived fields of constants and composite fields are again such. -/
theorem isWordKernel_weightedKernel
    {κ : ℕ → List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point)}
    (hκ : ∀ i, IsWordKernel G (κ i)) (w : ℕ → ℝ) (m : List (G.variables ι).Point → ℕ) :
    IsWordKernel G (weightedKernel κ w m) := fun S c hc => by
  obtain ⟨i, -, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  exact hκ i S d hd

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The derivation of the boundary differential does not see the propagator. -/
theorem derivation_boundaryMap_with_eta (G : GaugeData n M N) (hA : IsClopen G.aPart)
    (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    derivation (boundaryMap { G with eta := η } hA) F l = derivation (boundaryMap G hA) F l := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    simp only [derivation_cons]
    erw [ih]
    congr 3
    rcases x with ⟨⟨_, _, _⟩ | ⟨_, _, _⟩, v⟩ <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The kernel of another propagator on boundary variables is that of the boundary data. -/
theorem listKernelValue_operatorKernel_with_eta_inclusion [T2Space N] [CompactSpace N] [Fintype ι]
    (V : Interaction n M ι) (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)
    (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (S : List ((G.boundaryData G.eta).variables ι).Point)
    (F : List (G.variables ι).Point → StateRing) :
    listKernelValue (operatorKernel V { G with eta := η } oN K
        (S.map (boundaryInclusion G G.eta))) F =
      listKernelValue (operatorKernel V (G.boundaryData η) oN K S)
        fun k => F (k.map (boundaryInclusion G G.eta)) := by
  have hincl : (boundaryInclusion G G.eta :
      ((G.boundaryData G.eta).variables ι).Point → (G.variables ι).Point) =
      boundaryInclusion { G with eta := η } η := by
    funext x
    obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
    · exact (r : Empty).elim
    · rfl
  rw [hincl]
  exact listKernelValue_operatorKernel_inclusion (V := V) { G with eta := η } S oN K F

variable [T2Space N] [CompactSpace N] [Fintype ι] (V : Interaction n M ι) (hA : IsClopen G.aPart)
  (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)
  {η : ℝ → (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {κ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
    List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
  {m : List ((G.boundaryData G.eta).variables ι).Point → ℕ}
  (hκ : ∀ S : List ((G.boundaryData G.eta).variables ι).Point,
    (∀ i, m S ≤ i → κ i S = []) ∧
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ s : ℝ,
        listKernelValue (operatorKernel V (G.boundaryData (η s)) oN K S) g =
          ∑ i ∈ Finset.range (m S), s ^ i • listKernelValue (κ i S) g)
  {f : ℝ → List (G.variables ι).Point → StateRing} {f' : List (G.variables ι).Point → StateRing}
  {t : ℝ} (hf : ∀ s, f s ∈ formalFunctionals (G.variables ι) StateRing)
  (hderiv : ∀ l, HasCoefficientDerivAt (fun s => f s l) (f' l) t)

include hκ hf hderiv

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The derivative of `Ω f`** along the family is `Ω' f + Ω f'`. -/
theorem hasCoefficientDerivAt_truncatedOperator (l : List (G.variables ι).Point) :
    HasCoefficientDerivAt
      (fun s => truncatedOperator { G with eta := η s } V hA oN K (f s) l)
      (collapseField (liftKernel G (derivativeKernel κ t m)) (f t) l +
        truncatedOperator { G with eta := η t } V hA oN K f' l) t := by
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  -- the kernel at one time
  have hval : ∀ (S : List ((G.boundaryData G.eta).variables ι).Point) (s : ℝ),
      ∀ F ∈ formalFunctionals (G.variables ι) StateRing, ∀ T,
        listKernelValue (operatorKernel V { G with eta := η s } oN K
            (S.map (boundaryInclusion G G.eta))) (fun k => F (k ++ T)) =
          ∑ i ∈ Finset.range (m S), s ^ i •
            listKernelValue (κ i S) fun k => F (k.map (boundaryInclusion G G.eta) ++ T) := by
    intro S s F hF T
    refine Eq.trans ?_ ((hκ S).2 _ (mem_formalFunctionals_inclusion_append G hF T) s)
    exact listKernelValue_operatorKernel_with_eta_inclusion V oN K (η s) S fun k => F (k ++ T)
  -- one division
  have hterm : ∀ S T : List (G.variables ι).Point, HasCoefficientDerivAt
      (fun s => listKernelValue (operatorKernel V { G with eta := η s } oN K S)
        fun k => f s (k ++ T))
      (listKernelValue (liftKernel G (derivativeKernel κ t m) S) (fun k => f t (k ++ T)) +
        listKernelValue (operatorKernel V { G with eta := η t } oN K S)
          fun k => f' (k ++ T)) t := by
    intro S T
    by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
    · have hz : ∀ s, operatorKernel V { G with eta := η s } oN K S = [] := fun s =>
        operatorKernel_eq_nil_of_mem V { G with eta := η s } oN K hS
      simp only [hz, liftKernel_eq_nil_of_mem _ hS, listKernelValue_nil, add_zero]
      exact HasCoefficientDerivAt.const 0
    obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
    simp only [fun s => hval S' s (f s) (hf s) T,
      hval S' t f' (mem_formalFunctionals_of_hasCoefficientDerivAt hf hderiv) T,
      listKernelValue_liftKernel, listKernelValue_derivativeKernel κ t (hκ S').1,
      ← Finset.sum_add_distrib]
    refine HasCoefficientDerivAt.sum _ fun i _ =>
      HasCoefficientDerivAt.realSMul (hasDerivAt_pow i t) ?_
    simp only [listKernelValue]
    exact HasCoefficientDerivAt.listSum _ fun e _ => (hderiv _).constMul _
  have hsum : HasCoefficientDerivAt
      (fun s => collapseField (operatorKernel V { G with eta := η s } oN K) (f s) l)
      (collapseField (liftKernel G (derivativeKernel κ t m)) (f t) l +
        collapseField (operatorKernel V { G with eta := η t } oN K) f' l) t := by
    simp only [collapseField, ← splitSum_add]
    simp only [splitSum]
    convert HasCoefficientDerivAt.listSum (splits StateRing l)
      (fun x _ => (hterm x.1 x.2.1).constMul x.2.2) using 1
  have hD : HasCoefficientDerivAt
      (fun s => c * derivation (boundaryMap { G with eta := η s } hA) (f s) l)
      (c * derivation (boundaryMap { G with eta := η t } hA) f' l) t :=
    by
      refine HasCoefficientDerivAt.constMul c ?_
      simp only [derivation_boundaryMap_with_eta]
      exact hasCoefficientDerivAt_derivation (boundaryMap G hA) hderiv l
  simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_left_comm]
  exact hD.add hsum

include hA in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The differentiated master equation** of a family closed for `ħ² Δ + Ω` of the propagators
with a differential `L` of the residual coordinates. -/
theorem coeff_differentiated_master (hn : n ≠ 0)
    (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    (hmaster : ∀ s l, ∀ j ≤ K, PowerSeries.coeff j
      (masterOperator V { G with eta := η s } oN (f s) l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation L (f s) l) = 0)
    (l : List (G.variables ι).Point) {j : ℕ} (hj : j ≤ K) :
    PowerSeries.coeff j (collapseField (liftKernel G (derivativeKernel κ t m)) (f t) l +
      (masterOperator V { G with eta := η t } oN f' l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation L f' l)) = 0 := by
  set a : StateRing := constantCoefficient 1 2
  set b : StateRing := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  have hM : ∀ s F, AgreeUpTo K
      (masterOperator V { G with eta := η s } oN F l + b * derivation L F l)
      (a * residualLaplacian G F l + truncatedOperator { G with eta := η s } V hA oN K F l +
        b * derivation L F l) := fun s F i hi => by
    simp only [masterOperator, Pi.add_apply, map_add]
    rw [agreeUpTo_boundaryOperator { G with eta := η s } hA V hn oN K F l i hi]
    rfl
  have hΔ : HasCoefficientDerivAt (fun s => residualLaplacian G (f s) l)
      (residualLaplacian G f' l) t :=
    HasCoefficientDerivAt.sum _ fun i _ => HasCoefficientDerivAt.sum _ fun r _ =>
      (hderiv _).constMul _
  have hall := ((hΔ.constMul a).add
    (hasCoefficientDerivAt_truncatedOperator V hA oN K hκ hf hderiv l)).add
      ((hasCoefficientDerivAt_derivation L hderiv l).constMul b)
  refine LaurentPolynomial.ext fun e => ?_
  have h0 : HasDerivAt (fun s => seriesCoefficient j e (a * residualLaplacian G (f s) l +
      truncatedOperator { G with eta := η s } V hA oN K (f s) l + b * derivation L (f s) l))
      0 t := by
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun s => ?_)
    simp only [seriesCoefficient, ← hM s (f s) j hj, hmaster s l j hj]
    rfl
  have h1 := (hall j e).unique h0
  have h2 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff e) (hM t f' j hj)
  simp only [seriesCoefficient, map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
    Pi.add_apply] at h1 h2 ⊢
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  linear_combination h1 + h2

end QuantisationTheory.BVBFV
