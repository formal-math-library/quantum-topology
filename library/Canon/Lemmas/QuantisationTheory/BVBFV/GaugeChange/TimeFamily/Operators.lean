/-
The boundary operator and its transport along a family, as operators on families in the time.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.TimeKernel
import Canon.Lemmas.FieldTheory.BVBFV.UnipotentChange
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.TimeDerivative
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Graded
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Times

/-!
# `Ω_t` and `τ_t` as operators on families

Given for each order collapsing fields with polynomials in the time as coefficients, with the
values of `Ω_pert` and of a field `τ` at the natural times, the limits are operators on families
with the boundary operators and `τ` as values.  If at each of these times `Ω' = τ Ω - Ω τ` to
every order, then `dX/dt = [Z, X]`.

## Main definitions

* `QuantisationTheory.BVBFV.operatorFamily`: `Ω_t`.
* `QuantisationTheory.BVBFV.fieldFamily`: `τ_t`.

## Main results

* `QuantisationTheory.BVBFV.timeValue_operatorFamily`
* `QuantisationTheory.BVBFV.timeDeriv_operatorFamily`: the commutator equation.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open FieldTheoryResults.BVBFV

variable {W : GradedSpace.{0}}

/-- A collapsing field without coefficients of order zero uses lower coefficients. -/
theorem timeCoordinate_collapseField_mem
    {κ : List W.Point → List (PowerSeries (LaurentPolynomial ℂ)[X] × List W.Point)}
    (hκ : ∀ S, ∀ c ∈ κ S, PowerSeries.constantCoeff c.1 = 0) (i : ℕ) (l : List W.Point) :
    (timeCoordinate (l, i)).comp (collapseFieldLinear κ).toAddMonoidHom ∈
      timeRows (LaurentPolynomial ℂ) (List W.Point) i := by
  classical
  have hsum : (timeCoordinate (l, i)).comp (collapseFieldLinear κ).toAddMonoidHom =
      (((splits (PowerSeries (LaurentPolynomial ℂ)[X]) l).map fun s =>
        ((κ s.1).map fun c => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
          PowerSeries.coeff p.1 (s.2.2 * c.1) • timeCoordinate (c.2 ++ s.2.1, p.2)).sum).sum) := by
    refine AddMonoidHom.ext fun G => ?_
    simp only [AddMonoidHom.comp_apply, timeCoordinate_apply, LinearMap.toAddMonoidHom_coe,
      collapseFieldLinear, LinearMap.coe_mk, AddHom.coe_mk, collapseField, splitSum,
      listKernelValue, map_list_sum, List.map_map]
    have happ : ∀ L : List ((List W.Point → PowerSeries (LaurentPolynomial ℂ)[X]) →+
        (LaurentPolynomial ℂ)[X]), L.sum G = (L.map fun f => f G).sum := fun L =>
      map_list_sum ((AddMonoidHom.eval (M := List W.Point → PowerSeries (LaurentPolynomial ℂ)[X]))
        G) L
    rw [happ, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    simp only [Function.comp_apply]
    rw [happ, ← List.sum_map_mul_left, map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
      smul_eq_mul, timeCoordinate_apply]
    rw [← mul_assoc, PowerSeries.coeff_mul]
  rw [hsum]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
  refine list_sum_mem fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  refine Submodule.sum_mem _ fun p hp => ?_
  by_cases h0 : p.1 = 0
  · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hκ _ c hc, mul_zero, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (timeCoordinate_mem (show p.2 < i by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega))

/-- The value of a collapsing field at one time. -/
theorem timeValue_collapseFieldLinear
    (κ : List W.Point → List (PowerSeries (LaurentPolynomial ℂ)[X] × List W.Point))
    (a : LaurentPolynomial ℂ) (F : List W.Point → StateRing) :
    timeValue (collapseFieldLinear κ) a F = collapseField (mapKernel (evalTime a) κ) F := by
  show evalTime a ∘ collapseFieldLinear κ (constTime ∘ F) = _
  rw [evalTime_collapseField]
  exact congrArg _ (funext fun l => evalTime_constTime a (F l))

/-- A ring homomorphism of the values commutes with derivations. -/
theorem map_derivation {R R' : Type*} [CommRing R] [CommRing R'] {s : ℤ} (φ : R →+ R')
    (L : GradedMap W W s) (f : List W.Point → R) (l : List W.Point) :
    φ (derivation L f l) = derivation L (φ ∘ f) l := by
  induction l generalizing f with
  | nil => exact map_zero φ
  | cons x l ih =>
    simp only [derivation_cons, map_add, map_list_sum, List.map_map, koszulSign, ← zsmul_eq_mul,
      map_zsmul, ih]
    rfl

/-- One order of a formal functional is formal. -/
theorem coefficientPart_mem {F : List W.Point → StateRing}
    (hF : F ∈ formalFunctionals W StateRing) (m : ℕ) :
    coefficientPart m F ∈ formalFunctionals W StateRing :=
  comp_mem_formalFunctionals
    ((PowerSeries.C (R := LaurentPolynomial ℂ)).toAddMonoidHom.comp
      (PowerSeries.coeff (R := LaurentPolynomial ℂ) m).toAddMonoidHom)
    (fun c x => by simp [Algebra.smul_def, PowerSeries.algebraMap_apply]) hF

/-- The limit of collapsing fields given for each order. -/
def fieldFamily (τ : ℕ → List W.Point → List (PowerSeries (LaurentPolynomial ℂ)[X] × List W.Point)) :
    (List W.Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      (List W.Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
  gradedLimit fun i => collapseFieldLinear (τ i)

/-- It uses lower coefficients. -/
theorem hasLowerRows_fieldFamily
    {τ : ℕ → List W.Point → List (PowerSeries (LaurentPolynomial ℂ)[X] × List W.Point)}
    (hτ : ∀ i S, ∀ c ∈ τ i S, PowerSeries.constantCoeff c.1 = 0) :
    HasLowerRows (fieldFamily τ) :=
  hasLowerRows_gradedLimit _ fun i => timeCoordinate_collapseField_mem (hτ i) i

/-- **Its values to an order** are those of the field of that order, if the fields agree on
formal functionals at the time. -/
theorem coeff_timeValue_fieldFamily
    {τ : ℕ → List W.Point → List (PowerSeries (LaurentPolynomial ℂ)[X] × List W.Point)}
    {a : LaurentPolynomial ℂ}
    (hτ : ∀ i K, i ≤ K → ∀ x ∈ formalFunctionals W StateRing, ∀ l,
      PowerSeries.coeff i (collapseField (mapKernel (evalTime a) (τ i)) x l) =
        PowerSeries.coeff i (collapseField (mapKernel (evalTime a) (τ K)) x l))
    {F : List W.Point → StateRing} (hF : F ∈ formalFunctionals W StateRing) {j K : ℕ} (hj : j ≤ K)
    (l : List W.Point) :
    PowerSeries.coeff j (timeValue (fieldFamily τ) a F l) =
      PowerSeries.coeff j (collapseField (mapKernel (evalTime a) (τ K)) F l) :=
  coeff_timeValue_gradedLimit _ a (collapseFieldLinear (mapKernel (evalTime a) (τ K))) F l j
    fun i hi m => by
      rw [timeValue_collapseFieldLinear]
      exact hτ i K (hi.trans hj) _ (coefficientPart_mem hF m) l

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (G : GaugeData n M N) (hA : IsClopen G.aPart)

/-- **The boundary operator along a family**, from collapsing fields given for each order. -/
def operatorFamily
    (κ : ℕ → List (G.variables ι).Point →
      List (PowerSeries (LaurentPolynomial ℂ)[X] × List (G.variables ι).Point)) :
    (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
  gradedLimit fun i => constTime (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1) •
    derivationHom (boundaryMap G hA) + collapseFieldLinear (κ i)

variable [T2Space N] [CompactSpace N] [Fintype ι] {V : Interaction n M ι}
  {oN : Manifold.Orientation (𝓡 n) N} (hn : n ≠ 0)
  {η : ℕ → (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {κ τ : ℕ → List (G.variables ι).Point →
    List (PowerSeries (LaurentPolynomial ℂ)[X] × List (G.variables ι).Point)}
  (hκ : ∀ (r i : ℕ), ∀ x ∈ formalFunctionals (G.variables ι) StateRing, ∀ l,
    PowerSeries.coeff i
        (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (κ i)) x l) =
      PowerSeries.coeff i (collapseField (operatorKernel V { G with eta := η r } oN i) x l))

include hn hκ in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **At a natural time it is the boundary operator.** -/
theorem timeValue_operatorFamily (r : ℕ) {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    timeValue (operatorFamily G hA κ) (r : LaurentPolynomial ℂ) F =
      boundaryOperator V { G with eta := η r } oN F := by
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  funext l
  refine PowerSeries.ext fun j => ?_
  rw [agreeUpTo_boundaryOperator { G with eta := η r } hA V hn oN j F l j le_rfl]
  refine coeff_timeValue_gradedLimit _ _
    (c • derivationHom (boundaryMap { G with eta := η r } hA) +
      collapseFieldLinear (operatorKernel V { G with eta := η r } oN j)) F l j fun i hi m => ?_
  have hx := coefficientPart_mem hF m
  have hlhs : timeValue (constTime c • derivationHom (boundaryMap G hA) + collapseFieldLinear (κ i))
      (r : LaurentPolynomial ℂ) (coefficientPart m F) l =
      c * derivation (boundaryMap G hA) (coefficientPart m F) l +
        collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (κ i))
          (coefficientPart m F) l := by
    rw [← timeValue_collapseFieldLinear]
    have hD : evalTime (r : LaurentPolynomial ℂ)
        (derivation (boundaryMap G hA) (constTime ∘ coefficientPart m F) l) =
        derivation (boundaryMap G hA) (coefficientPart m F) l :=
      (map_derivation (evalTime (r : LaurentPolynomial ℂ)).toAddMonoidHom (boundaryMap G hA)
        (constTime ∘ coefficientPart m F) l).trans
        (congrArg (fun f => derivation (boundaryMap G hA) f l)
          (funext fun m' => evalTime_constTime _ _))
    show evalTime _ (constTime c * derivation (boundaryMap G hA) (constTime ∘ coefficientPart m F) l
      + _) = _
    rw [map_add, map_mul, evalTime_constTime, hD]
    rfl
  rw [hlhs, map_add, hκ r i _ hx l]
  show _ = PowerSeries.coeff i (c * derivation (boundaryMap { G with eta := η r } hA)
    (coefficientPart m F) l + collapseField (operatorKernel V { G with eta := η r } oN j)
      (coefficientPart m F) l)
  rw [map_add, ← coeff_perturbativeBoundaryOperator V { G with eta := η r } hn oN le_rfl,
    ← coeff_perturbativeBoundaryOperator V { G with eta := η r } hn oN hi,
    derivation_boundaryMap_with_eta G hA (η r)]

include hn hκ in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **`dX/dt = [Z, X]`** on constant families, if at each natural time `Ω' = τ Ω - Ω τ` to every
order. -/
theorem timeDeriv_operatorFamily
    (hτ : ∀ (r i K : ℕ), i ≤ K → ∀ x ∈ formalFunctionals (G.variables ι) StateRing, ∀ l,
      PowerSeries.coeff i
          (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ i)) x l) =
        PowerSeries.coeff i
          (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) x l))
    (hkeep : ∀ r : ℕ, ∀ x ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G x →
      boundaryOperator V { G with eta := η r } oN x ∈ formalFunctionals (G.variables ι) StateRing ∧
      timeValue (fieldFamily τ) (r : LaurentPolynomial ℂ) x ∈
        formalFunctionals (G.variables ι) StateRing)
    (hcomm : ∀ (r K : ℕ), ∀ x ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G x →
      ∀ l, ∀ j ≤ K, PowerSeries.coeff j
          (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (mapKernel timeDeriv (κ K)))
            x l) =
        PowerSeries.coeff j
          (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K))
              (truncatedOperator { G with eta := η r } V hA oN K x) l -
            truncatedOperator { G with eta := η r } V hA oN K
              (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) x) l))
    {F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hF : F ∈ timeFunctionals ι G) :
    timeDeriv ∘ operatorFamily G hA κ F - operatorFamily G hA κ (timeDeriv ∘ F) =
      fieldFamily τ (operatorFamily G hA κ F) - operatorFamily G hA κ (fieldFamily τ F) := by
  set X := operatorFamily G hA κ
  set Z := fieldFamily τ
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set T : ℕ → (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) := fun i =>
    constTime c • derivationHom (boundaryMap G hA) + collapseFieldLinear (κ i)
  have hder : ∀ i (H : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]),
      timeDeriv ∘ T i H - T i (timeDeriv ∘ H) =
        collapseFieldLinear (mapKernel timeDeriv (κ i)) H := by
    intro i H
    simp only [T]
    rw [← timeDeriv_collapseField]
    funext l
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.sub_apply, Function.comp_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, timeDeriv_mul, timeDeriv_constTime,
      zero_mul, zero_add]
    rw [show derivationHom (boundaryMap G hA) (timeDeriv ∘ H) l =
      timeDeriv (derivationHom (boundaryMap G hA) H l) from
        (map_derivation timeDeriv (boundaryMap G hA) H l).symm]
    abel
  rw [show timeDeriv ∘ X F - X (timeDeriv ∘ F) = _ from timeDeriv_gradedLimit _ hder F]
  refine funext_evalTime fun r => ?_
  set a : LaurentPolynomial ℂ := (r : LaurentPolynomial ℂ)
  set x := evalTime a ∘ F
  have hx := evalTime_mem hF a
  obtain ⟨hΩ, hZ⟩ := hkeep r x hx.1 hx.2
  have hrhs : evalTime a ∘ (Z (X F) - X (Z F)) =
      timeValue Z a (boundaryOperator V { G with eta := η r } oN x) -
        boundaryOperator V { G with eta := η r } oN (timeValue Z a x) := by
    rw [← timeValue_operatorFamily G hA hn hκ r hx.1, ← timeValue_operatorFamily G hA hn hκ r hZ,
      timeValue_evalTime, timeValue_evalTime, timeValue_evalTime, timeValue_evalTime]
    exact funext fun l => map_sub _ _ _
  rw [hrhs, ← timeValue_evalTime]
  funext l
  refine PowerSeries.ext fun j => ?_
  have hagree : ∀ K x' m', AgreeUpTo K (boundaryOperator V { G with eta := η r } oN x' m')
      (truncatedOperator { G with eta := η r } V hA oN K x' m') :=
    agreeUpTo_boundaryOperator { G with eta := η r } hA V hn oN
  have hl : PowerSeries.coeff j (timeValue Z a (boundaryOperator V { G with eta := η r } oN x) l) =
      PowerSeries.coeff j (collapseField (mapKernel (evalTime a) (τ j))
        (truncatedOperator { G with eta := η r } V hA oN j x) l) :=
    (coeff_timeValue_fieldFamily (hτ r) hΩ le_rfl l).trans
      (AgreeUpTo.collapseField _ (hagree j x) l j le_rfl)
  have hr : PowerSeries.coeff j
      (boundaryOperator V { G with eta := η r } oN (timeValue Z a x) l) =
      PowerSeries.coeff j (truncatedOperator { G with eta := η r } V hA oN j
        (collapseField (mapKernel (evalTime a) (τ j)) x) l) :=
    (hagree j _ l j le_rfl).trans (agreeUpTo_truncatedOperator { G with eta := η r } V hA oN j
      (fun m i hi => coeff_timeValue_fieldFamily (hτ r) hx.1 hi m) l j le_rfl)
  rw [Pi.sub_apply, map_sub, hl, hr, ← map_sub, ← hcomm r j x hx.1 hx.2 l j le_rfl]
  refine coeff_timeValue_gradedLimit _ a
    (collapseFieldLinear (mapKernel (evalTime a) (mapKernel timeDeriv (κ j)))) x l j
      fun i hi m => ?_
  rw [timeValue_collapseFieldLinear]
  have hm := coefficientPart_mem hx.1 m
  have hwm : IsWordSymmetric G (coefficientPart m x) :=
    comp_mem_wordSymmetricSubmodule G ((PowerSeries.C (R := LaurentPolynomial ℂ)).toAddMonoidHom.comp
      (PowerSeries.coeff (R := LaurentPolynomial ℂ) m).toAddMonoidHom) hx.2
  obtain ⟨hΩm, hZm⟩ := hkeep r _ hm hwm
  rw [hcomm r i _ hm hwm l i le_rfl]
  show _ = PowerSeries.coeff i (collapseField _ _ l)
  rw [hcomm r j _ hm hwm l i hi, map_sub, map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [← AgreeUpTo.collapseField _ (hagree i _) l i le_rfl,
      ← AgreeUpTo.collapseField _ (hagree j _) l i hi, hτ r i j hi _ hΩm l]
  · rw [← agreeUpTo_truncatedOperator { G with eta := η r } V hA oN i
        (fun m' k hk => coeff_timeValue_fieldFamily (hτ r) hm hk m') l i le_rfl,
      ← agreeUpTo_truncatedOperator { G with eta := η r } V hA oN j
        (fun m' k hk => coeff_timeValue_fieldFamily (hτ r) hm hk m') l i hi]
    exact (hagree i _ l i le_rfl).symm.trans (hagree j _ l i hi)

end QuantisationTheory.BVBFV

end
