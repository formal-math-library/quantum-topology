/-
The operator of the master equation along a family of propagators, on families in the time.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Differentiated
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Lifted

/-!
# `ħ² Δ + Ω_t` on families

On formal functionals `Ω` is the extension of the boundary operator of the boundary variables, and
the extension respects composition.  So with `dΩ/dt = [Z, Ω]` on boundary variables and `Z` of
degree zero, `ħ² Δ + Ω_t` is transported by the extension of `Z`.

## Main definitions

* `QuantisationTheory.BVBFV.laplacianFamily`: the Laplacian on families.
* `QuantisationTheory.BVBFV.masterFamily`: `ħ² Δ + Ω_t`.

## Main results

* `QuantisationTheory.BVBFV.boundaryOperator_eq_extend`: `Ω` is an extension.
* `QuantisationTheory.BVBFV.extendTime_extendTime`
* `QuantisationTheory.BVBFV.timeValue_masterFamily`
* `QuantisationTheory.BVBFV.timeDeriv_masterFamily`: **the transport.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Extensions compose.** -/
theorem extendTime_extendTime
    {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    (Z X : (List ((G.boundaryData η).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      (List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]))
    (F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :
    extendTime η Z (extendTime η X F) = extendTime η (Z ∘ₗ X) F := by
  funext l
  refine congrArg (_ * ·) (congrFun (congrArg Z (funext fun b => ?_))
    (l.filterMap (boundaryPart? G η)))
  show _ * X (F ∘ withResidualTail η (withResidualTail η l b)) _ = _
  rw [boundarySortingSign_withResidualTail, filterMap_withResidualTail,
    withResidualTail_withResidualTail, Int.cast_one, one_mul]

variable [T2Space N] [CompactSpace N] [Fintype ι] (G) (hA : IsClopen G.aPart)
  (V : Interaction n M ι) (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The derivation of the boundary differential on formal functionals is an extension. -/
theorem derivation_boundaryMap_eq_extend {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (l : List (G.variables ι).Point) :
    derivation (boundaryMap G hA) f l = (boundarySortingSign G.eta l : StateRing) *
      derivation (boundaryMap (G.boundaryData G.eta) hA) (f ∘ withResidualTail G.eta l)
        (l.filterMap (boundaryPart? G G.eta)) := by
  set L := l.filter fun x => (boundaryPart? G G.eta x).isNone with hL
  have hres : ∀ x ∈ L, (boundaryMap G hA).apply x = [] := fun x hx => by
    obtain ⟨_ | c, α⟩ := x
    · rfl
    · simp [hL, boundaryPart?] at hx
  have hzero : ∀ (m : List (G.variables ι).Point) (g : List (G.variables ι).Point → StateRing),
      (∀ x ∈ m, (boundaryMap G hA).apply x = []) → derivation (boundaryMap G hA) g m = 0 := by
    intro m
    induction m with
    | nil => exact fun g _ => rfl
    | cons x m ih =>
      intro g h
      rw [derivation_cons, h x List.mem_cons_self, ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp
  have happend : ∀ (A : List (G.variables ι).Point) (g : List (G.variables ι).Point → StateRing),
      derivation (boundaryMap G hA) g (A ++ L) =
        derivation (boundaryMap G hA) (fun m => g (m ++ L)) A := by
    intro A
    induction A with
    | nil => exact fun g => hzero L g hres
    | cons x A ih =>
      exact fun g => by rw [List.cons_append, derivation_cons, derivation_cons, ih]; rfl
  rw [apply_eq_sortingSign_mul_filter (derivation_mem (boundaryMap G hA) hf)
    (fun x => (boundaryPart? G G.eta x).isSome) l]
  refine congrArg₂ (· * ·) rfl ?_
  rw [show (l.filter fun x => !(boundaryPart? G G.eta x).isSome) = L by
      simp [hL, Option.not_isSome],
    ← map_boundaryInclusion_filterMap, happend,
    derivation_map (boundaryMap G hA) (boundaryMap (G.boundaryData G.eta) hA) _
      (fun x => (degree_boundaryInclusion G x).1) (apply_boundaryMap_inclusion G hA)]
  rfl

include hA in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω` on formal functionals is the extension of the boundary operator.** -/
theorem boundaryOperator_eq_extend (hn : n ≠ 0) {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (l : List (G.variables ι).Point) :
    boundaryOperator V G oN f l = (boundarySortingSign G.eta l : StateRing) *
      boundaryOperator V (G.boundaryData G.eta) oN (f ∘ withResidualTail G.eta l)
        (l.filterMap (boundaryPart? G G.eta)) := by
  refine PowerSeries.ext fun j => ?_
  have hA' : IsClopen (G.boundaryData G.eta).aPart := hA
  rw [agreeUpTo_boundaryOperator G hA V hn oN j f l j le_rfl,
    AgreeUpTo.mul_left (agreeUpTo_boundaryOperator (G.boundaryData G.eta) hA' V hn oN j
      (f ∘ withResidualTail G.eta l) (l.filterMap (boundaryPart? G G.eta))) _ j le_rfl,
    mul_add, derivation_boundaryMap_eq_extend G hA hf, mul_left_comm (_ : StateRing),
    ← collapseField_liftKernel_eq _ hf]
  refine congrArg (fun z => PowerSeries.coeff j (_ + z)) (splitSum_congr fun S T _ => ?_)
  by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
  · rw [operatorKernel_eq_nil_of_mem V G oN j hS, liftKernel_eq_nil_of_mem _ hS]
  obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
  rw [listKernelValue_operatorKernel_inclusion, listKernelValue_liftKernel]

include hA in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- For another propagator on the variables of `G`. -/
theorem boundaryOperator_eq_extend_eta
    (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (hn : n ≠ 0) {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (l : List (G.variables ι).Point) :
    boundaryOperator V { G with eta := η } oN f l = (boundarySortingSign G.eta l : StateRing) *
      boundaryOperator V (G.boundaryData η) oN (f ∘ withResidualTail G.eta l)
        (l.filterMap (boundaryPart? G G.eta)) := by
  have e := boundaryOperator_eq_extend { G with eta := η } hA V oN hn hf l
  have h : boundaryPart? { G with eta := η } (ι := ι) η = boundaryPart? G G.eta := by
    funext x
    obtain ⟨_ | c, α⟩ := x <;> rfl
  have h' : boundaryInclusion { G with eta := η } (ι := ι) η = boundaryInclusion G G.eta := by
    funext x
    obtain ⟨⟨_, _, e⟩ | c, α⟩ := x
    · exact (e : Empty).elim
    · rfl
  have e1 : boundarySortingSign (G := { G with eta := η }) η l =
      boundarySortingSign G.eta l := by
    unfold boundarySortingSign
    rw [h]
    rfl
  have e2 : withResidualTail (G := { G with eta := η }) η l = withResidualTail G.eta l := by
    unfold withResidualTail
    rw [h, h']
    rfl
  rw [e1, e2, h] at e
  exact e

/-- The Laplacian on families. -/
def laplacianFamily :
    (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) where
  toFun F l := ∑ i : ι, ∑ r : G.Res,
    koszulSign (PowerSeries (LaurentPolynomial ℂ)[X]) 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) *
      F (residualPoint G false i r :: residualPoint G true i r :: l)
  map_add' F F' := funext fun l => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a F := funext fun l => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- It commutes with evaluation. -/
theorem evalTime_laplacianFamily (a : LaurentPolynomial ℂ)
    (F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])
    (l : List (G.variables ι).Point) :
    evalTime a (laplacianFamily G F l) = residualLaplacian G (evalTime a ∘ F) l := by
  simp only [laplacianFamily, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, koszulSign,
    map_intCast, residualLaplacian, Function.comp_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The Laplacian of constants is constant. -/
theorem timeDeriv_laplacianFamily (f : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) : timeDeriv (laplacianFamily G (constTime ∘ f) l) = 0 := by
  have h : laplacianFamily G (constTime ∘ f) l = constTime (residualLaplacian G f l) := by
    simp only [laplacianFamily, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, koszulSign,
      map_intCast, residualLaplacian, Function.comp_apply]
  rw [h, timeDeriv_constTime]

/-- **`ħ² Δ + Ω_t`.** -/
def masterFamily
    (κ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (PowerSeries (LaurentPolynomial ℂ)[X] ×
        List ((G.boundaryData G.eta).variables ι).Point)) :
    (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
  constTime (constantCoefficient 1 2) • laplacianFamily G +
    extendTime G.eta (operatorFamily (G.boundaryData G.eta) hA κ)

variable {V oN}
  {η : ℕ → (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {κ τ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
    List (PowerSeries (LaurentPolynomial ℂ)[X] × List ((G.boundaryData G.eta).variables ι).Point)}
  (hn : n ≠ 0)
  (hκ : ∀ (r i : ℕ), ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
    ∀ U, PowerSeries.coeff i
        (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (κ i)) x U) =
      PowerSeries.coeff i
        (collapseField (operatorKernel V (G.boundaryData (η r)) oN i) x U))

include hn hκ

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **At a natural time it is the operator of the master equation.** -/
theorem timeValue_masterFamily (r : ℕ) {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) :
    timeValue (masterFamily G hA κ) (r : LaurentPolynomial ℂ) f =
      masterOperator V { G with eta := η r } oN f := by
  funext l
  have hX : timeValue (operatorFamily (G.boundaryData G.eta) hA κ) (r : LaurentPolynomial ℂ)
      (f ∘ withResidualTail G.eta l) =
        boundaryOperator V (G.boundaryData (η r)) oN (f ∘ withResidualTail G.eta l) :=
    timeValue_operatorFamily (G.boundaryData G.eta) hA hn hκ r
      (mem_formalFunctionals_inclusion_append G hf _)
  show evalTime (r : LaurentPolynomial ℂ) (constTime (constantCoefficient 1 2) *
      laplacianFamily G (constTime ∘ f) l + _ * _) = _
  rw [map_add, map_mul, map_mul, evalTime_constTime, map_intCast, evalTime_laplacianFamily]
  refine congrArg₂ (· + ·) (congrArg (_ * ·) ?_) ?_
  · exact congrFun (congrArg (residualLaplacian G)
      (funext fun m => evalTime_constTime (r : LaurentPolynomial ℂ) (f m))) l
  · refine (congrArg (_ * ·) (congrFun hX (l.filterMap (boundaryPart? G G.eta)))).trans ?_
    exact (boundaryOperator_eq_extend_eta G hA V oN (η r) hn hf l).symm

section Transport

variable
  (hτ : ∀ (r i K : ℕ), i ≤ K →
    ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing, ∀ U,
    PowerSeries.coeff i
        (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ i)) x U) =
      PowerSeries.coeff i
        (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) x U))
  (hkeep : ∀ r : ℕ, ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
    IsWordSymmetric (G.boundaryData G.eta) x →
    boundaryOperator V (G.boundaryData (η r)) oN x ∈
        formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing ∧
      timeValue (fieldFamily τ) (r : LaurentPolynomial ℂ) x ∈
        formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing)
  (hcomm : ∀ (r K : ℕ), ∀ x ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
    IsWordSymmetric (G.boundaryData G.eta) x → ∀ U, ∀ j ≤ K, PowerSeries.coeff j
        (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
          (mapKernel timeDeriv (κ K))) x U) =
      PowerSeries.coeff j
        (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K))
            (truncatedOperator (G.boundaryData (η r)) V hA oN K x) U -
          truncatedOperator (G.boundaryData (η r)) V hA oN K
            (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) x) U))
  {f : List (G.variables ι).Point → StateRing}
  (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (hfw : IsWordSymmetric G f)

include hτ hkeep hcomm hf hfw

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- The derivative of the extended boundary operator on constants. -/
theorem timeDeriv_extendTime_operatorFamily (l : List (G.variables ι).Point) :
    timeDeriv (extendTime G.eta (operatorFamily (G.boundaryData G.eta) hA κ)
        (constTime ∘ f) l) =
      extendTime G.eta (fieldFamily τ ∘ₗ operatorFamily (G.boundaryData G.eta) hA κ)
          (constTime ∘ f) l -
        extendTime G.eta (operatorFamily (G.boundaryData G.eta) hA κ ∘ₗ fieldFamily τ)
          (constTime ∘ f) l := by
  set F := (constTime ∘ f) ∘ withResidualTail G.eta l
  have hmem : F ∈ timeFunctionals ι (G.boundaryData G.eta) :=
    constTime_mem_timeFunctionals (F := f ∘ withResidualTail G.eta l)
      (mem_formalFunctionals_inclusion_append G hf _)
      (isWordSymmetric_inclusion_append G hfw _)
  have hzero : timeDeriv ∘ F = 0 := funext fun m => timeDeriv_constTime _
  have h := congrFun (timeDeriv_operatorFamily (G.boundaryData G.eta) (V := V) (oN := oN) hA hn
    (η := η) (κ := κ) (τ := τ) hκ hτ hkeep hcomm hmem) (l.filterMap (boundaryPart? G G.eta))
  set m := l.filterMap (boundaryPart? G G.eta)
  set X := operatorFamily (G.boundaryData G.eta) hA κ
  have h0 : X (timeDeriv ∘ F) = 0 := (congrArg X hzero).trans (map_zero X)
  have h' : timeDeriv (X F m) = fieldFamily τ (X F) m - X (fieldFamily τ F) m :=
    ((sub_eq_self.2 (congrFun h0 m)).symm.trans h)
  have hc : timeDeriv (boundarySortingSign G.eta l : PowerSeries (LaurentPolynomial ℂ)[X]) = 0 :=
    (congrArg timeDeriv (map_intCast (constTime (A := LaurentPolynomial ℂ)) _).symm).trans
      (timeDeriv_constTime _)
  have e : ∀ Y, extendTime G.eta Y (constTime ∘ f) l =
      (boundarySortingSign G.eta l : PowerSeries (LaurentPolynomial ℂ)[X]) * Y F m := fun Y => rfl
  rw [e, e, e, LinearMap.comp_apply, LinearMap.comp_apply, timeDeriv_mul, hc, h', zero_mul,
    zero_add, mul_sub]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **It is transported by the extension of `τ_t`.** -/
theorem timeDeriv_masterFamily
    (heven : ∀ (r K : ℕ), ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      IsEvenKernel (mapKernel (evalTime (r : LaurentPolynomial ℂ)) (τ K)) g) :
    timeDeriv ∘ masterFamily G hA κ (constTime ∘ f) =
      extendTime G.eta (fieldFamily τ) (masterFamily G hA κ (constTime ∘ f)) -
        masterFamily G hA κ (extendTime G.eta (fieldFamily τ) (constTime ∘ f)) := by
  set Z := extendTime G.eta (fieldFamily τ)
  set a := constTime (A := LaurentPolynomial ℂ) (constantCoefficient 1 2)
  have hΔ : Z (laplacianFamily G (constTime ∘ f)) = laplacianFamily G (Z (constTime ∘ f)) := by
    refine funext_evalTime fun r => funext fun l => ?_
    have hconst : evalTime (r : LaurentPolynomial ℂ) ∘ constTime ∘ f = f :=
      funext fun m => evalTime_constTime (r : LaurentPolynomial ℂ) (f m)
    have hΔf : evalTime (r : LaurentPolynomial ℂ) ∘ laplacianFamily G (constTime ∘ f) =
        residualLaplacian G f :=
      funext fun m => (evalTime_laplacianFamily G _ _ m).trans (by rw [hconst])
    rw [← timeValue_evalTime, hΔf, Function.comp_apply, evalTime_laplacianFamily,
      ← timeValue_evalTime, hconst]
    refine PowerSeries.ext fun j => ?_
    rw [coeff_timeValue_extendTime (hτ r)
        (IsSymmetricFunctional.residualLaplacian ⟨hf, hfw⟩).1 le_rfl,
      collapseField_residualLaplacian_of_even (heven r j) hf]
    exact (agreeUpTo_residualLaplacian
      (fun m i hi => coeff_timeValue_extendTime (hτ r) hf hi m) l j le_rfl).symm
  have hrhs : Z (masterFamily G hA κ (constTime ∘ f)) - masterFamily G hA κ (Z (constTime ∘ f)) =
      extendTime G.eta (fieldFamily τ ∘ₗ operatorFamily (G.boundaryData G.eta) hA κ)
          (constTime ∘ f) -
        extendTime G.eta (operatorFamily (G.boundaryData G.eta) hA κ ∘ₗ fieldFamily τ)
          (constTime ∘ f) := by
    rw [masterFamily, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul, hΔ, extendTime_extendTime, extendTime_extendTime]
    abel
  funext l
  rw [hrhs, Pi.sub_apply,
    ← timeDeriv_extendTime_operatorFamily G hA hn hκ hτ hkeep hcomm hf hfw l]
  show timeDeriv (a * laplacianFamily G (constTime ∘ f) l +
    extendTime G.eta (operatorFamily (G.boundaryData G.eta) hA κ) (constTime ∘ f) l) = _
  rw [map_add, timeDeriv_mul, timeDeriv_constTime, timeDeriv_laplacianFamily, mul_zero,
    zero_mul, add_zero, zero_add]

end Transport

end QuantisationTheory.BVBFV

end
