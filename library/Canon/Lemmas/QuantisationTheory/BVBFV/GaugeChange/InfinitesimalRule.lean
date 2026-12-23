/-
States that follow the infinitesimal rule are equivalent up to a sign.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.ConjugationExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.UpToSign

/-!
# The infinitesimal rule for the boundary operator and the states

In the source the boundary operator and the state change along a family of data by
`dΩ/dt = [Ω, τ]` and `dψ/dt = (ħ² Δ + Ω) χ - τ ψ`.  Here the families are polynomials in the time
`t` in each order of the vertex variable.  The states at the two ends of such a family are
equivalent up to a sign, by the operator that solves `du/dt = -τ u`.

## Main results

* `QuantisationTheory.BVBFV.areEquivalentUpToSign_of_infinitesimalRule`
-/

open scoped Manifold ContDiff Polynomial
open BVBFV StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Extension

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}
  {Z : (List ((G.boundaryData G.eta).variables ι).Point →
      PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
    List ((G.boundaryData G.eta).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
  {F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}

/-- A family of operators on boundary fields, extended to all fields, at one time. -/
theorem evalTime_extendTime_eq (a : LaurentPolynomial ℂ) : evalTime a ∘ extendTime G.eta Z F =
    extendToResidual G G.eta (timeValue Z a) (evalTime a ∘ F) :=
  funext fun l => (map_mul (evalTime a) _ _).trans (congrArg₂ (· * ·) (map_intCast _ _)
    (congrFun (timeValue_evalTime Z a (F ∘ withResidualTail G.eta l)).symm _))

/-- The dependence of a family on the boundary fields. -/
theorem comp_withResidualTail_mem_timeFunctionals (hF : F ∈ timeFunctionals ι G)
    (l : List (G.variables ι).Point) :
    F ∘ withResidualTail G.eta l ∈ timeFunctionals ι (G.boundaryData G.eta) :=
  mem_timeFunctionals_of_evalTime fun r =>
    have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
    have h' := isSymmetricFunctional_comp_withResidualTail (G := G) ⟨h.1, h.2⟩ l
    ⟨h'.1, h'.2⟩

variable (hZ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
  Z F ∈ timeFunctionals ι (G.boundaryData G.eta) ∧ ∀ m, HasDegree m F → HasDegree m (Z F))

include hZ

/-- A family of operators at one time. -/
theorem isFunctionalOperator_timeValue_family (a : LaurentPolynomial ℂ) :
    IsFunctionalOperator G (timeValue Z a) where
  map_symmetric hF :=
    have h := evalTime_mem (hZ _ (constTime_mem_timeFunctionals hF.1 hF.2)).1 a
    ⟨h.1, h.2⟩
  map_add _ _ := map_add _ _ _
  map_smul b _ _ := map_smul _ b _

/-- A family of operators of degree zero at one time. -/
theorem hasDegree_timeValue_family (a : LaurentPolynomial ℂ)
    {f : List ((G.boundaryData G.eta).variables ι).Point → StateRing}
    (hf : IsSymmetricFunctional (G := G.boundaryData G.eta) f) {m : ℤ} (hm : HasDegree m f) :
    HasDegree m (timeValue Z a f) := fun l hl =>
  (congrArg (evalTime a) ((hZ _ (constTime_mem_timeFunctionals hf.1 hf.2)).2 m
    (fun l hl => (congrArg constTime (hm l hl)).trans (map_zero _)) l hl)).trans (map_zero _)

/-- The extension keeps the families and their degrees. -/
theorem extendTime_mem_and_hasDegree (hF : F ∈ timeFunctionals ι G) :
    extendTime G.eta Z F ∈ timeFunctionals ι G ∧
      ∀ m, HasDegree m F → HasDegree m (extendTime G.eta Z F) := by
  refine ⟨mem_timeFunctionals_of_evalTime fun r => ?_, fun m hm l hl =>
    eq_of_evalTime_eq fun r => ?_⟩ <;>
    have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
  · rw [evalTime_extendTime_eq]
    exact (isFunctionalOperator_timeValue_family hZ r).isSymmetricFunctional ⟨h.1, h.2⟩
  · exact (congrFun (evalTime_extendTime_eq (r : LaurentPolynomial ℂ)) l).trans
      ((IsFunctionalOperator.hasDegree (G := G)
        (fun hf _ hm => hasDegree_timeValue_family hZ r hf hm) ⟨h.1, h.2⟩
        (fun l hl => (congrArg _ (hm l hl)).trans (map_zero _)) l hl).trans (map_zero _).symm)

variable [Fintype ι]

/-- The extension commutes with the Laplacian of the residual fields. -/
theorem extendTime_laplacianFamily_comm (hF : F ∈ timeFunctionals ι G) {m : ℤ}
    (hm : HasDegree m F) :
    extendTime G.eta Z (laplacianFamily G F) = laplacianFamily G (extendTime G.eta Z F) :=
  funext_evalTime fun r => by
    have h := evalTime_mem hF (r : LaurentPolynomial ℂ)
    have e : ∀ F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X],
        evalTime (r : LaurentPolynomial ℂ) ∘ laplacianFamily G F =
          residualLaplacian G (evalTime (r : LaurentPolynomial ℂ) ∘ F) :=
      fun F => funext (evalTime_laplacianFamily G _ F)
    rw [evalTime_extendTime_eq, e, e, evalTime_extendTime_eq]
    exact (isFunctionalOperator_timeValue_family hZ _).extendToResidual_residualLaplacian
      (fun hf _ hm => hasDegree_timeValue_family hZ r hf hm) ⟨h.1, h.2⟩
      (k := m) fun l hl => (congrArg _ (hm l hl)).trans (map_zero _)

variable {Ω : (List ((G.boundaryData G.eta).variables ι).Point →
      PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
    List ((G.boundaryData G.eta).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}

omit hZ [Fintype ι] in
/-- The derivative of an extended family of operators. -/
theorem timeDeriv_extendTime_sub (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = Z (Ω F) - Ω (Z F)) (hF : F ∈ timeFunctionals ι G) :
    timeDeriv ∘ extendTime G.eta Ω F - extendTime G.eta Ω (timeDeriv ∘ F) =
      extendTime G.eta Z (extendTime G.eta Ω F) - extendTime G.eta Ω (extendTime G.eta Z F) := by
  rw [extendTime_extendTime, extendTime_extendTime]
  funext l
  have hc : ∀ (k : ℤ) (p : PowerSeries (LaurentPolynomial ℂ)[X]),
      timeDeriv ((k : PowerSeries (LaurentPolynomial ℂ)[X]) * p) = k * timeDeriv p := fun k p => by
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
  have h := congrFun (hΩ _ (comp_withResidualTail_mem_timeFunctionals hF l))
    (l.filterMap (boundaryPart? G G.eta))
  simp only [Pi.sub_apply, Function.comp_apply] at h ⊢
  refine (congrArg (· - _) (hc _ _)).trans ?_
  exact (mul_sub _ _ _).symm.trans ((congrArg (_ * ·) h).trans (mul_sub _ _ _))

variable (G Ω) in
/-- The family `ħ² Δ + Ω` for a family `Ω` of operators on boundary fields. -/
def extendedMaster :
    (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
  constTime (constantCoefficient 1 2) • laplacianFamily G + extendTime G.eta Ω

/-- **The family `ħ² Δ + Ω` follows the same rule as `Ω`.** -/
theorem timeDeriv_extendedMaster (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = Z (Ω F) - Ω (Z F)) (hF : F ∈ timeFunctionals ι G)
    {m : ℤ} (hm : HasDegree m F) :
    timeDeriv ∘ extendedMaster G Ω F - extendedMaster G Ω (timeDeriv ∘ F) =
      extendTime G.eta Z (extendedMaster G Ω F) - extendedMaster G Ω (extendTime G.eta Z F) := by
  have hc : timeDeriv ∘ (constTime (constantCoefficient 1 2) • laplacianFamily G F) =
      constTime (constantCoefficient 1 2) • laplacianFamily G (timeDeriv ∘ F) := by
    funext l
    simp only [laplacianFamily, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, map_sum,
      koszulSign, ← zsmul_eq_mul, map_zsmul, Pi.smul_apply, smul_eq_mul, timeDeriv_mul,
      timeDeriv_constTime, zero_mul, zero_add]
  have ha : ∀ F' F'' : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X],
      timeDeriv ∘ (F' + F'') = timeDeriv ∘ F' + timeDeriv ∘ F'' := fun F' F'' =>
    funext fun l => map_add _ _ _
  simp only [extendedMaster, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [ha, hc, extendTime_laplacianFamily_comm hZ hF hm, add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub, timeDeriv_extendTime_sub hΩ hF]

omit hZ in
/-- The family `ħ² Δ + Ω` at one time. -/
theorem evalTime_extendedMaster [T2Space N] [CompactSpace N] {V : Interaction n M ι}
    {oN : Manifold.Orientation (𝓡 n) N} (hn : n ≠ 0) (hA : IsClopen G.aPart)
    {a : LaurentPolynomial ℂ} (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      evalTime a ∘ Ω F = boundaryOperator V (G.boundaryData G.eta) oN (evalTime a ∘ F))
    (hF : F ∈ timeFunctionals ι G) :
    evalTime a ∘ extendedMaster G Ω F = masterOperator V G oN (evalTime a ∘ F) := by
  funext l
  have h := congrFun (hΩ _ (comp_withResidualTail_mem_timeFunctionals hF l))
    (l.filterMap (boundaryPart? G G.eta))
  refine (map_add (evalTime a) _ _).trans (congrArg₂ (· + ·)
    ((map_mul (evalTime a) _ _).trans (congrArg₂ (· * ·) (evalTime_constTime _ _)
      (evalTime_laplacianFamily G a F l))) ((map_mul (evalTime a) _ _).trans ?_))
  rw [boundaryOperator_eq_extend G hA V oN hn (evalTime_mem hF a).1 l]
  exact congrArg₂ (· * ·) (map_intCast _ _) h

/-- **The end of a path** which follows the infinitesimal rule. -/
theorem exists_sub_extendToResidual_eq [T2Space N] [CompactSpace N] {V : Interaction n M ι}
    {oN : Manifold.Orientation (𝓡 n) N} (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hZ₀ : ∀ F l, (Z F l).constantCoeff = 0)
    (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = Z (Ω F) - Ω (Z F))
    (h₁ : ∀ F ∈ timeFunctionals ι (G.boundaryData G.eta),
      evalTime 1 ∘ Ω F = boundaryOperator V (G.boundaryData G.eta) oN (evalTime 1 ∘ F))
    {ψ χ : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hψ : ψ ∈ timeFunctionals ι G) (hχ : χ ∈ timeFunctionals ι G) (hdeg : HasDegree (-1) χ)
    (h : timeDeriv ∘ ψ = extendTime G.eta Z ψ + extendedMaster G Ω χ) :
    ∃ ξ, IsSymmetricFunctional (G := G) ξ ∧ HasDegree (-1) ξ ∧
      evalTime 1 ∘ ψ - extendToResidual G G.eta (pathExponential Z) (evalTime 0 ∘ ψ) =
        masterOperator V G oN ξ := by
  obtain ⟨ξ, hξ, e⟩ := exists_evalTime_one_eq (Z := extendTime G.eta Z)
    (M := extendedMaster G Ω) (fun F l => by simp [extendTime, hZ₀])
    (isPathInvariant_timeFunctionals_inf (m := -1)
      (fun F hF => (extendTime_mem_and_hasDegree hZ hF).1)
      fun F hF => (extendTime_mem_and_hasDegree hZ hF).2 _)
    (fun F hF => timeDeriv_extendedMaster hZ hΩ hF.1 hF.2) ⟨hχ, hdeg⟩ h
  have hξ₁ := evalTime_mem hξ.1 1
  refine ⟨evalTime 1 ∘ ξ, ⟨hξ₁.1, hξ₁.2⟩,
    fun l hl => (congrArg (evalTime 1) (hξ.2 l hl)).trans (map_zero _), ?_⟩
  rw [e, pathExponential_extendTime hZ₀ (evalTime_mem hψ 0).1,
    evalTime_extendedMaster hn hA h₁ hξ.1, add_sub_cancel_left]

end Extension

section Change

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} [Fintype ι] {G : GaugeData n M N}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {Ω τ : (List ((G.boundaryData η).variables ι).Point →
      PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
    List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}

omit [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The places of the boundary fields do not depend on the propagator. -/
theorem boundaryPart_with_eta :
    boundaryPart? { G with eta := η } (ι := ι) η = boundaryPart? G η := by
  funext x
  obtain ⟨_ | c, α⟩ := x <;> rfl

omit [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The signs do not depend on the propagator. -/
theorem boundarySortingSign_with_eta (l : List (G.variables ι).Point) :
    boundarySortingSign (G := { G with eta := η }) η l = boundarySortingSign (G := G) η l := by
  unfold boundarySortingSign
  rw [boundaryPart_with_eta]
  rfl

omit [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The residual fields of a list do not depend on the propagator. -/
theorem withResidualTail_with_eta (l : List (G.variables ι).Point) :
    withResidualTail (G := { G with eta := η }) η l = withResidualTail (G := G) η l := by
  have h : boundaryInclusion { G with eta := η } (ι := ι) η = boundaryInclusion G η := by
    funext x
    obtain ⟨⟨_, _, e⟩ | c, α⟩ := x
    · exact (e : Empty).elim
    · rfl
  unfold withResidualTail
  rw [boundaryPart_with_eta, h]
  rfl

omit [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The extension of a family does not depend on the propagator. -/
theorem extendTime_with_eta
    (F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :
    extendTime (G := { G with eta := η }) η Ω F = extendTime (G := G) η Ω F := by
  funext l
  have e : extendTime (G := { G with eta := η }) η Ω F l =
    (boundarySortingSign (G := { G with eta := η }) η l : PowerSeries (LaurentPolynomial ℂ)[X]) *
      Ω (F ∘ withResidualTail (G := { G with eta := η }) η l)
        (l.filterMap (boundaryPart? { G with eta := η } η)) := rfl
  rw [e, boundarySortingSign_with_eta (G := G), withResidualTail_with_eta (G := G),
    boundaryPart_with_eta (G := G)]
  rfl

/-- The end of a path which follows the infinitesimal rule, for a second propagator. -/
theorem exists_sub_extendToResidual_eq_masterOperator {V : Interaction n M ι}
    {oN : Manifold.Orientation (𝓡 n) N} (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hτ₀ : ∀ F l, ((-τ) F l).constantCoeff = 0)
    (hτ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      (-τ) F ∈ timeFunctionals ι (G.boundaryData η) ∧ ∀ m, HasDegree m F → HasDegree m ((-τ) F))
    (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = (-τ) (Ω F) - Ω ((-τ) F))
    (h₁ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      evalTime 1 ∘ Ω F = boundaryOperator V (G.boundaryData η) oN (evalTime 1 ∘ F))
    {ψ χ : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hψ : ψ ∈ timeFunctionals ι G) (hχ : χ ∈ timeFunctionals ι G) (hdeg : HasDegree (-1) χ)
    (h : timeDeriv ∘ ψ = constTime (constantCoefficient 1 2) • laplacianFamily G χ +
      extendTime η Ω χ - extendTime η τ ψ) :
    ∃ ξ, IsSymmetricFunctional (G := G) ξ ∧ HasDegree (-1) ξ ∧
      evalTime 1 ∘ ψ - extendToResidual G η (pathExponential (-τ)) (evalTime 0 ∘ ψ) =
        masterOperator V { G with eta := η } oN ξ := by
  obtain ⟨ξ, h1, h2, h3⟩ := exists_sub_extendToResidual_eq (G := { G with eta := η }) (V := V)
    (oN := oN) (Z := -τ) (Ω := Ω) (ψ := ψ) (χ := χ) hτ hn hA hτ₀ hΩ h₁ hψ hχ hdeg (by
      have e1 := extendTime_with_eta (G := G) (η := η) (Ω := -τ) ψ
      have e2 := extendTime_with_eta (G := G) (η := η) (Ω := Ω) χ
      refine h.trans ((sub_eq_neg_add _ _).trans (congrArg₂ (· + ·) (Eq.trans ?_ e1.symm)
        (congrArg (_ + ·) e2.symm)))
      exact funext fun l => (mul_neg _ _).symm)
  refine ⟨ξ, h1, h2, Eq.trans (congrArg (_ - ·) (funext fun l => ?_)) h3⟩
  have e : extendToResidual { G with eta := η } η (pathExponential (-τ)) (evalTime 0 ∘ ψ) l =
    (boundarySortingSign (G := { G with eta := η }) η l : StateRing) * pathExponential (-τ)
      ((evalTime 0 ∘ ψ) ∘ withResidualTail (G := { G with eta := η }) η l)
        (l.filterMap (boundaryPart? { G with eta := η } η)) := rfl
  refine Eq.trans ?_ e.symm
  rw [boundarySortingSign_with_eta (G := G), withResidualTail_with_eta (G := G),
    boundaryPart_with_eta (G := G)]
  rfl

end Change

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P} {ι : Type} [Fintype ι]
  {V : Interaction n P.M ι} {c : ResidualBases gf}

/-- **The infinitesimal rule gives equivalent states.**  Let `Ω_t` be a family of operators with
`dΩ/dt = Ω τ - τ Ω` that joins the boundary operators of two gauge fixings, with `τ` of degree zero
and without a term of order zero in the vertex variable, and let `dψ/dt = (ħ² Δ + Ω) χ - τ ψ`, with
`χ` of degree `-1`.  Then the states `ψ₀` and `ψ₁` are equivalent, up to a sign. -/
theorem areEquivalentUpToSign_of_infinitesimalRule (hn : n ≠ 0) {ε : StateRing}
    (hε : ε = 1 ∨ ε = -1)
    {Ω τ : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]}
    (hτ₀ : ∀ F l, (τ F l).constantCoeff = 0)
    (hτ : ∀ F ∈ timeFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      τ F ∈ timeFunctionals ι (c.gaugeData.boundaryData gf'.propagator) ∧
        ∀ m, HasDegree m F → HasDegree m (τ F))
    (hΩ : ∀ F ∈ timeFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = Ω (τ F) - τ (Ω F))
    (h₀ : ∀ F ∈ timeFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      evalTime 0 ∘ Ω F = boundaryOperator V (c.gaugeData.boundaryData gf.propagator)
        P.boundaryOrientation (evalTime 0 ∘ F))
    (h₁ : ∀ F ∈ timeFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      evalTime 1 ∘ Ω F = boundaryOperator V (c.gaugeData.boundaryData gf'.propagator)
        P.boundaryOrientation (evalTime 1 ∘ F))
    {ψ χ : List (c.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hψ : ψ ∈ timeFunctionals ι c.gaugeData) (hχ : χ ∈ timeFunctionals ι c.gaugeData)
    (hdeg : HasDegree (-1) χ)
    (h : timeDeriv ∘ ψ = constTime (constantCoefficient 1 2) • laplacianFamily c.gaugeData χ +
      extendTime gf'.propagator Ω χ - extendTime gf'.propagator τ ψ) :
    AreEquivalentUpToSign c gf' V Set.univ (evalTime 0 ∘ ψ) (ε • (evalTime 1 ∘ ψ)) := by
  have hZ₀ : ∀ F l, PowerSeries.constantCoeff ((-τ) F l) = 0 := fun F l => by simp [hτ₀]
  have hZ : ∀ F ∈ timeFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      (-τ) F ∈ timeFunctionals ι (c.gaugeData.boundaryData gf'.propagator) ∧
        ∀ m, HasDegree m F → HasDegree m ((-τ) F) := fun F hF =>
    ⟨neg_mem (hτ F hF).1, fun m hm l hl => neg_eq_zero.2 ((hτ F hF).2 m hm l hl)⟩
  have hZΩ : ∀ F ∈ timeFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = (-τ) (Ω F) - Ω ((-τ) F) := fun F hF =>
    (hΩ F hF).trans ((neg_sub_neg _ _).symm.trans (congrArg (-τ (Ω F) - ·) (map_neg Ω _).symm))
  obtain ⟨ξ, hξ, hξdeg, e⟩ :=
    exists_sub_extendToResidual_eq_masterOperator hn P.isClopen_aPart hZ₀ hZ hZΩ h₁ hψ hχ hdeg h
  refine ⟨ε, pathExponential (-τ), ξ, hε, isBoundaryConjugation_pathExponential V gf'.propagator
    P.boundaryOrientation hZ₀ (fun F hF => (hZ F hF).1) (fun m F hF => (hZ F hF).2 m) hZΩ h₀ h₁,
      Set.mem_univ _, hξ.1, hξ.2, hξdeg, ?_⟩
  have hε₂ : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  rw [smul_smul, hε₂, one_smul]
  exact e

end QuantisationTheory.BVBFV
