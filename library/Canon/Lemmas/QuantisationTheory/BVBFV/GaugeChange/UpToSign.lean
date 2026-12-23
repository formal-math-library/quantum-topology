/-
Equivalence up to a sign from a family in the time.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeAssembly
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# Equivalence up to a sign from a family

A constant series starting with one, such as a framing factor or the exponential of a constant
part of a velocity, goes into the conjugation of the boundary operator.  So the ends of a family
of states with velocity `(τ ⊗ 1 + c) ψ + M ξ` are equivalent up to a sign.

## Main results

* `QuantisationTheory.BVBFV.areEquivalentUpToSign_of_unit`
* `QuantisationTheory.BVBFV.exists_constantCoeff_one_of_family`
-/

open scoped Manifold ContDiff Polynomial
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P} {ι : Type} [Fintype ι]
  {V : Interaction n P.M ι} {c : ResidualBases gf}
  {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}

/-- **A constant starting with one goes into the conjugation**, if its inverse times the value of
the conjugation on the constant one is among the scalars allowed. -/
theorem areEquivalentUpToSign_of_unit
    {u : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation c.gaugeData gf'.propagator V P.boundaryOrientation u)
    {z : StateRing} (hz : PowerSeries.constantCoeff z = 1)
    {ξ : List (c.gaugeData.variables ι).Point → StateRing}
    (hξ : ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (hξw : IsWordSymmetric c.gaugeData ξ) (hξd : HasDegree (-1) ξ)
    (h : z • Ψ' - extendToResidual c.gaugeData gf'.propagator u Ψ =
      masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation ξ)
    {S : Set StateRing} (hS : ∀ a, a * z = 1 → a * u one [] ∈ S) :
    AreEquivalentUpToSign c gf' V S Ψ Ψ' := by
  obtain ⟨w, rfl⟩ : IsUnit z := PowerSeries.isUnit_iff_constantCoeff.2 (hz ▸ isUnit_one)
  set a : StateRing := ↑w⁻¹
  have ha : PowerSeries.constantCoeff a = 1 := by
    have := congrArg PowerSeries.constantCoeff w.inv_mul
    rwa [map_mul, hz, mul_one, map_one] at this
  refine ⟨1, fun F => a • u F, a • ξ, Or.inl rfl, fun F hF hFw => ?_, hS a w.inv_mul,
    Submodule.smul_mem _ a hξ, ?_, fun l hl => (congrArg (a * ·) (hξd l hl)).trans (mul_zero a), ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hu F hF hFw
    refine ⟨Submodule.smul_mem _ a h₁, fun pre post inA v₁ v₂ x y q α =>
        (congrArg (a * ·) (h₂ pre post inA v₁ v₂ x y q α)).trans (mul_left_comm a _ _),
      fun F' hF' hF'w => ?_, fun b => ?_,
      fun m hm l hl => (congrArg (a * ·) (h₅ m hm l hl)).trans (mul_zero a), fun l => ?_, ?_⟩
    · show a • u (F + F') = _
      rw [h₃ F' hF' hF'w, smul_add]
    · funext l
      show a * u (b • F) l = b * (a * u F l)
      rw [h₄ b]
      exact mul_left_comm a b _
    · show PowerSeries.coeff 0 (a * u F l) = _
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, ha, one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h₆ l]
    · show a • u _ = boundaryOperator V _ _ (a • u F)
      rw [StateScaling.boundaryOperator_smul, h₇]
  · intro pre post inA v₁ v₂ x y q α
    exact (congrArg (a * ·) (hξw pre post inA v₁ v₂ x y q α)).trans (mul_left_comm a _ _)
  · rw [StateScaling.masterOperator_smul, ← h, smul_sub, smul_smul, Units.inv_mul]
    exact congrArg₂ (· - ·) rfl (funext fun l => mul_left_comm _ a _)

section Family

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {G : GaugeData n M N}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {oN : Manifold.Orientation (𝓡 n) N}
  {Z : (List ((G.boundaryData η).variables ι).Point →
      PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
    (List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The ends of a family differ by a constant starting with one, the path ordered exponential of
`Z` and an exact term.** -/
theorem exists_constantCoeff_one_of_family {V : Interaction n M ι}
    (hZ : ∀ F l, PowerSeries.constantCoeff (Z F l) = 0)
    (hext : ∀ F ∈ timeFunctionals ι G, extendTime η Z F ∈ timeFunctionals ι G)
    (hextdeg : ∀ F ∈ timeFunctionals ι G, HasDegree (-1) F →
      HasDegree (-1) (extendTime η Z F))
    {k : PowerSeries (LaurentPolynomial ℂ)[X]} (hk : PowerSeries.constantCoeff k = 0)
    {M' : (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
    (hM : ∀ F ∈ timeFunctionals ι G, timeDeriv ∘ M' F - M' (timeDeriv ∘ F) =
      extendTime η Z (M' F) - M' (extendTime η Z F))
    (hM₁ : ∀ F ∈ timeFunctionals ι G,
      evalTime 1 ∘ M' F = masterOperator V { G with eta := η } oN (evalTime 1 ∘ F))
    {ψ ξ : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hξ : ξ ∈ timeFunctionals ι G) (hξdeg : HasDegree (-1) ξ)
    (hψ : timeDeriv ∘ ψ = extendTime η Z ψ + k • ψ + M' ξ)
    {Ψ Ψ' : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing)
    (hψ₀ : evalTime 0 ∘ ψ = Ψ) (hψ₁ : evalTime 1 ∘ ψ = Ψ') :
    ∃ z : StateRing, PowerSeries.constantCoeff z = 1 ∧
      ∃ ζ ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G ζ ∧ HasDegree (-1) ζ ∧
        z • Ψ' - extendToResidual G η (pathExponential Z) Ψ =
          masterOperator V { G with eta := η } oN ζ := by
  set S := timeFunctionals ι G ⊓
    degreeSubmodule (G.variables ι) (PowerSeries (LaurentPolynomial ℂ)[X]) (-1)
  set Zk : (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
    extendTime η Z + k • LinearMap.id
  have hZ' : ∀ F l, PowerSeries.constantCoeff (extendTime η Z F l) = 0 := fun F l => by
    simp [extendTime, hZ]
  have hZk : ∀ F l, PowerSeries.constantCoeff (Zk F l) = 0 := fun F l => by
    simp [Zk, hZ', hk]
  have hP := isPathInvariant_timeFunctionals_inf hext hextdeg
  have hPk : IsPathInvariant Zk S :=
    ⟨fun F hF => add_mem (hP.map_mem F hF) (S.smul_mem k hF), hP.integral_mem, hP.closed⟩
  have hMk : ∀ F ∈ S, timeDeriv ∘ M' F - M' (timeDeriv ∘ F) = Zk (M' F) - M' (Zk F) :=
    fun F hF => by
      simp only [Zk, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_smul]
      rw [hM F hF.1]
      abel
  obtain ⟨ν, hν, he⟩ := exists_evalTime_one_eq hZk hPk hMk (ξ := ξ) ⟨hξ, hξdeg⟩
    (hψ.trans (by simp [Zk]))
  rw [hψ₁, hψ₀, pathExponential_add_const hZ' hk] at he
  obtain ⟨w, hw⟩ := isUnit_timeExp (A := LaurentPolynomial ℂ) hk
  have hw1 : PowerSeries.constantCoeff (timeExp k) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, timeExp,
      coeff_zero_pathExponential (constantCoeff_const_smul hk)]
    simp
  have hw1' : PowerSeries.constantCoeff ((w⁻¹ : StateRingˣ) : StateRing) = 1 := by
    have := congrArg PowerSeries.constantCoeff w.inv_mul
    rwa [map_mul, hw, hw1, mul_one, map_one] at this
  have hu : pathExponential (extendTime η Z) Ψ =
      extendToResidual G η (pathExponential Z) Ψ := funext fun l => by
    refine pathExponential_extend (Z := Z) hZ (s := boundarySortingSign η)
      (p := fun l => l.filterMap (boundaryPart? G η)) (τ := withResidualTail η)
      (fun F l => rfl) (fun l b => boundarySortingSign_withResidualTail η l b)
      (fun l b => filterMap_withResidualTail η l b)
      (fun l b => withResidualTail_withResidualTail η l b) (fun l => ?_) l
    rw [apply_eq_sortingSign_mul_filter hΨ (fun x => (boundaryPart? G η x).isSome) l,
      withResidualTail, map_boundaryInclusion_filterMap]
    simp [boundarySortingSign]
  set a : StateRing := ↑w⁻¹
  have hmem := S.smul_mem (constTime a) hν
  refine ⟨a, hw1', evalTime 1 ∘ (constTime a • ν), (evalTime_mem hmem.1 1).1,
    (evalTime_mem hmem.1 1).2, fun l hl => by simp [hν.2 l hl], ?_⟩
  rw [← hM₁ _ hmem.1, map_smul, he, hu]
  funext l
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply, map_mul,
    evalTime_constTime, ← hw, a]
  rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul]
  ring

end Family

end QuantisationTheory.BVBFV

end
