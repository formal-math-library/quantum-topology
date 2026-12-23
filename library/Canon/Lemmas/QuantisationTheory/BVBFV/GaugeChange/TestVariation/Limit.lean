/-
The variation along the derivative of a form on a space with test coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.VariationCollapse
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.Products
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualSquareKernel

/-!
# The variation along `d λ` with test coordinates

For a form `λ` of one degree less with the conditions on the parts, the variation along `d λ` of
the state with test coordinates is the collapse with `λ` on an edge, a field of boundary variables
that does not see the test coordinates, plus the faces of clusters of bulk vertices with the mark,
plus an exact term whose primitive anticommutes with the Laplacian and the differential.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_testsVariation_of_isProductLimit`
* `QuantisationTheory.BVBFV.exists_primitive_testsVariation_sub_collapse`
-/

open Filter Set
open scoped Manifold ContDiff Topology
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} (inA : T → Bool) (hp : ∀ t, p t ≤ n)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)
  {ι : Type} [Fintype ι] {V : Interaction n P.M ι}

/-- **A limit of exact variations with test coordinates is exact**, in the window. -/
theorem exists_primitive_testsVariation_of_tendsto (hn : n ≠ 0)
    {ν : ℕ → P.PairForm n}
    {y : List ((withTests W inA hp β).variables ι).Point → ℕ → LaurentPolynomial ℂ}
    (hlim : ∀ l K e, Tendsto (fun N => (edgeVariation V (withTests W inA hp β) (ν N) K l).coeff e)
      atTop (𝓝 ((y l K).coeff e)))
    (hexact : ∀ N, ∃ ξ : List ((withTests W inA hp β).variables ι).Point → StateRing,
      ξ ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing ∧
        IsWordSymmetric (withTests W inA hp β) ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (liveWindow W inA hp β V) ξ ∧
        ∀ l K e, seriesCoefficient K e
            (masterOperator V (withTests W inA hp β) P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (testsDifferential W inA hp β ι) ξ l) =
          (edgeVariation V (withTests W inA hp β) (ν N) K l).coeff e) :
    ∃ ξ : List ((withTests W inA hp β).variables ι).Point → StateRing,
      ξ ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing ∧
        IsWordSymmetric (withTests W inA hp β) ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (liveWindow W inA hp β V) ξ ∧
        ∀ l K e, seriesCoefficient K e
            (masterOperator V (withTests W inA hp β) P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (testsDifferential W inA hp β ι) ξ l) = (y l K).coeff e := by
  choose ξ h₁ h₂ h₃ h₄ h₅ using hexact
  obtain ⟨ζ, g₁, g₂, g₃, g₄, g₅⟩ := exists_primitive_of_tendsto V (withTests W inA hp β)
    P.boundaryOrientation hn
    (R := fun l F => constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      derivation (testsDifferential W inA hp β ι) F l)
    (fun l => (isFiniteLinear_derivation _ l).constMul _) (liveWindow W inA hp β V) (f := atTop)
    (ξ := ξ) (fun N => ⟨h₁ N, h₂ N, h₃ N, h₄ N⟩)
    (y := fun l => PowerSeries.mk (y l)) fun l K e => by
      rw [seriesCoefficient, PowerSeries.coeff_mk]
      exact (hlim l K e).congr fun N => (h₅ N l K e).symm
  exact ⟨ζ, g₁, g₂, g₃, g₄, fun l K e => by rw [g₅ l, seriesCoefficient, PowerSeries.coeff_mk]⟩

section Edge

variable {m : ℕ} {P : PolarisedManifold (m + 1)} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} (inA : T → Bool) (hp : ∀ t, p t ≤ m + 1)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction (m + 1) P.M ι} {lam : P.PairForm m}
  {A : Type} [Fintype A] {e : A → P.M → ℝ}

/-- **The variation along a limit of differentials of products is exact with test coordinates**,
in the window. -/
theorem exists_primitive_testsVariation_of_isProductLimit (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0)
    {μ : P.PairForm (m + 1)} (hμ : IsSmoothOnTwoPoints P μ) (hlimit : IsProductLimit μ) :
    ∃ ξ : List ((withTests W inA hp β).variables ι).Point → StateRing,
      ξ ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing ∧
        IsWordSymmetric (withTests W inA hp β) ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (liveWindow W inA hp β V) ξ ∧
        ∀ l K c, seriesCoefficient K c
            (masterOperator V (withTests W inA hp β) P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
              derivation (testsDifferential W inA hp β ι) ξ l) =
          (edgeVariation V (withTests W inA hp β) μ K l).coeff c := by
  have hG : IsStokesGaugeData P (withTests W inA hp β) := isStokesGaugeData_withTests W hβ
  obtain ⟨J, _, θ, hθ, happ⟩ := hlimit
  choose S hS pa pb hpq a b c ha hb ha0 hb0 hc hcb heq using fun M : ℕ =>
    happ ((M : ℝ) + 1)⁻¹ (by positivity)
  have hε : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact exists_primitive_testsVariation_of_tendsto W inA hp β (Nat.succ_ne_zero m)
    (y := fun l K => edgeVariation V (withTests W inA hp β) μ K l)
    (fun l K c' => tendsto_edgeVariation rfl hG.smooth_eta hG.smooth_chi hG.smooth_chiDual
      hμ hθ heq hc hcb hε K c' l)
    fun M => exists_primitive_testsVariation_pair W inA hp β (hpq M) (Nat.succ_ne_zero m) hcme
      hV hhidden hβ hβ0 (ha M) (hb M) (ha0 M) (hb0 M)

/-- **The variation along `d λ` with test coordinates is the collapse on the state and the faces
inside, up to an exact term**, to any order `N` of the vertex variable; the primitive of the exact
term anticommutes with the Laplacian and the differential. -/
theorem exists_primitive_testsVariation_sub_collapse
    (he : ∀ a, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞ (e a))
    (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x') (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V W.gaugeData)
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0) :
    ∃ ξ : List ((withTests W inA hp β).variables ι).Point → StateRing,
      ξ ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing ∧
        IsWordSymmetric (withTests W inA hp β) ξ ∧ HasDegree (-1) ξ ∧
        (∀ l, residualLaplacian (withTests W inA hp β)
            (derivation (testsDifferential W inA hp β ι) ξ) l =
          -derivation (testsDifferential W inA hp β ι)
            (residualLaplacian (withTests W inA hp β) ξ) l) ∧
        ∀ N, ∀ K ≤ N, ∀ l c,
          (edgeVariation V (withTests W inA hp β)
              (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) K l).coeff c =
            seriesCoefficient K c (collapseField (liftKernel (withTests W inA hp β)
                (markedKernel V (boundaryFieldData W) lam P.boundaryOrientation N))
              (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation) l) +
            (markedInteriorSum V (withTests W inA hp β) lam K l).coeff c +
            seriesCoefficient K c
              (masterOperator V (withTests W inA hp β) P.boundaryOrientation ξ l +
              constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
                derivation (testsDifferential W inA hp β ι) ξ l) := by
  set G := withTests W inA hp β
  have hG : IsStokesGaugeData P G := isStokesGaugeData_withTests W hβ
  obtain ⟨ξ, h₁, h₂, h₃, h₄, h₅⟩ := exists_primitive_testsVariation_of_tendsto W inA hp β
    (Nat.succ_ne_zero m)
    (y := fun l K => edgeVariation V G
        (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) K l -
      markedFaceSum V G lam K l)
    (fun l K c => by
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      exact tendsto_edgeVariation_cutoff he hinj hlam hG K c l)
    fun N => exists_primitive_testsVariation_of_isProductLimit W inA hp β hcme hV hhidden hβ hβ0
      (isSmoothOnTwoPoints_of_isSmoothForm
        (isSmoothForm_cutoffForm e he ((N : ℝ) + 1)⁻¹ hlam).extDeriv)
      (isProductLimit_extDeriv_of_parts (isSmoothForm_cutoffForm e he _ hlam)
        (hparts.fun_smul (pairCutoff e _)))
  refine ⟨ξ, h₁, h₂, h₃, residualLaplacian_derivation_of_hasWindow W h₁ h₄, fun N K hKN l c => ?_⟩
  rw [h₅ l K c, markedFaceSum_eq_collapse hlam rfl hG (isBoundaryAdapted_withTests W hβ hβ0) hKN,
    collapseField_markedKernel_eq_lift, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have key : ∀ x u v : ℂ, x = u + v + (x - (u + v)) := fun x u v => by ring
  exact key _ _ _

end Edge

end QuantisationTheory.BVBFV
