/-
The velocity of states with test coordinates and the symmetry of the collapse with a mark.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.TimeDerivative
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.KernelDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.Limit
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.ShiftedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Lifted
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFormalPreservation
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricKernel

/-!
# The collapse with a mark keeps the symmetric functionals

When the faces inside with the mark are a series times the state, the velocity along `dλ` of a
state with test coordinates is `τ ψ + c ψ` up to an exact term, with `τ` the collapse with `λ` on
an edge.  The velocity and the exact term are symmetric in the letters, so `τ` is so on these
states, which separate: its values keep the symmetric functionals.

## Main results

* `QuantisationTheory.BVBFV.exists_testsVelocity`: **the velocity.**
* `QuantisationTheory.BVBFV.isSymmetricFunctional_markedKernel`: **the symmetry.**
-/

open Set
open scoped Manifold ContDiff
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Coefficients

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {lam : P.PairForm q} {oN : Manifold.Orientation (𝓡 n) P.N}

/-- A collapse with a mark has between one and `K` bulk vertices. -/
theorem coeff_markedKernel_eq_zero {K : ℕ} {S : List (G.variables ι).Point}
    {c : StateRing × List (G.variables ι).Point} (hc : c ∈ markedKernel V G lam oN K S) {j : ℕ}
    (hj : j = 0 ∨ K < j) : PowerSeries.coeff j c.1 = 0 := by
  simp only [markedKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with h
  · simp only [List.mem_flatMap, markedEntry, List.mem_map, collapsedEntry] at hc
    obtain ⟨k', hk, τ, -, Q, -, g, -, d, hd, rfl⟩ := hc
    have hk' : j ≠ k' + 1 := by have := List.mem_range.1 hk; omega
    obtain ⟨x, hx⟩ : ∃ x, markedScalar V G inA τ S Q * d.1 = PowerSeries.C x := by
      obtain ⟨a, ha⟩ : ∃ a, markedScalar V G inA τ S Q = PowerSeries.C a := ⟨_, rfl⟩
      rw [ha]
      split_ifs at hd
      · exact ⟨a, by rw [List.mem_singleton.1 hd, mul_one]⟩
      · simp at hd
      · exact ⟨a * _, by rw [List.mem_singleton.1 hd, constantCoefficient, map_mul]⟩
      · simp at hd
    dsimp only
    rw [hx, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
    split_ifs
    · omega
    all_goals rfl
  · simp at hc

end Coefficients

/-- The derivative of symmetric functionals is symmetric. -/
theorem isSymmetricFunctional_of_hasCoefficientDerivAt {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {ι : Type}
    {G : GaugeData n M N}
    {f : ℝ → List (G.variables ι).Point → StateRing} {f' : List (G.variables ι).Point → StateRing}
    {t : ℝ} (hf : ∀ s, IsSymmetricFunctional (f s))
    (h : ∀ l, HasCoefficientDerivAt (fun s => f s l) (f' l) t) : IsSymmetricFunctional f' :=
  ⟨mem_formalFunctionals_of_hasCoefficientDerivAt (fun s => (hf s).1) h,
    fun pre post inA u v a b q α => (h _).unique <| by
      simp only [fun s => (hf s).2 pre post inA u v a b q α]
      exact (h _).constMul _⟩

/-- A state of another propagator is a symmetric functional of the variables. -/
theorem isSymmetricFunctional_feynmanState_withForms {n : ℕ} {P : PolarisedManifold n}
    {G : GaugeData n P.M P.N} {ι : Type} (V : Interaction n P.M ι) (η : P.PairForm n)
    (h : IsStokesGaugeData P (G.withForms η G.chi G.chiDual)) :
    IsSymmetricFunctional (G := G) fun l => feynmanState V (G.withForms η G.chi G.chiDual)
      P.orientation P.boundaryOrientation l :=
  ⟨feynmanState_mem_formalFunctionals (G := G.withForms η G.chi G.chiDual) h.deg_le
      (h.feynmanStateConverges V),
    isWordSymmetric_feynmanState V (G.withForms η G.chi G.chiDual) h.deg_le P.orientation
      P.boundaryOrientation⟩

/-- To each order the exact term of a symmetric functional is symmetric when the boundary operator
keeps the symmetric functionals. -/
theorem exists_symmetric_exactTerm {n : ℕ} (hn : n ≠ 0) {P : PolarisedManifold n}
    {G : GaugeData n P.M P.N} (hA : IsClopen G.aPart) {ι : Type} [Fintype ι]
    {V : Interaction n P.M ι} (oN : Manifold.Orientation (𝓡 n) P.N) (K : ℕ)
    (hκ : ∀ g : List ((G.boundaryData G.eta).variables ι).Point → StateRing,
      IsSymmetricFunctional g → IsSymmetricFunctional fun U =>
        listKernelValue (operatorKernel V (G.boundaryData G.eta) oN K U) g)
    {L : GradedMap (G.variables ι) (G.variables ι) (-1)} (hL : IsResidualField L)
    {ξ : List (G.variables ι).Point → StateRing} (hξ : IsSymmetricFunctional ξ) :
    ∃ E : List (G.variables ι).Point → StateRing, IsSymmetricFunctional E ∧
      ∀ l, AgreeUpTo K (masterOperator V G oN ξ l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation L ξ l) (E l) := by
  set a := constantCoefficient 1 2
  set b := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set κ := operatorKernel V (G.boundaryData G.eta) oN K
  refine ⟨a • residualLaplacian G ξ +
      (b • derivation (boundaryMap G hA) ξ + collapseField (liftKernel G κ) ξ) +
      b • derivation L ξ,
    ((hξ.residualLaplacian.smul _).add
      (((isSymmetricFunctional_derivation_boundaryMap hA hξ).smul _).add
        (isSymmetricFunctional_collapseField (fun f hf => isSymmetricFunctional_liftKernel hκ hf)
          hξ))).add
      ((isSymmetricFunctional_derivation_residual hL hξ).smul _), fun l i hi => ?_⟩
  have hop : collapseField (operatorKernel V G oN K) ξ l = collapseField (liftKernel G κ) ξ l := by
    refine splitSum_congr fun S U _ => ?_
    by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
    · rw [operatorKernel_eq_nil_of_mem V G oN K hS, liftKernel_eq_nil_of_mem _ hS]
    obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
    rw [listKernelValue_operatorKernel_inclusion, listKernelValue_liftKernel]
  have hΩ := agreeUpTo_boundaryOperator G hA V hn oN K ξ l i hi
  simp only [masterOperator, Pi.add_apply, map_add] at hΩ ⊢
  rw [← hop]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination hΩ

/-- If the velocity of a symmetric state is `τ ψ + c ψ` up to a symmetric term and is symmetric,
then so is `τ ψ` behind any variables. -/
theorem exists_symmetric_collapse {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}
    {ι : Type}
    {τ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    {ψ ψ' E : List (G.variables ι).Point → StateRing} (hψ : IsSymmetricFunctional ψ)
    (hψ' : IsSymmetricFunctional ψ') (hE : IsSymmetricFunctional E) (c : StateRing) (K : ℕ)
    (h : ∀ i ≤ K, ∀ l, PowerSeries.coeff i (ψ' l) =
      PowerSeries.coeff i (collapseField (liftKernel G τ) ψ l + c * ψ l + E l))
    {L : List (G.variables ι).Point} (hL : ∀ x ∈ L, CompositeIndex.block? x.1 = none) :
    ∃ F : List ((G.boundaryData G.eta).variables ι).Point → StateRing, IsSymmetricFunctional F ∧
      ∀ U, AgreeUpTo K
        (collapseField τ (fun m => ψ (m.map (boundaryInclusion G G.eta) ++ L)) U) (F U) := by
  set F₀ : List (G.variables ι).Point → StateRing := ψ' + (-c) • ψ + (-1 : StateRing) • E
  have hF₀ : IsSymmetricFunctional F₀ := (hψ'.add (hψ.smul _)).add (hE.smul _)
  refine ⟨fun U => F₀ (U.map (boundaryInclusion G G.eta) ++ L),
    ⟨mem_formalFunctionals_inclusion_append G hF₀.1 L,
      isWordSymmetric_inclusion_append G hF₀.2 L⟩, fun U i hi => ?_⟩
  have h' := h i hi (U.map (boundaryInclusion G G.eta) ++ L)
  rw [collapseField_liftKernel_append (G := G) τ ψ U hL] at h'
  simp only [map_add] at h'
  simp only [F₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, map_add, map_neg]
  linear_combination -h'

variable {m : ℕ} {P : PolarisedManifold (m + 1)} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ m + 1}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  {ι : Type} {V : Interaction (m + 1) P.M ι} {lam : P.PairForm m}

/-- The space along `dλ` with test coordinates is the data with the shifted propagator. -/
theorem withTests_primitiveShift (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam) (t : ℝ) :
    withTests (primitiveShift W hlam hparts t) inA hp β = (withTests W inA hp β).withForms
      ((withTests W inA hp β).eta +
        t • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam)
      (withTests W inA hp β).chi (withTests W inA hp β).chiDual := by
  unfold withTests GaugeData.withForms
  congr 1 <;> funext r <;> rcases r with r | r <;> rfl

/-- With test coordinates the data along `dλ` have what Stokes' theorem uses. -/
theorem isStokesGaugeData_withTests_shift (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam)
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t)) (t : ℝ) :
    IsStokesGaugeData P ((withTests W inA hp β).withForms
      ((withTests W inA hp β).eta +
        t • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam)
      (withTests W inA hp β).chi (withTests W inA hp β).chiDual) := by
  have h := isStokesGaugeData_withTests (primitiveShift W hlam hparts t) (inA := inA) (hp := hp) hβ
  rwa [withTests_primitiveShift] at h

/-- The velocity along `dλ` of the state with test coordinates. -/
theorem hasCoefficientDerivAt_testsState (hlam : IsSmoothOnTwoPoints P lam)
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t))
    (l : List ((withTests W inA hp β).variables ι).Point) :
    HasCoefficientDerivAt (fun s : ℝ => feynmanState V ((withTests W inA hp β).withForms
          ((withTests W inA hp β).eta +
            s • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam)
          (withTests W inA hp β).chi (withTests W inA hp β).chiDual)
        P.orientation P.boundaryOrientation l)
      (PowerSeries.mk fun K => edgeVariation V (withTests W inA hp β)
        (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) K l) 0 := by
  intro j e
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  have hμ : IsSmoothOnTwoPoints P
      (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) :=
    isSmoothOnTwoPointsIn_univ_iff.1
      ((isSmoothOnTwoPointsIn_univ_iff.2 hlam).extDeriv isOpen_univ)
  have h := hasDerivAt_edgeVariation (V := V) (G := withTests W inA hp β) hG.incl_eq hG.smooth_eta
    hG.smooth_chi hG.smooth_chiDual hμ j e l
  refine h.congr_deriv ?_
  rw [seriesCoefficient, PowerSeries.coeff_mk]

/-- The velocity along `dλ` is formal and symmetric in the letters. -/
theorem isSymmetricFunctional_testsVelocity (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam)
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t)) :
    IsSymmetricFunctional fun l : List ((withTests W inA hp β).variables ι).Point =>
      (PowerSeries.mk fun K => edgeVariation V (withTests W inA hp β)
        (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) K l) := by
  refine isSymmetricFunctional_of_hasCoefficientDerivAt (G := withTests W inA hp β)
    (fun s : ℝ => ?_) (fun l => hasCoefficientDerivAt_testsState W hlam hβ l)
  exact isSymmetricFunctional_feynmanState_withForms V _
    (isStokesGaugeData_withTests_shift W hlam hparts hβ s)

variable [Fintype ι] [DecidableEq ι] {A : Type} [Fintype A] {e : A → P.M → ℝ}
  (he : ∀ a, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞ (e a))
  (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x') (hlam : IsSmoothOnTwoPoints P lam)
  (hparts : VanishesOnParts P univ lam) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData)
  (hint : ∀ (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool) (hd : ∀ t, d t ≤ m + 1)
    (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (d t)]→L[ℝ] ℝ),
    (∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t)) →
    (∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0) →
    ∃ c : StateRing, ∀ K l, markedInteriorSum V (withTests W inA hd β) lam K l =
      PowerSeries.coeff K (c * feynmanState V (withTests W inA hd β) P.orientation
        P.boundaryOrientation l))

include he hinj hlam hparts hcme hV hhidden hint

/-- **The velocity of a state with test coordinates**: the collapse with a mark, a multiple of the
state and an exact term with primitive anticommuting with the Laplacian and the differential. -/
theorem exists_testsVelocity (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0) :
    ∃ (c : StateRing) (ξ : List ((withTests W inA hp β).variables ι).Point → StateRing),
      IsSymmetricFunctional ξ ∧
      (∀ l, residualLaplacian (withTests W inA hp β)
          (derivation (testsDifferential W inA hp β ι) ξ) l =
        -derivation (testsDifferential W inA hp β ι)
          (residualLaplacian (withTests W inA hp β) ξ) l) ∧
      ∀ K, ∀ j ≤ K, ∀ l, edgeVariation V (withTests W inA hp β)
          (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) j l =
        PowerSeries.coeff j (collapseField (liftKernel (withTests W inA hp β)
            (markedKernel V (boundaryFieldData W) lam P.boundaryOrientation K))
          (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation) l +
          c * feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation l +
          (masterOperator V (withTests W inA hp β) P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
              derivation (testsDifferential W inA hp β ι) ξ l)) := by
  obtain ⟨c, hc⟩ := hint T p inA hp β hβ hβ0
  obtain ⟨ξ, h₁, h₂, -, h₄, h₅⟩ := exists_primitive_testsVariation_sub_collapse W inA hp β he hinj
    hlam hparts hcme hV hhidden hβ hβ0
  refine ⟨c, ξ, ⟨h₁, h₂⟩, h₄, fun K j hj l => LaurentPolynomial.ext fun d => ?_⟩
  rw [h₅ K j hj l d, hc j l]
  simp only [seriesCoefficient, map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]

/-- **The values of the collapse with a mark keep the symmetric functionals.** -/
theorem isSymmetricFunctional_markedKernel (K : ℕ)
    {g : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hg : IsSymmetricFunctional g) :
    IsSymmetricFunctional fun U => listKernelValue
      (markedKernel V (boundaryFieldData W) lam P.boundaryOrientation K U) g := by
  refine isSymmetricFunctional_of_testsStates W (V := V)
    (isWordKernel_markedKernel V (boundaryFieldData W) lam P.boundaryOrientation K)
    (fun _ c hc _ hi => coeff_markedKernel_eq_zero (c := c) hc (.inr hi))
    (fun T _ d inA hd β hβ hβ0 L hL => ?_) hg
  obtain ⟨c, ξ, hξ, -, hvel⟩ := exists_testsVelocity W (T := T) (p := d) (inA := inA) (hp := hd)
    (β := β) he hinj hlam hparts hcme hV hhidden hint hβ hβ0
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hd) hβ
  obtain ⟨E, hE, hEξ⟩ := exists_symmetric_exactTerm (G := withTests W inA hd β) (V := V)
    (Nat.succ_ne_zero m) hG.isClopen_aPart P.boundaryOrientation K
    (fun g hg => isSymmetricFunctional_operatorKernel W (Nat.succ_ne_zero m) hcme hV hhidden K hg)
    (isResidualField_testsDifferential W inA hd β) hξ
  exact exists_symmetric_collapse (G := withTests W inA hd β)
    ⟨feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V),
      isWordSymmetric_feynmanState V _ hG.deg_le P.orientation P.boundaryOrientation⟩
    (isSymmetricFunctional_testsVelocity W hlam hparts hβ) hE c K (fun i hi l => by
      rw [PowerSeries.coeff_mk, hvel K i hi l, map_add, map_add _ _ (E l), hEξ l i hi]) hL

end QuantisationTheory.BVBFV
