/-
The derivative of the boundary operator along `dλ` as a commutator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.TimeKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.Symmetry
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.SegmentKernels

/-!
# `Ω' = [τ, Ω]` along the segment in the direction `dλ`

The states with test coordinates of the spaces on the segment are closed for their master
operators, so their velocities satisfy the differentiated master equation.  As these velocities are
`τ ψ + c ψ` up to exact terms, the derivative of the polynomial kernel of `Ω` is the commutator
with the collapse with a mark.

## Main results

* `QuantisationTheory.BVBFV.coeff_differentiated_master_withTests`
* `QuantisationTheory.BVBFV.coeff_commutatorValue_markedKernel_eq_zero`
* `QuantisationTheory.BVBFV.coeff_derivativeKernel_markedKernel_eq_commutator`
* `QuantisationTheory.BVBFV.coeff_timeKernel_eq_commutator`: **the equation at natural times.**
-/

open Set
open scoped Manifold ContDiff Polynomial
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Eta

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {G : GaugeData n P.M P.N}

-- The matches on the variables take the data as parameters; they agree only when unfolded.
set_option smartUnfolding false in
/-- Sharing out the differential of a field does not see the propagator. -/
theorem carriesDifferentialSum_withForms (η : P.PairForm n) {l : List (G.variables ι).Point}
    {a : Fin l.length} {zs : List (G.variables ι).Point} (h : CarriesDifferentialSum a zs) :
    CarriesDifferentialSum (G := G.withForms η G.chi G.chiDual) a zs :=
  h

variable [Fintype ι]

/-- The differentiated master equation at a time where the family is the data. -/
theorem coeff_differentiated_master_of_eq (hn : n ≠ 0) (V : Interaction n P.M ι)
    (hA : IsClopen G.aPart) (oN : Manifold.Orientation (𝓡 n) P.N) {K D : ℕ}
    (η : ℝ → P.PairForm n)
    {κ : ℕ → List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    (hκnil : ∀ S i, D ≤ i → κ i S = [])
    (hκpoly : ∀ (s : ℝ) (S : List ((G.boundaryData G.eta).variables ι).Point),
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
        listKernelValue (operatorKernel V (G.boundaryData (η s)) oN K S) g =
          ∑ i ∈ Finset.range D, s ^ i • listKernelValue (κ i S) g)
    {t : ℝ} (ht : η t = G.eta) {f : ℝ → List (G.variables ι).Point → StateRing}
    {ψ f' : List (G.variables ι).Point → StateRing} (hψ : f t = ψ)
    (hf : ∀ s, f s ∈ formalFunctionals (G.variables ι) StateRing)
    (hderiv : ∀ l, HasCoefficientDerivAt (fun s => f s l) (f' l) t)
    (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    (hmaster : ∀ s l, ∀ j ≤ K, PowerSeries.coeff j
      (masterOperator V { G with eta := η s } oN (f s) l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation L (f s) l) = 0)
    (l : List (G.variables ι).Point) {j : ℕ} (hj : j ≤ K) :
    PowerSeries.coeff j (collapseField (liftKernel G (derivativeKernel κ t fun _ => D)) ψ l +
      (masterOperator V G oN f' l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation L f' l)) = 0 := by
  have h := coeff_differentiated_master (G := G) V hA oN K (m := fun _ => D)
    (fun S => ⟨hκnil S, fun g hg s => hκpoly s S g hg⟩) hf hderiv hn L hmaster l hj
  obtain ⟨incl, aPart, Res, deg, chi, chiDual, eta⟩ := G
  subst ht hψ
  exact h

end Eta

variable {m : ℕ} {P : PolarisedManifold (m + 1)} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ m + 1}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction (m + 1) P.M ι} {lam : P.PairForm m}
  (hlam : IsSmoothOnTwoPoints P lam) (hparts : VanishesOnParts P univ lam)
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : ∀ s : ℝ, HiddenFacesVanish V (primitiveShift W hlam hparts s).gaugeData)

include hcme hV hhidden in
/-- **The master equation with test coordinates along the segment.** -/
theorem coeff_master_withTests_shift (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0)
    (s : ℝ) (K : ℕ) (l : List ((withTests W inA hp β).variables ι).Point) :
    PowerSeries.coeff K (masterOperator V
        { withTests W inA hp β with
          eta := (withTests W inA hp β).eta +
            s • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam }
        P.boundaryOrientation
        (feynmanState V ((withTests W inA hp β).withForms
          ((withTests W inA hp β).eta +
            s • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam)
          (withTests W inA hp β).chi (withTests W inA hp β).chiDual)
          P.orientation P.boundaryOrientation) l +
      constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
        derivation (testsDifferential W inA hp β ι)
          (feynmanState V ((withTests W inA hp β).withForms
            ((withTests W inA hp β).eta +
              s • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam)
            (withTests W inA hp β).chi (withTests W inA hp β).chiDual)
            P.orientation P.boundaryOrientation) l) = 0 := by
  have hB := isBoundaryAdapted_withTests (primitiveShift W hlam hparts s)
    (inA := inA) (hp := hp) hβ hβ0
  rw [withTests_primitiveShift] at hB
  have hh := (hiddenFacesVanish_withTests_iff (inA := inA) (hp := hp) (β := β)
    (primitiveShift W hlam hparts s) V).mpr (hhidden s)
  rw [withTests_primitiveShift] at hh
  exact coeff_masterOperator_add_derivation_eq_zero
    (isStokesGaugeData_withTests_shift W hlam hparts hβ s) hB hcme hV hh
    (testsDifferential W inA hp β ι) (fun l a => carriesDifferentialSum_withForms
      (G := withTests W inA hp β) _ (carriesDifferentialSum_testsDifferential W hβ l a)) K l

variable {A : Type} [Fintype A] {e : A → P.M → ℝ}
  (he : ∀ a, ContMDiff (𝓡∂ (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞ (e a))
  (hinj : ∀ x x', (∀ a, e a x = e a x') → x = x')
  (hint : ∀ (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool) (hd : ∀ t, d t ≤ m + 1)
    (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (d t)]→L[ℝ] ℝ),
    (∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t)) →
    (∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0) →
    ∃ c : StateRing, ∀ K l, markedInteriorSum V (withTests W inA hd β) lam K l =
      PowerSeries.coeff K (c * feynmanState V (withTests W inA hd β) P.orientation
        P.boundaryOrientation l))
  {K : ℕ} {D : ℕ} {t : ℝ}
  {κ : ℕ → List ((boundaryFieldData W).variables ι).Point →
    List (StateRing × List ((boundaryFieldData W).variables ι).Point)}
  (hκw : ∀ i, IsWordKernel (boundaryFieldData W) (κ i)) (hκnil : ∀ S i, D ≤ i → κ i S = [])
  (hκpoly : ∀ (s : ℝ) (S : List ((boundaryFieldData W).variables ι).Point),
    ∀ g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing,
      listKernelValue (operatorKernel V (W.gaugeData.boundaryData (W.propagator +
          (s - t) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam))
          P.boundaryOrientation K S) g =
        ∑ i ∈ Finset.range D, s ^ i • listKernelValue (κ i S) g)

include hcme hV hhidden hκnil hκpoly in
/-- **The differentiated master equation with test coordinates.** -/
theorem coeff_differentiated_master_withTests
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0)
    (l : List ((withTests W inA hp β).variables ι).Point) {j : ℕ} (hj : j ≤ K) :
    PowerSeries.coeff j (collapseField
        (liftKernel (withTests W inA hp β) (derivativeKernel κ t fun _ => D))
        (feynmanState V (withTests W inA hp β) P.orientation P.boundaryOrientation) l +
      (masterOperator V (withTests W inA hp β) P.boundaryOrientation
          (fun l => PowerSeries.mk fun k => edgeVariation V (withTests W inA hp β)
            (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) k l) l +
        constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
          derivation (testsDifferential W inA hp β ι)
            (fun l => PowerSeries.mk fun k => edgeVariation V (withTests W inA hp β)
              (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) k l) l)) = 0 := by
  let μ := Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam
  let G := withTests W inA hp β
  have hG := isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ
  have hderiv : ∀ l, HasCoefficientDerivAt (fun s : ℝ => feynmanState V
      (G.withForms (G.eta + (s - t) • μ) G.chi G.chiDual) P.orientation P.boundaryOrientation l)
      (PowerSeries.mk fun k => edgeVariation V G μ k l) t := fun l i d => by
    refine HasDerivAt.comp_sub_const
      (f := fun u : ℝ => seriesCoefficient i d (feynmanState V
        (G.withForms (G.eta + u • μ) G.chi G.chiDual) P.orientation P.boundaryOrientation l))
      t t ?_
    rw [sub_self]
    exact hasCoefficientDerivAt_testsState W hlam hβ l i d
  have h0 : G.eta + (t - t) • μ = G.eta := by rw [sub_self, zero_smul, add_zero]
  exact coeff_differentiated_master_of_eq (G := G) (Nat.succ_ne_zero m) V hG.isClopen_aPart
    P.boundaryOrientation (fun s => G.eta + (s - t) • μ) hκnil hκpoly h0
    (f := fun s => feynmanState V (G.withForms (G.eta + (s - t) • μ) G.chi G.chiDual)
      P.orientation P.boundaryOrientation)
    (ψ := feynmanState V G P.orientation P.boundaryOrientation) (by rw [h0])
    (fun s => (isSymmetricFunctional_feynmanState_withForms (G := G) V _
      (isStokesGaugeData_withTests_shift W hlam hparts hβ (s - t))).1)
    hderiv (testsDifferential W inA hp β ι)
    (fun s l' i _ => coeff_master_withTests_shift W hlam hparts hcme hV hhidden hβ hβ0 (s - t) i l')
    l hj

include he hinj hlam hparts hcme hV hhidden hint hκw hκnil hκpoly in
/-- **The kernel of `Ω' + Ω τ - τ Ω` vanishes** at a point of the segment. -/
theorem coeff_commutatorValue_markedKernel_eq_zero
    (U : List ((boundaryFieldData W).variables ι).Point)
    {g : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hg : g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing)
    (hw : IsWordSymmetric (boundaryFieldData W) g) {i : ℕ} (hi : i ≤ K) :
    PowerSeries.coeff i (commutatorValue (boundaryFieldData W) P.isClopen_aPart V
      P.boundaryOrientation K (derivativeKernel κ t fun _ => D)
      (markedKernel V (boundaryFieldData W) lam P.boundaryOrientation K) U g) = 0 := by
  have h0 : W.propagator +
      (0 : ℝ) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam = W.propagator := by
    rw [zero_smul, add_zero]
  have hh : HiddenFacesVanish V W.gaugeData := by
    have h : (primitiveShift W hlam hparts 0).gaugeData = W.gaugeData :=
      congrArg (fun η => ({ W.gaugeData with eta := η } : GaugeData (m + 1) P.M P.N)) h0
    exact h ▸ hhidden 0
  refine coeff_commutatorValue_eq_zero_of_velocity W (Nat.succ_ne_zero m)
    (isWordKernel_weightedKernel (fun i => hκw (i + 1)) _ _)
    (isWordKernel_markedKernel V (boundaryFieldData W) lam P.boundaryOrientation K)
    (fun g hg => isEvenKernel_markedKernel P.boundaryOrientation K rfl W.smooth_propagator hlam
      rfl hg) hcme hV hh (fun T _ d inA hd β hβ hβ0 => ?_) U hg hw hi
  intro G ψ b D'
  obtain ⟨c, ξ, hξ, hpair, hvel⟩ := exists_testsVelocity W (T := T) (p := d) (inA := inA)
    (hp := hd) (β := β) he hinj hlam hparts hcme hV hh hint hβ hβ0
  refine ⟨c, ξ, fun l => PowerSeries.mk fun k => edgeVariation V G
    (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) k l, hξ.1, hξ.2, hpair,
    fun l j hj => ?_, fun l j hj => ?_⟩
  · rw [PowerSeries.coeff_mk]
    exact hvel K j hj l
  · exact coeff_differentiated_master_withTests W hlam hparts hcme hV hhidden hκnil hκpoly hβ hβ0
      l hj

include he hinj hlam hparts hcme hV hhidden hint hκw hκnil hκpoly in
/-- **`Ω' = τ Ω - Ω τ`** on the boundary variables at a point of the segment. -/
theorem coeff_derivativeKernel_markedKernel_eq_commutator
    {x : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hx : IsSymmetricFunctional x) (U : List ((boundaryFieldData W).variables ι).Point) {j : ℕ}
    (hj : j ≤ K) :
    PowerSeries.coeff j (collapseField (derivativeKernel κ t fun _ => D) x U) =
      PowerSeries.coeff j
        (collapseField (markedKernel V (boundaryFieldData W) lam P.boundaryOrientation K)
            (truncatedOperator (boundaryFieldData W) V P.isClopen_aPart P.boundaryOrientation K x)
            U -
          truncatedOperator (boundaryFieldData W) V P.isClopen_aPart P.boundaryOrientation K
            (collapseField (markedKernel V (boundaryFieldData W) lam P.boundaryOrientation K) x)
            U) :=
  coeff_collapseField_eq_commutator_of_kernel V P.isClopen_aPart P.boundaryOrientation
    (Nat.succ_ne_zero m)
    (fun U _ hg hw _ hi => coeff_commutatorValue_markedKernel_eq_zero W hlam hparts hcme hV hhidden
      he hinj hint hκw hκnil hκpoly U hg hw hi)
    hx (isEvenKernel_markedKernel P.boundaryOrientation K rfl W.smooth_propagator hlam rfl hx.1)
    U hj

omit hint hκpoly in
include he hinj hlam hparts hcme hV hhidden hκw hκnil in
/-- **`dΩ/dt = [τ, Ω]` at natural times** along the segment in the direction `dλ`. -/
theorem coeff_timeKernel_eq_commutator
    (hints : ∀ (r : ℕ) (T : Type) [Fintype T] (d : T → ℕ) (inA : T → Bool)
      (hd : ∀ t, d t ≤ m + 1)
      (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (d t)]→L[ℝ] ℝ),
      (∀ t, Manifold.IsSmoothForm (𝓡∂ (m + 1 + 1)) (β t)) →
      (∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
        Manifold.pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl (β t) y = 0) →
      ∃ c : StateRing, ∀ K l,
        markedInteriorSum V (withTests (primitiveShift W hlam hparts (r : ℝ)) inA hd β) lam K l =
          PowerSeries.coeff K
            (c * feynmanState V (withTests (primitiveShift W hlam hparts (r : ℝ)) inA hd β)
              P.orientation P.boundaryOrientation l))
    (hκsum : ∀ (s : ℝ) (S : List ((boundaryFieldData W).variables ι).Point),
      ∀ g ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing,
        listKernelValue (operatorKernel V (W.gaugeData.boundaryData (∑ i : Fin 2, s ^ (i : ℕ) •
            ![W.propagator, Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam] i))
            P.boundaryOrientation K S) g =
          ∑ i ∈ Finset.range D, s ^ i • listKernelValue (κ i S) g)
    (r : ℕ) {x : List ((boundaryFieldData W).variables ι).Point → StateRing}
    (hx : x ∈ formalFunctionals ((boundaryFieldData W).variables ι) StateRing)
    (hw : IsWordSymmetric (boundaryFieldData W) x)
    (U : List ((boundaryFieldData W).variables ι).Point) {j : ℕ} (hj : j ≤ K) :
    PowerSeries.coeff j (collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
        (mapKernel timeDeriv (timeKernel κ fun _ => D))) x U) =
      PowerSeries.coeff j
        (collapseField (markedKernel V (W.gaugeData.boundaryData (W.propagator +
              (r : ℝ) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam))
            lam P.boundaryOrientation K)
            (truncatedOperator (W.gaugeData.boundaryData (W.propagator +
                (r : ℝ) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam))
              V P.isClopen_aPart P.boundaryOrientation K x) U -
          truncatedOperator (W.gaugeData.boundaryData (W.propagator +
              (r : ℝ) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam))
            V P.isClopen_aPart P.boundaryOrientation K
            (collapseField (markedKernel V (W.gaugeData.boundaryData (W.propagator +
                (r : ℝ) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam))
              lam P.boundaryOrientation K) x) U) := by
  have hsum : ∀ s : ℝ, ∑ i : Fin 2, s ^ (i : ℕ) •
      ![W.propagator, Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam] i =
      W.propagator + (r : ℝ) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam +
        (s - r) • Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam := fun s => by
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  have hh : ∀ s : ℝ, HiddenFacesVanish V
      (primitiveShift (primitiveShift W hlam hparts (r : ℝ)) hlam hparts s).gaugeData := fun s => by
    have h : (primitiveShift (primitiveShift W hlam hparts (r : ℝ)) hlam hparts s).gaugeData =
        (primitiveShift W hlam hparts ((r : ℝ) + s)).gaugeData :=
      congrArg (fun η => ({ W.gaugeData with eta := η } : GaugeData (m + 1) P.M P.N))
        ((add_assoc _ _ _).trans (congrArg (_ + ·) (add_smul _ _ _).symm))
    exact h ▸ hhidden _
  have htime : collapseField (mapKernel (evalTime (r : LaurentPolynomial ℂ))
      (mapKernel timeDeriv (timeKernel κ fun _ => D))) x U =
      collapseField (derivativeKernel κ (r : ℝ) fun _ => D) x U := by
    refine splitSum_congr fun S T _ => ?_
    rw [← map_natCast (algebraMap ℝ (LaurentPolynomial ℂ)),
      listKernelValue_evalTime_timeDeriv_timeKernel κ _ (r : ℝ) (hκnil S)]
  rw [htime]
  exact coeff_derivativeKernel_markedKernel_eq_commutator (primitiveShift W hlam hparts (r : ℝ))
    hlam hparts hcme hV hh he hinj (hints r) (t := (r : ℝ)) hκw hκnil
    (fun s S g hg => by
      have h := hκsum s S g hg
      rw [hsum s] at h
      exact h) ⟨hx, hw⟩ U hj

end QuantisationTheory.BVBFV

end
