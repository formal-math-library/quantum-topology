/-
The full state along the exact part of a change of a space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClusterTimeSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.KernelDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.VariationCollapse
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Proofs.Admissible
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Ends
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Graded
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.States

/-!
# The segment of the exact part of a change

The spaces of the exact part of a change have one differential, so the exponential of the residual
action is one factor of all their states and passes the lifted collapse and, up to the derivation
by the differential, the operator of the master equation.  So along this segment the velocity of
the full state is the collapse on the state, a multiple of the state and an exact term, and the
state at the end is, up to a constant starting with one, the transport of the first one plus an
exact term.

## Main results

* `QuantisationTheory.BVBFV.SpaceChange.exists_primitive_exactSegment`
-/

open Set
open scoped Manifold ContDiff Polynomial
open Manifold FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

section Products

variable {W : GradedSpace.{0}}

/-- A homomorphism of rings commutes with the product of functionals. -/
theorem map_functional_mul {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (f g : List W.Point → R) (l : List W.Point) : φ (mul f g l) = mul (φ ∘ f) (φ ∘ g) l := by
  induction l generalizing f g with
  | nil => simp [mul, splits]
  | cons x l ih =>
    rw [mul_cons, mul_cons, map_add, ih, ih]
    refine congrArg (_ + ·) (congrArg (fun F => mul F _ l) (funext fun m => ?_))
    simp [twist, koszulSign]

/-- The derivative in the time passes a factor constant in the time. -/
theorem timeDeriv_constTime_mul (E : List W.Point → StateRing)
    (ψ : List W.Point → PowerSeries (LaurentPolynomial ℂ)[X]) (l : List W.Point) :
    timeDeriv (mul (constTime ∘ E) ψ l) = mul (constTime ∘ E) (timeDeriv ∘ ψ) l := by
  induction l generalizing E ψ with
  | nil => simp [mul, splits, timeDeriv_mul, timeDeriv_constTime]
  | cons x l ih =>
    have ht : ∀ a, twist a (constTime ∘ E) = constTime ∘ twist a E := fun a =>
      funext fun m => by simp [twist, koszulSign]
    rw [mul_cons, mul_cons, map_add, ht, ih (twist _ E) (insertion x ψ)]
    exact congrArg (· + _) (ih (insertion x E) ψ)

/-- A product with a fixed factor keeps functionals with powers of `ħ` in a window in one
window. -/
theorem exists_window_mul (E : List W.Point → StateRing) (w : List W.Point → ℕ → Finset ℤ) :
    ∃ w' : List W.Point → ℕ → Finset ℤ,
      ∀ x, HasWindow w x → HasWindow w' (mul E x) := by
  classical
  suffices h : ∀ l K, ∃ s : Finset ℤ, ∀ x, HasWindow w x → ∀ e ∉ s,
      seriesCoefficient K e (mul E x l) = 0 by
    choose w' hw' using h
    exact ⟨w', fun x hx l K e he => hw' l K x hx e he⟩
  intro l K
  unfold mul
  generalize splits StateRing l = L
  induction L with
  | nil => exact ⟨∅, fun x _ e _ => by simp [seriesCoefficient]⟩
  | cons t L ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := exists_window_of_mem_timeRows
      (coordinate_mul_mem (constTime (t.2.2 * E t.1)) (t.2.1, K)) w
    refine ⟨s ∪ s', fun x hx e he => ?_⟩
    have h := hs' x hx 0 e fun h => he (Finset.mem_union_right _ h)
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, timeCoordinate_apply,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← map_mul, coeff_constTime,
      Polynomial.eval_C] at h
    rw [List.map_cons, List.sum_cons, (isLinearMap_seriesCoefficient K e).map_add,
      hs x hx e fun h' => he (Finset.mem_union_left _ h'), add_zero, ← mul_assoc]
    exact h

end Products

section Velocity

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction (m + 1) P.M ι} (W : ResidualSpace P) {lam : P.PairForm m}

omit [Fintype ι] in
/-- The lifted collapse passes the exponential of the residual action. -/
theorem collapseField_markedKernel_mul_exp (N : ℕ)
    (x : List (W.gaugeData.variables ι).Point → StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    collapseField (liftKernel W.gaugeData (markedKernel V
        (W.gaugeData.boundaryData W.gaugeData.eta) lam P.boundaryOrientation N))
        (mul (exp W.residualAction) x) l =
      mul (exp W.residualAction) (collapseField (liftKernel W.gaugeData (markedKernel V
        (W.gaugeData.boundaryData W.gaugeData.eta) lam P.boundaryOrientation N)) x) l := by
  refine collapseField_mul_left
    (p := fun y : (W.gaugeData.variables ι).Point => CompositeIndex.block? y.1 ≠ none)
    (fun S c hc => ?_) (isResidualOnly_exp_residualAction W) (hasDegree_exp_residualAction W) l
  rcases isWordKernel_liftKernel (isWordKernel_markedKernel V
      (W.gaugeData.boundaryData W.gaugeData.eta) lam P.boundaryOrientation N) S c hc with
    hnil | ⟨inA, J, q, α, hone⟩
  · exact Or.inl hnil
  · exact Or.inr ⟨wordPoint inA J q α, by simp [CompositeIndex.block?], hone⟩

/-- **The velocity of the full state along `d λ`**: a collapse on it, a multiple of it and a value
of the operator of the master equation. -/
theorem exists_primitive_fullVariation (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V W.gaugeData)
    (hinterior : ∀ K l, markedInteriorSum V W.gaugeData lam K l =
      PowerSeries.coeff K (closedClusterSeries V W.gaugeData lam *
        feynmanState V W.gaugeData P.orientation P.boundaryOrientation l))
    {Zv : (List (W.gaugeData.variables ι).Point → StateRing) →ₗ[StateRing]
      (List (W.gaugeData.variables ι).Point → StateRing)}
    (hval : ∀ x ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      IsWordSymmetric W.gaugeData x → ∀ N, ∀ K ≤ N, ∀ l : List (W.gaugeData.variables ι).Point,
        PowerSeries.coeff K (Zv x l) =
          PowerSeries.coeff K (collapseField (liftKernel W.gaugeData
            (markedKernel V (W.gaugeData.boundaryData W.gaugeData.eta) lam P.boundaryOrientation
              N)) x l))
    {Φ : List (W.gaugeData.variables ι).Point → StateRing}
    (hΦ : ∀ K c l, seriesCoefficient K c (Φ l) = (edgeVariation V W.gaugeData
      (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam) K l).coeff c) :
    ∃ ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (edgeWindow V W.gaugeData) ξ ∧
        mul (exp W.residualAction) Φ = Zv (W.state V) +
          closedClusterSeries V W.gaugeData lam • W.state V +
            masterOperator V W.gaugeData P.boundaryOrientation
              (mul (exp W.residualAction) ξ) := by
  obtain ⟨A, a, ha, hinj, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡∂ (m + 1 + 1)) (M := P.M)
  obtain ⟨ξ, hξ, hξs, hξd, hξw, hξe⟩ := exists_primitive_edgeVariation_sub_collapse
    (e := fun i y => a y i)
    (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin A) →L[ℝ] ℝ).contMDiff.comp ha)
    (fun y y' h => hinj.injective (PiLp.ext h)) hlam hparts W hcme hV hhidden
  refine ⟨ξ, hξ, hξs, hξd, hξw, ?_⟩
  set E := exp (W.residualAction (ι := ι))
  set x := feynmanState V W.gaugeData P.orientation P.boundaryOrientation
  have hxm : x ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V)
  have hxs : IsWordSymmetric W.gaugeData x :=
    isWordSymmetric_feynmanState V W.gaugeData W.deg_le P.orientation P.boundaryOrientation
  have hEf : E ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
    exp_mem (residualAction_mem W)
  have hZ : Zv (mul E x) = mul E (Zv x) := funext fun l => PowerSeries.ext fun K => by
    rw [hval _ (mul_mem hEf hxm) (isWordSymmetric_mul_exp W hxs) K K le_rfl,
      collapseField_markedKernel_mul_exp]
    exact agreeUpTo_mul E (fun s j hj => (hval x hxm hxs K j hj s).symm) l K le_rfl
  show mul E Φ = Zv (mul E x) + _ • mul E x + _
  rw [masterOperator_mul_exp W (Nat.succ_ne_zero m) V hξ, hZ, ← mul_smul', ← mul_add', ← mul_add']
  refine congrArg (mul E) (funext fun l => ext_seriesCoefficient fun K c => ?_)
  rw [hΦ, hξe K K le_rfl l c, hinterior, Pi.add_apply, Pi.add_apply,
    (isLinearMap_seriesCoefficient K c).map_add, (isLinearMap_seriesCoefficient K c).map_add]
  simp only [seriesCoefficient, hval x hxm hxs K K le_rfl l, Pi.smul_apply, smul_eq_mul, map_add,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, x]

end Velocity

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}
  (D : SpaceChange W W' e) {ι : Type} [hι : Fintype ι] [hι' : DecidableEq ι]

omit [Fintype ι] in
/-- The residual action is the same along the exact part. -/
theorem SpaceChange.residualAction_exactSpace (t : ℝ) :
    ((D.exactSpace t).residualAction : List (W.gaugeData.variables ι).Point → StateRing) =
      W.residualAction (ι := ι) := by
  have hc : ∀ x y : Bool × ι × W.Res, (D.exactSpace t).actionCoefficient x y =
      W.actionCoefficient x y := by
    rintro ⟨_ | _, i, r⟩ ⟨_ | _, j, s⟩ <;> rfl
  funext l
  rcases l with _ | ⟨⟨x | x, v⟩, _ | ⟨⟨y | y, w⟩, _ | ⟨z, l⟩⟩⟩ <;>
    simp [ResidualSpace.residualAction, hc]

/-- **The state at the end of the exact part** is, up to a constant starting with one, the
transport of the first state plus an exact term: `Z` has at the natural times the collapse with
the primitive of the exact part as values, `M'` is the operator of the master equation and is
transported by `Z`, and the faces inside with the mark are multiples of the states. -/
theorem SpaceChange.exists_primitive_exactSegment {V : Interaction (m + 1) P.M ι}
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ t : ℝ, HiddenFacesVanish V (D.exactSpace t).gaugeData)
    (hinterior : ∀ (r : ℕ) K (l : List ((D.exactSpace r).gaugeData.variables ι).Point),
      markedInteriorSum V (D.exactSpace r).gaugeData D.exactPrimitive K l =
        PowerSeries.coeff K
          (closedClusterSeries V (D.exactSpace r).gaugeData D.exactPrimitive *
            feynmanState V (D.exactSpace r).gaugeData P.orientation P.boundaryOrientation l))
    {Z M' : (List (W.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (W.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
    (hZ : HasLowerRows Z)
    (hmem : ∀ F ∈ timeFunctionals ι W.gaugeData, Z F ∈ timeFunctionals ι W.gaugeData)
    (hdeg : ∀ F ∈ timeFunctionals ι W.gaugeData, HasDegree (-1) F → HasDegree (-1) (Z F))
    (hval : ∀ (r : ℕ), ∀ x ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      IsWordSymmetric W.gaugeData x → ∀ N, ∀ K ≤ N, ∀ l : List (W.gaugeData.variables ι).Point,
        PowerSeries.coeff K (timeValue Z (r : LaurentPolynomial ℂ) x l) =
          PowerSeries.coeff K (collapseField (liftKernel (D.exactSpace r).gaugeData
            (markedKernel V ((D.exactSpace r).gaugeData.boundaryData
              (D.exactSpace r).gaugeData.eta) D.exactPrimitive P.boundaryOrientation N)) x l))
    (hM : ∀ x ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      IsWordSymmetric W.gaugeData x →
      timeDeriv ∘ M' (constTime ∘ x) = Z (M' (constTime ∘ x)) - M' (Z (constTime ∘ x)))
    (hMr : ∀ (r : ℕ), ∀ x ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      IsWordSymmetric W.gaugeData x → evalTime (r : LaurentPolynomial ℂ) ∘ M' (constTime ∘ x) =
        masterOperator V (D.exactSpace r).gaugeData P.boundaryOrientation x) :
    ∃ (k : PowerSeries (LaurentPolynomial ℂ)[X]) (z : StateRing),
      (∀ t : ℝ, evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) k =
        closedClusterSeries V (D.exactSpace t).gaugeData D.exactPrimitive) ∧
      PowerSeries.constantCoeff z = 1 ∧
      (∃ E, timeDeriv E = -k * E ∧ evalTime 0 E = 1 ∧ evalTime 1 E = z) ∧
      ∃ ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
        IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧
          (show List (W.gaugeData.variables ι).Point → StateRing from
            z • (D.exactSpace 1).state V) - pathExponential Z (W.state V) =
            masterOperator V (D.exactSpace 1).gaugeData P.boundaryOrientation ζ := by
  set dL := Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.exactPrimitive with hdL
  have hL : IsSmoothOnTwoPoints P D.exactPrimitive :=
    isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_exactPrimitive.smooth
  have hμ : IsSmoothOnTwoPoints P dL :=
    isSmoothOnTwoPointsIn_univ_iff.1 (D.isAdmissible_exactPrimitive.extDeriv isOpen_univ).smooth
  have hs := isStokesGaugeData W
  obtain ⟨ψ, hψ, hdψ⟩ := exists_stateFamily (V := V) (G := W.gaugeData) rfl hs.smooth_eta
    hs.smooth_chi hs.smooth_chiDual hμ
  obtain ⟨k, hk₀, hk⟩ := exists_closedClusterTimeSeries (e := ![W.propagator, dL]) hs hL
    (fun i => by fin_cases i <;> first | exact W.smooth_propagator | exact hμ) V
  have hk' : ∀ t : ℝ, evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) k =
      closedClusterSeries V (D.exactSpace t).gaugeData D.exactPrimitive := fun t => by
    have he : (∑ i : Fin 2, t ^ (i : ℕ) • ![W.propagator, dL] i) = W.propagator + t • dL := by
      simp [Fin.sum_univ_two]
    rw [hk t]
    exact congr(closedClusterSeries V { W.gaugeData with eta := $he } D.exactPrimitive)
  set E := exp (W.residualAction (ι := ι)) with hE
  have hEf : E ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
    exp_mem (residualAction_mem W)
  set Ψ := mul (constTime ∘ E) ψ with hΨ
  have hΨe : ∀ a : LaurentPolynomial ℂ, evalTime a ∘ Ψ = mul E (evalTime a ∘ ψ) := fun a =>
    funext fun l => by
      rw [Function.comp_apply, hΨ, map_functional_mul]
      exact congrArg (fun F => mul F (evalTime a ∘ ψ) l) (funext fun s => evalTime_constTime a _)
  obtain ⟨w, hw⟩ := exists_window_mul E (edgeWindow V W.gaugeData)
  have hstate : ∀ (t : ℝ), evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) ∘ Ψ =
      (D.exactSpace t).state V := fun t => by
    have hf : evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) ∘ ψ =
        feynmanState V (D.exactSpace t).gaugeData P.orientation P.boundaryOrientation :=
      funext fun l => hψ t l
    rw [hΨe, hf, hE, ← D.residualAction_exactSpace t]
    rfl
  have hvel : ∀ r : ℕ, ∃ ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      IsWordSymmetric W.gaugeData ξ ∧ HasDegree (-1) ξ ∧ HasWindow w ξ ∧
        evalTime (r : LaurentPolynomial ℂ) ∘ (timeDeriv ∘ Ψ) =
          evalTime (r : LaurentPolynomial ℂ) ∘ (Z Ψ + k • Ψ + M' (constTime ∘ ξ)) := by
    intro r
    obtain ⟨ξ, hξ, hξs, hξd, hξw, hξe⟩ := exists_primitive_fullVariation (D.exactSpace r) hL
      D.isAdmissible_exactPrimitive.vanishes hcme hV (hhidden r) (hinterior r)
      (Zv := timeValue Z (r : LaurentPolynomial ℂ)) (hval r)
      (Φ := evalTime (r : LaurentPolynomial ℂ) ∘ (timeDeriv ∘ ψ)) (fun K c l => by
        have h := hdψ r K c l
        rw [map_natCast] at h
        exact h)
    refine ⟨mul E ξ, mul_mem hEf hξ, isWordSymmetric_mul_exp W hξs,
      by simpa using (hasDegree_exp_residualAction W).mul hξd, hw ξ hξw, ?_⟩
    have hdΨ : evalTime (r : LaurentPolynomial ℂ) ∘ (timeDeriv ∘ Ψ) =
        mul E (evalTime (r : LaurentPolynomial ℂ) ∘ (timeDeriv ∘ ψ)) := funext fun l => by
      rw [Function.comp_apply, Function.comp_apply, hΨ, timeDeriv_constTime_mul,
        map_functional_mul]
      exact congrArg (fun F => mul F _ l) (funext fun s => evalTime_constTime _ _)
    have hkr : evalTime (r : LaurentPolynomial ℂ) k =
        closedClusterSeries V (D.exactSpace r).gaugeData D.exactPrimitive := by
      rw [← hk' r, map_natCast]
    have hΨr : evalTime (r : LaurentPolynomial ℂ) ∘ Ψ = (D.exactSpace r).state V := by
      rw [← hstate r, map_natCast]
    rw [D.residualAction_exactSpace (r : ℝ), ← hE] at hξe
    refine (hdΨ.trans hξe).trans ?_
    rw [← hΨr, timeValue_evalTime, ← hkr,
      ← hMr r _ (mul_mem hEf hξ) (isWordSymmetric_mul_exp W hξs)]
    funext l
    simp
  obtain ⟨z, hz, hEz, ζ, h₁, h₂, h₃, h₄⟩ := exists_primitive_of_velocities
    (V := V) (η := (D.exactSpace 1).propagator) (oN := P.boundaryOrientation) (Nat.succ_ne_zero m)
    hZ hmem hdeg hM (fun x hx hxs => by
      have h := hMr 1 x hx hxs
      generalize hc : ((1 : ℕ) : ℝ) = c at h
      rw [Nat.cast_one] at hc h
      subst hc
      exact h) hk₀ w hvel
  refine ⟨k, z, hk', hz, hEz, ζ, h₁, h₂, h₃, ?_⟩
  have h₁' : evalTime 1 ∘ Ψ = (D.exactSpace 1).state V := by
    rw [← hstate 1, map_one]
  have h₀' : evalTime 0 ∘ Ψ = W.state V := by
    have he : W.propagator + (0 : ℝ) • dL = W.propagator := by simp
    rw [← map_zero (algebraMap ℝ (LaurentPolynomial ℂ)), hΨe]
    refine congrArg (mul E) (funext fun l => (hψ 0 l).trans ?_)
    exact congr(feynmanState V (W.gaugeData.withForms $he W.gaugeData.chi
      W.gaugeData.chiDual) P.orientation P.boundaryOrientation l)
  rw [h₁', h₀'] at h₄
  exact h₄

end QuantisationTheory.BVBFV

end
