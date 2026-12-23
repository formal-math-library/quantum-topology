/-
The derivative of the state along a linear change of the propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.GraphWeight
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Coefficientwise
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairSum

/-!
# The state along a segment of propagators

When a form `μ` is added to the propagator with a parameter, the integral of every graph changes
with the sum over its edges of the graph with `μ` on that edge, and so does every coefficient of
the state.

## Main results

* `QuantisationTheory.BVBFV.hasDerivAt_configurationIntegral_edgeFormTerm`
* `QuantisationTheory.BVBFV.hasDerivAt_seriesCoefficient_feynmanState`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeData n P.M P.N) (μ : P.PairForm n)

/-- The propagator moved along `μ`, as a path of gauge data. -/
@[reducible]
def segmentPath : GaugeFormPath G where
  order := 2
  coeff := ![1, Polynomial.X]
  eta := ![G.eta, μ]
  chi := ![G.chi, fun _ => 0]
  chiDual := ![G.chiDual, fun _ => 0]

variable {G μ} {ι : Type} {V : Interaction n P.M ι}

/-- The data of the path. -/
theorem segmentPath_forms (s : ℝ) :
    ((fun x => ∑ i, ((segmentPath G μ).coeff i).eval s • (segmentPath G μ).eta i x),
      ((fun r x => ∑ i, ((segmentPath G μ).coeff i).eval s • (segmentPath G μ).chi i r x),
        fun r x =>
          ∑ i, ((segmentPath G μ).coeff i).eval s • (segmentPath G μ).chiDual i r x)) =
      (G.eta + s • μ, (G.chi, G.chiDual)) := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun r => funext fun x => ?_)
    (funext fun r => funext fun x => ?_))
  all_goals
    dsimp only [segmentPath, GaugeFormPath.derivative]
    erw [Fin.sum_univ_two]
    simp

/-- The data of the derivative of the path. -/
theorem segmentPath_derivative_forms :
    ((fun x => ∑ i, ((segmentPath G μ).derivative.coeff i).eval 0 •
        (segmentPath G μ).derivative.eta i x),
      ((fun r x => ∑ i, ((segmentPath G μ).derivative.coeff i).eval 0 •
          (segmentPath G μ).derivative.chi i r x),
        fun r x => ∑ i, ((segmentPath G μ).derivative.coeff i).eval 0 •
          (segmentPath G μ).derivative.chiDual i r x)) =
      (μ, ((fun _ => 0), fun _ => 0)) := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun r => funext fun x => ?_)
    (funext fun r => funext fun x => ?_))
  all_goals
    dsimp only [segmentPath, GaugeFormPath.derivative]
    erw [Fin.sum_univ_two]
    simp

variable (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
  (hchi : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chi r))
  (hchiDual : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chiDual r))
  (hμ : IsSmoothOnTwoPoints P μ)

include hincl heta hchi hchiDual hμ

/-- **The derivative of the integral of a graph along the segment.** -/
theorem hasDerivAt_configurationIntegral_edgeFormTerm {k : ℕ} {τ : Fin k → V.Monomial}
    {l : List (G.variables ι).Point}
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ) :
    HasDerivAt (fun s : ℝ => configurationIntegral P.orientation P.boundaryOrientation
        (graphIntegrand V (G.withForms (G.eta + s • μ) G.chi G.chiDual) τ l Γ))
      (∑ i ∈ edgeSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
        (edgeFormTerm μ Γ i)) 0 := by
  classical
  set D := segmentPath G μ
  have hD : D.IsSmooth := by
    refine ⟨fun i => ?_, fun i r => ?_, fun i r => ?_⟩ <;> fin_cases i
    exacts [heta, hμ, hchi r, isSmoothForm_zero, hchiDual r, isSmoothForm_zero]
  have hforms := fun (s : ℝ) => segmentPath_forms (G := G) (μ := μ) s
  simp only [Prod.mk.injEq] at hforms
  have hat : ∀ s : ℝ, graphIntegrand V (D.at' s) τ l Γ =
      graphIntegrand V (G.withForms (G.eta + s • μ) G.chi G.chiDual) τ l Γ := fun s => by
    obtain ⟨e₁, e₂, e₃⟩ := hforms s
    exact congr(graphIntegrand V (G.withForms $e₁ $e₂ $e₃) τ l Γ)
  have h0 : ∀ x y, slotHom (G := D.at' 0) Γ x y = slotHom (G := G) Γ x y := fun x y => by
    obtain ⟨e₁, e₂, e₃⟩ := hforms 0
    rw [zero_smul, add_zero] at e₁
    exact congr(slotHom (G := G.withForms $e₁ $e₂ $e₃) Γ x y)
  have h1 : ∀ x y, slotHom (G := D.derivative.at' 0) Γ x y =
      slotHom (G := G.withForms μ (fun _ => 0) fun _ => 0) Γ x y := fun x y => by
    have e := segmentPath_derivative_forms (G := G) (μ := μ)
    simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    exact congr(slotHom (G := G.withForms $e₁ $e₂ $e₃) Γ x y)
  have h := GaugeFormPath.hasDerivAt_configurationIntegral_graphIntegrand hincl heta hD hΓ 0
  simp only [hat] at h
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_subset_zero_on_sdiff (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_).symm
  · obtain ⟨g, g', hget, -⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hget]; rfl⟩
  · -- a leaf is constant along the segment
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_sdiff.1 hi
    have hright := (Finset.mem_filter.1 hi₁).2
    rcases hs : (graphSlots V G τ l Γ).get i with v | g
    · rw [hs] at hright
      simp at hright
    rcases hg : Γ g with g' | a
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, g', hs, hg⟩) hi₂
    refine mul_eq_zero_of_right _ ((congrArg (configurationIntegral P.orientation
      P.boundaryOrientation) (funext fun x => funext fun y => funext fun w => ?_)).trans
        ((configurationIntegral_mul_left P.orientation P.boundaryOrientation
          (m := boundaryCount G l) (k := k) (0 : ℂ) fun _ _ _ => (0 : ℂ)).trans (zero_mul _)))
    rw [zero_mul, Complex.ofReal_eq_zero]
    refine (congrArg (fun f : GraphSlot V G τ l → HomForm _ => wedgeValue
      (((graphSlots V G τ l Γ).map (slotHom (G := D.at' 0) Γ x y)).set i (f (Sum.inr g))) w)
      (h1 x y)).trans ?_
    have hb := block_eq_none_of_isGraph hΓ g a hg
    refine wedgeValue_eq_zero_of_mem
      (q := (slotHom (G := G.withForms μ (fun _ => 0) fun _ => 0) Γ x y (Sum.inr g)).1) ?_ w
    have hmem := List.mem_set (l := (graphSlots V G τ l Γ).map (slotHom (G := D.at' 0) Γ x y))
      (lt_of_lt_of_eq i.2 (List.length_map _).symm)
      (slotHom (G := G.withForms μ (fun _ => 0) fun _ => 0) Γ x y (Sum.inr g))
    refine (congrArg₂ (fun L f => f ∈ L) rfl ?_).mp hmem
    refine Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun v => ?_))
    suffices key : ∀ q, q = Sum.inr a → ∀ v,
        insertionFormAt (G := G.withForms μ (fun _ => 0) fun _ => 0) x y g q v = 0 from
      key (Γ g) hg v
    rintro _ rfl v
    have hres : ∀ p, (residualForm (G := G.withForms μ (fun _ => 0) fun _ => 0) a p).2 = 0 :=
      fun p => by unfold residualForm; split <;> first | rfl | exact smul_zero _
    simp only [insertionFormAt, residualFieldForm, hres]
    split_ifs <;> exact castDegree_apply _ _ _
  · obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
    rw [← configurationIntegral_mul_left]
    refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
    refine Eq.trans ?_ (congrArg₂ (fun f f' : GraphSlot V G τ l → HomForm _ =>
      (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * (wedgeValue (((graphSlots V G τ l Γ).map f).set i
        (f' ((graphSlots V G τ l Γ).get i))) w : ℂ)) (h0 x y) (h1 x y)).symm
    refine congrArg (fun A => (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * (wedgeValue
      (((graphSlots V G τ l Γ).map (slotHom Γ x y)).set i A) w : ℂ)) ?_
    rw [hget]
    show (⟨_, insertionFormAt (G := G.withForms μ G.chi G.chiDual) x y g (Γ g)⟩ : HomForm _) =
      ⟨_, insertionFormAt (G := G.withForms μ (fun _ => 0) fun _ => 0) x y g (Γ g)⟩
    rw [hg]
    rcases g with q | q <;> rcases g' with q' | q' <;> rfl

open scoped Classical in
/-- **The derivative of the coefficients of the state along the segment.** -/
theorem hasDerivAt_seriesCoefficient_feynmanState (K : ℕ) (e : ℤ)
    (l : List (G.variables ι).Point) :
    HasDerivAt (fun s : ℝ => seriesCoefficient K e
        (feynmanState V (G.withForms (G.eta + s • μ) G.chi G.chiDual) P.orientation
          P.boundaryOrientation l))
      (((K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial (graphConstant Γ * ∑ i ∈ edgeSlotSet Γ,
            configurationIntegral P.orientation P.boundaryOrientation (edgeFormTerm μ Γ i))
            (graphExponent Γ)).coeff e) 0 := by
  classical
  have hcoeff : ∀ (c : ℂ) (e' : ℤ),
      (hbarMonomial c e').coeff e = c * (hbarMonomial 1 e').coeff e :=
    fun c e' => by
      rw [show hbarMonomial c e' = c • hbarMonomial 1 e' by rw [smul_hbarMonomial, mul_one]]
      rfl
  simp only [seriesCoefficient, coeff_feynmanState, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]
  refine (HasDerivAt.fun_sum fun τ _ => ?_).const_mul _
  refine (HasDerivAt.fun_sum (u := @Finset.filter _ (IsGraph V G τ l) (Classical.decPred _)
    Finset.univ) (A := fun Γ s => (graphWeight V (G.withForms (G.eta + s • μ) G.chi G.chiDual)
      P.orientation P.boundaryOrientation τ l Γ).coeff e) fun Γ hΓ => ?_)
    |>.congr_of_eventuallyEq (.of_forall fun s => Finset.sum_congr
      (Finset.ext fun Γ => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans
        ((and_congr_right fun _ => isGraph_withForms _ _ _).trans
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).symm))
      fun _ _ => rfl)
  have hd := ((hasDerivAt_configurationIntegral_edgeFormTerm hincl heta hchi hchiDual hμ
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.1 hΓ).2).const_mul
      (graphConstant Γ)).mul_const ((hbarMonomial 1 (graphExponent (G := G) Γ)).coeff e)
  rw [hcoeff]
  refine hd.congr_of_eventuallyEq (.of_forall fun s => ?_)
  exact (congrArg (fun f : LaurentPolynomial ℂ => f.coeff e)
    (graphWeight_eq (G := G.withForms (G.eta + s • μ) G.chi G.chiDual) P.orientation
      P.boundaryOrientation Γ)).trans (hcoeff _ _)

end QuantisationTheory.BVBFV
