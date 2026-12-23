/-
Forms on one complex whose representatives differ by primitives have states differing exactly.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.BoundaryProductLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ExactShift
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Primitives
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Existence

/-!
# Smooth changes of forms on a complex

Let forms on the complex of a space of residual fields have representatives that differ from those
of the space by `d a + a D` on the side of the `A`-fields and by the same on the side of the
`B`-fields.  Their propagator is then that of the space moved by the products of the primitives
and by a closed smooth form with the conditions, which is again such a product up to the
derivative of a smooth form.  So their state differs from that of the space by a value of the
operator of the master equation with the derivation by the differential, without conjugation, and
the powers of `ħ` of the primitive lie in a window of the space alone.

## Main definitions

* `QuantisationTheory.BVBFV.changeWindow`: the window.

## Main results

* `QuantisationTheory.BVBFV.IsComplexForms.exists_primitive_sub_state`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

section Window

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}

/-- The window of a flow sees neither the propagator nor the test forms. -/
theorem flowWindow_lineShift {μ : P.PairForm n}
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    (hclosed : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ = 0)
    (hA : ∀ z ∈ P.aPart, ∀ y : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
      (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
      μ (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0)
    (hB : ∀ z ∈ P.bPart, ∀ x : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
      (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
      μ (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0)
    (t : ℝ) {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
    {β β' : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
    (target : T → W.Res)
    (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)
    (V : Interaction n P.M ι) (l : List (W.gaugeData.variables ι).Point) (K : ℕ) :
    flowWindow (lineShift W hμ hclosed hA hB t) (hp := hp) (β := β) target htarget V l K =
      flowWindow W (hp := hp) (β := β') target htarget V l K := by
  have hi : includeResidual (ι := ι) (lineShift W hμ hclosed hA hB t) inA hp β =
      includeResidual W inA hp β' := by
    funext ⟨i, v⟩
    rcases i with ⟨b, j, r⟩ | c <;> rfl
  have hL : primitiveField (lineShift W hμ hclosed hA hB t) (β := β) (hp := hp) target htarget ι =
      primitiveField W (β := β') (hp := hp) target htarget ι := by
    unfold primitiveField
    congr 1
    funext x
    rcases x with ⟨b, j, r | te⟩ | c <;> rfl
  unfold flowWindow
  rw [hi, hL]
  refine congrArg (Finset.image _) (congrArg₂ Finset.biUnion rfl (funext fun m => ?_))
  exact stateWindow_withForms V (withTests W inA hp β')
    (withTests (lineShift W hμ hclosed hA hB t) inA hp β).eta
    (withTests (lineShift W hμ hclosed hA hB t) inA hp β).chi
    (withTests (lineShift W hμ hclosed hA hB t) inA hp β).chiDual m K

/-- The window of the primitives of a change of the forms: it sees the space alone. -/
def changeWindow (V : Interaction n P.M ι) (l : List (W.gaugeData.variables ι).Point) (K : ℕ) :
    Finset ℤ :=
  edgeWindow V W.gaugeData l K ∪
    (flowWindow W (inA := fun _ => false) (hp := firstTests_le W)
        (β := fun t => ((0 : PrimitivesA W) t.1).1) Subtype.val (firstTests_target W) V l K ∪
      flowWindow W (inA := fun _ => true) (hp := secondTests_le W)
        (β := fun t => ((0 : PrimitivesB W) t.1).1) Subtype.val (secondTests_target W) V l K)

end Window

/-- A smooth form closed at pairs of distinct points is closed. -/
theorem extDeriv_eq_zero_of_offDiagonal {n q : ℕ} {P : PolarisedManifold n} {μ : P.PairForm q}
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    (h : ∀ x : P.M × P.M, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ x = 0) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ = 0 := by
  funext ⟨x, y⟩
  refine eq_zero_of_mem_closure (hμ.extDeriv.contDiffWithinAt (x, y)) ?_
  rcases ne_or_eq x y with hne | rfl
  · exact subset_closure (h (x, y) hne)
  · refine closure_mono ?_ (mem_closure_image (Continuous.prodMk_right x).continuousAt
      (mem_closure_ne x))
    rintro _ ⟨y, hy, rfl⟩
    exact h (x, y) (Ne.symm hy)

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W : ResidualSpace P}

/-- A form with the conditions meets them as those of a propagator. -/
theorem conditions_of_mem_pairForms {μ : P.PairForm (m + 1)} (hμ : μ ∈ pairForms P (m + 1)) :
    (∀ z ∈ P.aPart, ∀ y : P.M, ∀ (u : Fin (m + 1) → TangentSpace (𝓡 (m + 1)) z)
      (w : Fin (m + 1) → TangentSpace (𝓡∂ (m + 1 + 1)) y), μ (P.incl z, y)
        (fun i => (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl z (u i), w i)) = 0) ∧
      ∀ z ∈ P.bPart, ∀ x : P.M, ∀ (u : Fin (m + 1) → TangentSpace (𝓡 (m + 1)) z)
        (w : Fin (m + 1) → TangentSpace (𝓡∂ (m + 1 + 1)) x), μ (x, P.incl z)
          (fun i => (w i, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) P.incl z (u i))) = 0 := by
  have hb := fun z => Manifold.mfderiv_apply_zero_eq_zero
    (P.smooth_incl.mdifferentiableAt (x := z) (by simp)) BoundarylessManifold.isInteriorPoint
    (isBoundaryPoint_incl P z)
  exact ⟨fun z hz y u w => (hμ (P.incl z, y) (mem_univ _)).2.1 ⟨z, hz, rfl⟩ _ fun i => hb z (u i),
    fun z hz x u w => (hμ (x, P.incl z) (mem_univ _)).2.2 ⟨z, hz, rfl⟩ _ fun i => hb z (u i)⟩

variable {η : P.PairForm (m + 1)}
  {χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
  {χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - W.deg r)]→L[ℝ] ℝ}
  {a : PrimitivesA W} {b : PrimitivesB W}

namespace IsComplexForms

variable (h : IsComplexForms W η χ χd) (ha : ∀ r, χ r = (W.chi r + changeFormA a r).1)
  (hb : ∀ r, χd r = (W.chiDual r + changeFormB b r).1)

include h hb in
/-- The change on the side of the `B`-fields is a family on the complex. -/
theorem extDeriv_changeFormB_of_eq (r : W.Res) (x : P.M)
    (w : Fin (m + 1 + 1 - W.deg r + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (changeFormB b r).1 x w = ∑ q, dualSign W q *
      W.differential q r * wedgeValue [⟨m + 1 + 1 - W.deg q, (changeFormB b q).1 x⟩] w := by
  have e := DFunLike.congr_fun ((congrFun (congrArg (Manifold.extDeriv (𝓡∂ (m + 1 + 1))) (hb r))
    x).trans (((W.chiDual r).2.1.isSmoothFormOn univ).extDeriv_add
      ((changeFormB b r).2.1.isSmoothFormOn univ) (mem_univ x))) w
  refine (eq_sub_of_add_eq' ((h.extDeriv_chiDual r x w).symm.trans e).symm).trans
    ((congrArg (_ - ·) (W.extDeriv_chiDual r x w)).trans ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_sub, hb q]
  exact congrArg (_ * ·) (sub_eq_iff_eq_add'.2
    (wedgeValue_add_form (W.chiDual q).1 (changeFormB b q).1 x w))

include h ha hb in
/-- **The propagator moves by products and a derivative.** -/
theorem exists_primitives_eq :
    ∃ a' : PrimitivesA W, (∀ r, changeFormA a' r = changeFormA a r) ∧
      ∃ ν ∈ pairForms P m, Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν ∈
          pairForms P (m + 1) ∧
        η = W.propagator + Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν +
          firstSum W a' W.chiDual + secondSum W (fun r => W.chi r + changeFormA a' r) b := by
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = W.propagator + firstSum W a W.chiDual +
      secondSum W (fun r => W.chi r + changeFormA a r) b := ⟨_, rfl⟩
  have h₁ : IsComplexForms W η₁ χ χd := by
    have := isComplexForms_secondSide W a b (h.extDeriv_changeFormB_of_eq hb) 1
    simp only [one_smul] at this
    rwa [funext ha, funext hb, hη₁]
  have hμ : IsRegular P univ (η - η₁) := by
    rw [← sub_sub_sub_cancel_right η η₁ W.propagator]
    exact h.isRegular_sub.sub h₁.isRegular_sub
  have hμs := hμ.smooth.isSmoothForm
  obtain ⟨a₁, h0, ν, hν, e⟩ := exists_closedPrimitives_eq W hμ.mem_pairForms
    (extDeriv_eq_zero_of_offDiagonal hμs fun x hx => ContinuousAlternatingMap.ext fun w => by
      have := extDeriv_add_smul_eq h₁.smooth_eta hμs 1 hx w
      rw [one_smul, add_sub_cancel, one_mul, h.extDeriv_eta x hx w, h₁.extDeriv_eta x hx w] at this
      exact left_eq_add.1 this)
  have hchange : ∀ r, changeFormA (a + a₁) r = changeFormA a r := fun r => by
    rw [changeFormA_add, h0, add_zero]
  refine ⟨a + a₁, hchange, ν, hν, ?_, ?_⟩
  · rw [← sub_eq_of_eq_add' e]
    exact Submodule.sub_mem _ hμ.mem_pairForms (productSum_mem _ _ _ _)
  · have hsum : firstSum W (a + a₁) W.chiDual =
        firstSum W a W.chiDual + firstSum W a₁ W.chiDual := productSum_add_left _ _ _ _ _
    rw [hsum, show (fun r => W.chi r + changeFormA (a + a₁) r) =
      fun r => W.chi r + changeFormA a r from funext fun r => by rw [hchange],
      eq_add_of_sub_eq' e, hη₁]
    abel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction (m + 1) P.M ι}

include h ha hb in
open Classical in
/-- **A smooth change of forms is exact.** -/
theorem exists_primitive_sub_state (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ (μ : P.PairForm (m + 1)) χ' χd',
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ →
        HiddenFacesVanish V (W.gaugeData.withForms (W.propagator + μ) χ' χd')) :
    ∃ ζ : List (W.gaugeData.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧ HasWindow (changeWindow W V) ζ ∧
        ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l +
            constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
              derivation (residualDifferential W ι) ζ l =
          feynmanState V (W.gaugeData.withForms η χ χd) P.orientation P.boundaryOrientation l -
            feynmanState V W.gaugeData P.orientation P.boundaryOrientation l := by
  obtain ⟨a', hchange, ν, hν, hdν, hη⟩ := h.exists_primitives_eq ha hb
  set dν := Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν
  have hdν' := isSmoothForm_of_mem_pairForms hdν
  have hclosed : Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) dν = 0 :=
    Manifold.extDeriv_extDeriv (isSmoothForm_of_mem_pairForms hν)
  have hc := conditions_of_mem_pairForms hdν
  obtain ⟨ζ₀, a₁, a₂, a₃, a₄, a₅⟩ := exists_primitive_lineShift W hdν' hclosed hc.1 hc.2
    (Nat.succ_ne_zero m) hcme hV
    (isProductLimit_extDeriv_of_parts (isSmoothForm_of_mem_pairForms hν)
      (isRegular_of_mem_pairForms hν).vanishes)
    fun t => hhidden _ _ _ (hdν'.const_smul t)
  let W' := lineShift W hdν' hclosed hc.1 hc.2 1
  have hh : ∀ {μ : P.PairForm (m + 1)} χ' χd',
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ →
        HiddenFacesVanish V (W'.gaugeData.withForms (W'.propagator + μ) χ' χd') :=
    fun {μ} χ' χd' hμ => by
      have := hhidden ((1 : ℝ) • dν + μ) χ' χd' ((hdν'.const_smul 1).add hμ)
      rw [← add_assoc] at this
      exact this
  have hh₂ : ∀ {μ μ' : P.PairForm (m + 1)} χ' χd',
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ →
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ' →
        HiddenFacesVanish V (W'.gaugeData.withForms (W'.propagator + μ + μ') χ' χd') :=
    fun {μ μ'} χ' χd' hμ hμ' => by
      have := hh χ' χd' (hμ.add hμ')
      rw [← add_assoc] at this
      exact this
  have hb' := h.extDeriv_changeFormB_of_eq hb
  obtain ⟨ζ₁, b₁, b₂, b₃, b₄, b₅⟩ := exists_primitive_firstSide W' a' (Nat.succ_ne_zero m) hcme hV
    fun s => hh _ _ ((isSmoothForm_productSum _ _ _ _).const_smul s)
  obtain ⟨ζ₂, c₁, c₂, c₃, c₄, c₅⟩ := exists_primitive_secondSide W' a' b (Nat.succ_ne_zero m)
    hcme hV hb' fun s => hh₂ _ _ (isSmoothForm_productSum _ _ _ _)
      ((isSmoothForm_productSum _ _ _ _).const_smul s)
  refine ⟨ζ₀ + (ζ₁ + ζ₂), Submodule.add_mem _ a₁ (Submodule.add_mem _ b₁ c₁),
    fun pre post c u v x y q α => ?_, fun l hl => ?_, fun l K e he => ?_, fun l => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, a₂ pre post c u v x y q α,
      b₂ pre post c u v x y q α, c₂ pre post c u v x y q α, mul_add, mul_add]
  · rw [Pi.add_apply, Pi.add_apply, a₃ l hl, b₃ l hl, c₃ l hl, add_zero, add_zero]
  · rw [changeWindow, Finset.mem_union, Finset.mem_union, not_or, not_or] at he
    rw [Pi.add_apply, Pi.add_apply, (isLinearMap_seriesCoefficient K e).map_add,
      (isLinearMap_seriesCoefficient K e).map_add, a₄ l K e he.1,
      b₄ l K e fun hm => he.2.1 ((flowWindow_lineShift W hdν' hclosed hc.1 hc.2 1 Subtype.val
        (firstTests_target W) V l K).subst (motive := fun S => e ∈ S) hm),
      c₄ l K e fun hm => he.2.2 ((flowWindow_lineShift W hdν' hclosed hc.1 hc.2 1 Subtype.val
        (secondTests_target W) V l K).subst (motive := fun S => e ∈ S) hm), add_zero, add_zero]
  · rw [masterOperator_residualDifferential_add W (Nat.succ_ne_zero m),
      masterOperator_residualDifferential_add W (Nat.succ_ne_zero m), a₅ l]
    have b₅' := b₅ l
    have c₅' := c₅ l
    rw [masterOperator_lineShift W hdν' hclosed hc.1 hc.2,
      residualDifferential_lineShift W hdν' hclosed hc.1 hc.2] at b₅' c₅'
    refine (congrArg (_ + ·) (congrArg₂ (· + ·) b₅' c₅')).trans ?_
    have e : feynmanState V (W.gaugeData.withForms η χ χd) P.orientation P.boundaryOrientation l =
        feynmanState V (W'.gaugeData.withForms (W'.propagator + firstSum W' a' W'.chiDual +
            secondSum W' (fun r => W'.chi r + changeFormA (W := W') a' r) b)
          (fun r => (W'.chi r + changeFormA (W := W') a' r).1)
          (fun r => (W'.chiDual r + changeFormB (W := W') b r).1))
          P.orientation P.boundaryOrientation l :=
      feynmanState_withForms_congr (G := W.gaugeData) V
        (hη.trans (congrArg (fun θ => W.propagator + θ + firstSum W a' W.chiDual +
          secondSum W (fun r => W.chi r + changeFormA a' r) b) (one_smul ℝ dν).symm))
        (funext fun r => (ha r).trans (by rw [← hchange r]; rfl))
        (funext hb) l
    rw [e]
    abel

end IsComplexForms

end QuantisationTheory.BVBFV

end
