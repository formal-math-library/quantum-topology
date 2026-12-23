/-
The states of two families of representatives differing by exact forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Path
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ContractionProperties
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Derivative
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Leaves
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.MasterForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Replaced
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.NegligibleShift
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SameForms

/-!
# A change of the representatives of one side is exact

For test forms on one side, the spaces with representatives `χ + s · dβ` and propagators
`η - s · μ` have one master operator and exact velocities of their states; so the states at `s = 1`
and that of the space itself differ by a value of the master operator.

## Main definitions

* `QuantisationTheory.BVBFV.moveLeaves`: the spaces along the change.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_moveLeaves`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
  (hW : ∀ r s, W.differential r s = 0) (hside : ∀ t t', inA t = inA t')

include htarget hβ hβ0 hW hside in
/-- The change of the kernel along the change of representatives. -/
theorem extDeriv_leafEdge_smul (s : ℝ) (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((-s) • leafEdge W (hp := hp) (β := β) target htarget) x w =
      ∑ r, (-1) ^ (n + (n + 1) * W.deg r) *
        (crossValue ((W.chi r + s • leafA W (hp := hp) target htarget hβ hβ0 r).1 x.1)
            ((W.chiDual r + s • leafB W (hp := hp) target htarget hβ hβ0 r).1 x.2) w -
          crossValue ((W.chi r).1 x.1) ((W.chiDual r).1 x.2) w) := by
  classical
  rw [Manifold.extDeriv_smul]
  refine (congrArg ((-s) * ·) (extDeriv_leafEdge W target htarget hβ hβ0 hW x w)).trans ?_
  rw [neg_mul_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_left_comm]
  refine congrArg (_ * ·) ?_
  have hdeg : W.deg r + (n + 1 - W.deg r) = n + 1 := by have := W.deg_le r; omega
  have hcross : leafA W (hp := hp) target htarget hβ hβ0 r = 0 ∨
      leafB W (hp := hp) target htarget hβ hβ0 r = 0 := by
    by_cases h : ∃ t, inA t = true
    · obtain ⟨t, ht⟩ := h
      refine Or.inl (Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => ?_))
      refine (leafA_apply W target htarget hβ hβ0 r y v).trans (Finset.sum_eq_zero fun t' ht' => ?_)
      simp [hside t' t, ht] at ht'
    · refine Or.inr (Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => ?_))
      refine (leafB_apply W target htarget hβ hβ0 r y v).trans (Finset.sum_eq_zero fun t' ht' => ?_)
      exact absurd ⟨t', by simpa using (Finset.mem_filter.1 ht').2.2⟩ h
  set a := (W.chi r).1
  set b := (W.chiDual r).1
  set da := (leafA W (hp := hp) target htarget hβ hβ0 r).1
  set db := (leafB W (hp := hp) target htarget hβ hβ0 r).1
  show s * (crossValue (da x.1) (b x.2) w + crossValue (a x.1) (db x.2) w) =
    crossValue ((a + s • da) x.1) ((b + s • db) x.2) w - crossValue (a x.1) (b x.2) w
  rw [← crossLeft_apply hdeg (a + s • da) (b + s • db) x w, map_add, map_smul,
    crossLeft_apply, crossLeft_apply, ← crossRight_apply hdeg a (b + s • db) x w,
    ← crossRight_apply hdeg da (b + s • db) x w, map_add, map_smul, map_add, map_smul,
    crossRight_apply, crossRight_apply, crossRight_apply, crossRight_apply]
  have hzero : crossValue (da x.1) (db x.2) w = 0 := by
    rcases hcross with h | h
    · rw [show da = 0 from congrArg Subtype.val h, ← crossLeft_apply hdeg, map_zero]
    · rw [show db = 0 from congrArg Subtype.val h, ← crossRight_apply hdeg, map_zero]
  simp only [smul_eq_mul, hzero]
  ring

/-- **The spaces along the change of representatives.** -/
@[reducible]
def moveLeaves (s : ℝ) : ResidualSpace P :=
  moveRepresentatives W (fun r => s • leafA W (hp := hp) target htarget hβ hβ0 r)
    (fun r => s • leafB W (hp := hp) target htarget hβ hβ0 r) hW
    (fun r => Submodule.smul_mem _ s (leafA_exact W target htarget hβ hβ0 r))
    (fun r => Submodule.smul_mem _ s (leafB_exact W target htarget hβ hβ0 r))
    ((-s) • leafEdge W (hp := hp) (β := β) target htarget)
    ((isSmoothForm_leafEdge W target htarget hβ).const_smul _)
    (fun z hz y u w => (congrArg ((-s) • ·)
      (leafEdge_aPart W target htarget hβ hβ0 z hz y u w)).trans (smul_zero _))
    (fun z hz x u w => (congrArg ((-s) • ·)
      (leafEdge_bPart W target htarget hβ hβ0 z hz x u w)).trans (smul_zero _))
    (extDeriv_leafEdge_smul W target htarget hβ hβ0 hW hside s)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The window of the primitives along the change. -/
def leafWindow (V : Interaction n P.M ι) (l : List (W.gaugeData.variables ι).Point) (K : ℕ) :
    Finset ℤ :=
  ((replacedLists (primitiveField W (β := β) (hp := hp) target htarget ι)
    (l.map (includeResidual W inA hp β))).toFinset.biUnion fun m =>
      stateWindow V (withTests W inA hp β) m K).image fun e => e - 1

omit [DecidableEq ι] in
/-- The spaces have one master operator. -/
theorem masterOperator_moveLeaves (V : Interaction n P.M ι) (s : ℝ)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    masterOperator V (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside s).gaugeData
        P.boundaryOrientation F =
      masterOperator V W.gaugeData P.boundaryOrientation F := by
  refine (masterOperator_withForms_eq (G := W.gaugeData)
    (W.propagator + (-s) • leafEdge W (hp := hp) (β := β) target htarget)
    (fun r => (W.chi r + s • leafA W (hp := hp) target htarget hβ hβ0 r).1)
    (fun r => (W.chiDual r + s • leafB W (hp := hp) target htarget hβ hβ0 r).1)
    P.boundaryOrientation F).trans ?_
  refine masterOperator_withEta_of_negligible (G := W.gaugeData) (η := W.propagator)
    (η' := W.propagator + (-s) • leafEdge W (hp := hp) (β := β) target htarget) rfl
    W.smooth_propagator
    (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside s).smooth_propagator (fun y => ?_)
    P.boundaryOrientation F
  rw [add_sub_cancel_left]
  exact isNegligibleAt_of_boundaryConditions
    ((isSmoothForm_leafEdge W target htarget hβ).const_smul _)
    (fun z hz y u w => (congrArg ((-s) • ·)
      (leafEdge_aPart W target htarget hβ hβ0 z hz y u w)).trans (smul_zero _))
    (fun z hz x u w => (congrArg ((-s) • ·)
      (leafEdge_bPart W target htarget hβ hβ0 z hz x u w)).trans (smul_zero _)) y

variable (hn : n ≠ 0) {V : Interaction n P.M ι} (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : ∀ s, HiddenFacesVanish V
    (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside s).gaugeData)

omit [Fintype ι] [DecidableEq ι] in
include hβ in
/-- **The scaled primitive** is formal, symmetric in the letters, of degree `-1`, with its powers
of `ħ` in the window. -/
theorem leafPrimitive_properties (V : Interaction n P.M ι) (a : ℂ) (s : ℝ) :
    let ξ : List (W.gaugeData.variables ι).Point → StateRing :=
      constantCoefficient a (-1) • leafPrimitive
        (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside s) (β := β) (hp := hp) target
        htarget V
    ξ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧ IsWordSymmetric W.gaugeData ξ ∧
      HasDegree (-1) ξ ∧ HasWindow (leafWindow W (hp := hp) (β := β) target htarget V) ξ := by
  classical
  intro ξ
  set W' := moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside s
  set G := withTests W' inA hp β
  set L : GradedMap (G.variables ι) (G.variables ι) 1 :=
    primitiveField W' (β := β) (hp := hp) target htarget ι
  set ψ := feynmanState V G P.orientation P.boundaryOrientation
  have hG : IsStokesGaugeData P G := isStokesGaugeData_withTests W' hβ
  have hψ : ψ ∈ formalFunctionals (G.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  refine ⟨Submodule.smul_mem _ _
      (comp_includeResidual_mem_formalFunctionals W' (derivation_mem L hψ) []),
    fun pre post c u v x y q α => ?_, fun l hl => mul_eq_zero_of_right _ ?_, fun l K e he => ?_⟩
  · show _ * derivation L ψ (List.map _ _) = _ * (_ * derivation L ψ (List.map _ _))
    rw [List.map_append, List.map_cons, List.map_append, List.map_cons, mul_left_comm]
    have hzero : ∀ (z : (W'.gaugeData.variables ι).Point) (b : Bool) (J : { I : List ι // I ≠ [] })
        (k : ℕ), z.1 = Sum.inr (b, J, k) → L.apply (includeResidual W' inA hp β z) = [] := by
      rintro ⟨i, α⟩ b J k rfl
      exact (movesResidual_primitiveField W' target htarget ι).2 _ (by
        simp [includeResidual, CompositeIndex.block?])
    refine congrArg (_ * ·) (derivation_swap L _ (hzero _ c _ q rfl) (hzero _ c _ q rfl) ?_ _ _
      fun pre post => isWordSymmetric_feynmanState V G hG.deg_le P.orientation
        P.boundaryOrientation pre post c u v x y q α)
    cases c <;> simp [GaugeData.variables, compositeSpace, includeResidual]
  · refine hasDegree_derivation L (hasDegree_feynmanState _ _ hG.deg_le) _ ?_
    rw [listDegree_map_includeResidual]
    simpa using hl
  · show (PowerSeries.coeff K (constantCoefficient a (-1) * derivation L ψ _)).coeff e = 0
    rw [coeff_constantCoefficient_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (e + 1) fun m _ => by omega]
    refine mul_eq_zero_of_right _ (map_derivation_eq_zero
      (AddMonoidHom.mk' (seriesCoefficient K (e + 1))
        (isLinearMap_seriesCoefficient K (e + 1)).map_add)
      L _ fun m hm => seriesCoefficient_feynmanState_eq_zero fun h => he ?_)
    have el : l.map (includeResidual W' inA hp β) = l.map (includeResidual W inA hp β) :=
      List.map_congr_left fun x _ => by obtain ⟨⟨d, j, r⟩ | c, v⟩ := x <;> rfl
    have hext : ∀ {A : GradedSpace.{0}} (L₁ L₂ : GradedMap A A 1),
        L₁.components = L₂.components → L₁ = L₂ := by
      rintro A ⟨⟩ ⟨⟩ rfl
      rfl
    have eL : L = primitiveField W (β := β) (hp := hp) target htarget ι :=
      hext (A := G.variables ι) _ _ (funext fun i => by
        rcases i with ⟨_ | _, j, r | te⟩ | c <;> rfl)
    refine Finset.mem_image.2 ⟨e + 1, Finset.mem_biUnion.2 ⟨m, List.mem_toFinset.2 ?_, h⟩,
      add_sub_cancel_right e 1⟩
    rw [el, eL] at hm
    exact hm

omit [Fintype ι] [DecidableEq ι] in
/-- The state at `s` in terms of the space at `t`. -/
theorem feynmanState_moveLeaves_shift (V : Interaction n P.M ι) (s t : ℝ)
    (l : List (W.gaugeData.variables ι).Point) :
    feynmanState V (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside s).gaugeData
        P.orientation P.boundaryOrientation l =
      feynmanState V
        ((moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t).gaugeData.withForms
          ((moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t).propagator +
            -(s - t) • leafEdge W (hp := hp) (β := β) target htarget)
          (fun r => (W.chi r + (t + (s - t)) • leafA W (hp := hp) target htarget hβ hβ0 r).1)
          (fun r => (W.chiDual r + (t + (s - t)) • leafB W (hp := hp) target htarget hβ hβ0 r).1))
        P.orientation P.boundaryOrientation l :=
  feynmanState_withForms_congr (G := W.gaugeData) V
    (show W.propagator + (-s) • leafEdge W (hp := hp) (β := β) target htarget =
        W.propagator + (-t) • leafEdge W (hp := hp) (β := β) target htarget +
          -(s - t) • leafEdge W (hp := hp) (β := β) target htarget by
      rw [add_assoc, ← add_smul]
      congr 2
      ring)
    (funext fun r => by rw [add_sub_cancel]) (funext fun r => by rw [add_sub_cancel]) l

/-- The products are those of the moved space. -/
theorem leafEdge_moveLeaves (t : ℝ) (q : P.M × P.M)
    (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    leafEdge W (hp := hp) (β := β) target htarget q u = ∑ i, (leafPairSign n p inA i : ℝ) *
      (-1) ^ ((withTests (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) inA hp β).deg
        (leafPairLeft (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) target i) + 1) *
      crossValue
        ((withTests (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) inA hp β).chi
          (leafPairLeft (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) target i) q.1)
        ((withTests (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) inA hp β).chiDual
          (leafPairRight (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) target i) q.2)
        u := by
  classical
  refine (leafEdge_apply W target htarget q u).trans (Finset.sum_congr rfl fun i _ => ?_)
  cases hb : inA i
  · have el : (leafPairLeft W target i : (withTests W inA hp β).Res) = Sum.inr (i, false) :=
      congrArg (cond · _ _) hb
    have er : (leafPairRight W target i : (withTests W inA hp β).Res) = Sum.inl (target i) :=
      congrArg (cond · _ _) hb
    have el' : (leafPairLeft (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) target i :
        (withTests (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) inA hp β).Res) =
          Sum.inr (i, false) := congrArg (cond · _ _) hb
    have er' : (leafPairRight (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) target i :
        (withTests (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) inA hp β).Res) =
          Sum.inl (target i) := congrArg (cond · _ _) hb
    rw [el, er, el', er']
    have hz : leafB W (hp := hp) target htarget hβ hβ0 (target i) = 0 :=
      Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v =>
        (leafB_apply W target htarget hβ hβ0 (target i) y v).trans
          (Finset.sum_eq_zero fun j hj => by simp [hside j i, hb] at hj))
    show _ = _ * crossValue _
      ((W.chiDual (target i) + t • leafB W (hp := hp) target htarget hβ hβ0 (target i)).1 q.2) u
    rw [hz, smul_zero, add_zero]
    rfl
  · have el : (leafPairLeft W target i : (withTests W inA hp β).Res) = Sum.inl (target i) :=
      congrArg (cond · _ _) hb
    have er : (leafPairRight W target i : (withTests W inA hp β).Res) = Sum.inr (i, false) :=
      congrArg (cond · _ _) hb
    have el' : (leafPairLeft (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) target i :
        (withTests (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) inA hp β).Res) =
          Sum.inl (target i) := congrArg (cond · _ _) hb
    have er' : (leafPairRight (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) target i :
        (withTests (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t) inA hp β).Res) =
          Sum.inr (i, false) := congrArg (cond · _ _) hb
    rw [el, er, el', er']
    have hz : leafA W (hp := hp) target htarget hβ hβ0 (target i) = 0 :=
      Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v =>
        (leafA_apply W target htarget hβ hβ0 (target i) y v).trans
          (Finset.sum_eq_zero fun j hj => by simp [hside j i, hb] at hj))
    show _ = _ * crossValue
      ((W.chi (target i) + t • leafA W (hp := hp) target htarget hβ hβ0 (target i)).1 q.1) _ u
    rw [hz, smul_zero, add_zero]
    rfl

include hn hcme hV hhidden in
/-- **A change of the representatives of one side is exact.** -/
theorem exists_primitive_moveLeaves :
    ∃ ζ : List (W.gaugeData.variables ι).Point → StateRing,
      ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
        IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧
        ∀ l, masterOperator V W.gaugeData P.boundaryOrientation ζ l =
          feynmanState V (moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside 1).gaugeData
              P.orientation P.boundaryOrientation l -
            feynmanState V W.gaugeData P.orientation P.boundaryOrientation l := by
  let a : ℂ := ((-1) ^ (n + 1) * Complex.I)⁻¹
  let W' := fun t => moveLeaves W (hp := hp) target htarget hβ hβ0 hW hside t
  refine Exists.elim (exists_primitive_of_hasDerivAt V W.gaugeData
    P.boundaryOrientation hn (R := fun _ _ => 0) (fun _ => IsFiniteLinear.zero)
    (leafWindow W (hp := hp) (β := β) target htarget V)
    (ξ := fun t => constantCoefficient a (-1) •
      leafPrimitive (W' t) (β := β) (hp := hp) target htarget V)
    (y := fun t => feynmanState V (W' t).gaugeData P.orientation P.boundaryOrientation)
    (fun t => leafPrimitive_properties W target htarget hβ hβ0 hW hside V a t)
    fun t l K e => ?_) fun ζ ⟨h₁, h₂, h₃, _, h₅⟩ =>
      ⟨ζ, h₁, h₂, h₃, fun l => ((add_zero _).symm.trans (h₅ l)).trans (congrArg₂ (· - ·) rfl
        (feynmanState_withForms_congr (G := W.gaugeData) V
          (show W.propagator + (-(0 : ℝ)) • leafEdge W (hp := hp) (β := β) target htarget =
            W.propagator by rw [neg_zero, zero_smul, add_zero])
          (funext fun r => show (W.chi r + (0 : ℝ) •
            leafA W (hp := hp) target htarget hβ hβ0 r).1 = (W.chi r).1 by
            rw [zero_smul, add_zero])
          (funext fun r => show (W.chiDual r + (0 : ℝ) •
            leafB W (hp := hp) target htarget hβ hβ0 r).1 = (W.chiDual r).1 by
            rw [zero_smul, add_zero]) l))⟩
  rw [add_zero]
  have h := hasDerivAt_state_leafShift (W' t) (hp := hp) (β := β) target htarget hn hcme hV
    (hhidden t) hβ hβ0 hW (isSmoothForm_leafEdge W (hp := hp) target htarget hβ) ?_
    (chiS := fun u r => (W.chi r + (t + u) • leafA W (hp := hp) target htarget hβ hβ0 r).1)
    (chiDualS := fun u r => (W.chiDual r + (t + u) • leafB W (hp := hp) target htarget hβ hβ0 r).1)
    ?_ ?_ K e l
  · have h' : HasDerivAt _ _ (t - t) := (sub_self t).symm ▸ h
    refine ((h'.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · exact congrArg (seriesCoefficient K e)
        (feynmanState_moveLeaves_shift W target htarget hβ hβ0 hW hside V s t l)
    · exact congrArg (seriesCoefficient K e) (congrFun
        (masterOperator_moveLeaves W target htarget hβ hβ0 hW hside V t _) l)
  · exact leafEdge_moveLeaves W target htarget hβ hβ0 hW hside t
  · intro u r x w
    show (W.chi r).1 x w + (t + u) * (leafA W (hp := hp) target htarget hβ hβ0 r).1 x w =
      (W.chi r).1 x w + t * (leafA W (hp := hp) target htarget hβ hβ0 r).1 x w + u * _
    rw [leafA_apply, add_mul, ← add_assoc]
    rfl
  · intro u r x w
    show (W.chiDual r).1 x w + (t + u) * (leafB W (hp := hp) target htarget hβ hβ0 r).1 x w =
      (W.chiDual r).1 x w + t * (leafB W (hp := hp) target htarget hβ hβ0 r).1 x w + u * _
    rw [leafB_apply, add_mul, ← add_assoc]
    rfl

end QuantisationTheory.BVBFV
