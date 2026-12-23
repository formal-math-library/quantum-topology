/-
Fields which are carried between two three-manifolds whose metrics move.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SliceChange
import Canon.Lemmas.MonopoleFloer.Signs.ExchangedCores
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.TermFamilies

/-!
# Carried fields while the metrics move

Open sets of two three-manifolds are identified.  Fields are carried from one of them to the other
one and multiplied by linear maps.  If the metrics of both manifolds move together, this operator
stays the same.  Its commutator with the linearised monopole equations over the cylinders depends
continuously on the metrics and on the linear maps.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.arrowCongr_carryTerm`: the operator stays the same.
* `FurtherProofs.MonopoleKnot.DataPath.exists_hasCommutator_coreTerm`: **its commutator**, for
  finitely many cores which are exchanged.
* `FurtherProofs.MonopoleKnot.DataPath.exists_hasCommutator_fieldTerm`: the case of one manifold.
-/

open Manifold Set UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem arrowCongr_eq_of_coe {S H₂ H₃ H₄ : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [NormedAddCommGroup H₃]
    [NormedSpace ℝ H₃] [NormedAddCommGroup H₄] [NormedSpace ℝ H₄] {A : Completion S ≃L[ℝ] H₃}
    {B : H₂ ≃L[ℝ] H₄} {X : Completion S →L[ℝ] H₂} {X' : H₃ →L[ℝ] H₄}
    (h : ∀ x : S, B (X x) = X' (A x)) : A.arrowCongr B X = X' := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := A.surjective x
  rw [ContinuousLinearEquiv.arrowCongr_apply, A.symm_apply_apply]
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => exact h x

section Abstract

variable {H₁ H₂ H₃ H₁' H₂' H₃' : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [NormedAddCommGroup H₃] [NormedSpace ℝ H₃]
  [NormedAddCommGroup H₁'] [NormedSpace ℝ H₁'] [NormedAddCommGroup H₂'] [NormedSpace ℝ H₂']
  [NormedAddCommGroup H₃'] [NormedSpace ℝ H₃']

private theorem arrowCongr_arrowCongr {A : H₁ ≃L[ℝ] H₂} {B : H₂ ≃L[ℝ] H₃} {C : H₁ ≃L[ℝ] H₃}
    {A' : H₁' ≃L[ℝ] H₂'} {B' : H₂' ≃L[ℝ] H₃'} {C' : H₁' ≃L[ℝ] H₃'} (h : ∀ x, B (A x) = C x)
    (h' : ∀ x, B' (A' x) = C' x) (X : H₁ →L[ℝ] H₁') :
    B.arrowCongr B' (A.arrowCongr A' X) = C.arrowCongr C' X := by
  obtain rfl : A.trans B = C := ContinuousLinearEquiv.ext (funext h)
  obtain rfl : A'.trans B' = C' := ContinuousLinearEquiv.ext (funext h')
  rfl

private theorem arrowCongr_add_sub (A : H₁ ≃L[ℝ] H₂) (B : H₁' ≃L[ℝ] H₂') (X T : H₁ →L[ℝ] H₁')
    (β : H₁ →L[ℝ] H₁) (β' : H₁' →L[ℝ] H₁') : A.arrowCongr B (X + β' ∘L T - T ∘L β) =
      A.arrowCongr B X + B.arrowCongr B β' ∘L A.arrowCongr B T -
        A.arrowCongr B T ∘L A.arrowCongr A β := by
  ext x
  simp

private theorem arrowCongr_sum_sum {ι : Type*} [Fintype ι] {A : H₁ ≃L[ℝ] H₂} {B : H₁' ≃L[ℝ] H₂'}
    {X : ι → ι → H₁ →L[ℝ] H₁'} {X' : ι → ι → H₂ →L[ℝ] H₂'}
    (h : ∀ k i, A.arrowCongr B (X k i) = X' k i) :
    A.arrowCongr B (∑ k, ∑ i, X k i) = ∑ k, ∑ i, X' k i := by
  simp only [map_sum, h]

end Abstract

namespace SliceDatum

variable {D D' : SliceDatum} {j : OpenPartialHomeomorph D'.Slice D.Slice}
  (hj : IsFrameIdentification D'.frame D.frame j) {A B : D'.Slice → SpinorPair →L[ℝ] SpinorPair}
  (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) (hAj : tsupport A ⊆ j.source)
  (hB : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ B) (hBj : tsupport B ⊆ j.source)

/-- Carried fields depend continuously on the linear maps. -/
theorem norm_carryTerm_sub_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖A y - B y‖ ≤ C) :
    ‖carryTerm hj hA hAj - carryTerm hj hB hBj‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih s =>
    obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective s
    have h1 : tsupport (A - B) ⊆ j.source := (tsupport_sub A B).trans (union_subset hAj hBj)
    have h2 : carryTerm hj hA hAj (D.sectionEquiv v) - carryTerm hj hB hBj (D.sectionEquiv v) =
        D'.sectionEquiv (FrameFields.carry (he' := D'.isLocalFrameOn) hj (hA.sub hB) h1 v) := by
      rw [carryTerm_coe, carryTerm_coe, ← Completion.coe_sub, ← map_sub]
      rfl
    rw [sub_apply, h2, Completion.norm_coe, Completion.norm_coe, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.le_of_opNorm_le _ (FrameFields.norm_carry_le hj _ h1 hC0 hC) v

/-- The commutator depends on the linear maps near each point only. -/
private theorem carriedDefect_congr {y : D'.Slice} (h : A =ᶠ[𝓝 y] B) :
    carriedDefect D D' j A y = carriedDefect D D' j B y := by
  change ∑ i, sliceSymbol i ∘L frameDeriv D'.frame i A y + _ ∘L A y - A y ∘L _ =
    ∑ i, sliceSymbol i ∘L frameDeriv D'.frame i B y + _ ∘L B y - B y ∘L _
  rw [h.eq_of_nhds]
  simp only [frameDeriv_eq_of_eventuallyEq h]

private theorem carriedDefect_zero {y : D'.Slice} : carriedDefect D D' j 0 y = 0 := by
  change ∑ i, sliceSymbol i ∘L frameDeriv D'.frame i 0 y + _ ∘L 0 - 0 ∘L _ = 0
  have h1 (i : Fin 3) : frameDeriv D'.frame i (0 : D'.Slice → SpinorPair →L[ℝ] SpinorPair) y =
      0 := by
    change mfderiv (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) (fun _ => 0) y (D'.frame i y) = 0
    rw [mfderiv_const]
    rfl
  simp [h1]

/-- Multiplication with a smooth field of linear maps carries the fields of a slice to itself. -/
theorem fieldTerm_eq_carryTerm {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hK : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K)
    (hj : IsFrameIdentification D.frame D.frame (.refl D.Slice)) :
    D.fieldTerm K = carryTerm hj hK (subset_univ _) := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective x
    exact (fieldTerm_coe fun _ => rfl).trans (carryTerm_coe hj hK (subset_univ _) v).symm

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P P' : DataPath Y V)

/-- Smooth sections for two metrics are the same functions. -/
private theorem sliceChange_sectionEquiv {s t : V}
    {v : FrameFields (P.datum s).isLocalFrameOn SpinorPair}
    {w : FrameFields (P.datum t).isLocalFrameOn SpinorPair} (h : ⇑v = ⇑w) :
    P.sliceChange s t ((P.datum s).sectionEquiv v) =
      ((P.datum t).sectionEquiv w : Completion (SmoothSection (P.datum t).pairs)) := by
  refine P.sliceChange_coe fun y => ?_
  have h1 := congrFun (congrFun (congrArg DFunLike.coe (P.pathEquiv_datum (Q := P) rfl s t))
    (fun _ => (extendedSection.symm ⇑w).1, fun _ => (extendedSection.symm ⇑w).2)) (0, y)
  exact (congrArg slicePair h1).symm.trans (congrArg (fun v => (P.datum s).toSection
    (extendedSection.symm v) y) h.symm)

/-- The terms of order zero of the linearised monopole equations are smooth in the parameter. -/
private theorem contMDiff_sliceTerm_datum :
    ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun p : V × Y =>
      sliceTerm (P.datum p.1).field 0 (P.isLocalFrameOn p.1) p.2 := by
  refine contMDiff_sliceTerm_family (P.isLocalFrameOn 0) P.isLocalFrameOn
    (P.contMDiff_frameMatrix 0) (u := fun t => (P.datum t).field) ?_
  refine ((SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero).comp contMDiff_snd).congr fun p => ?_
  exact (P.direction_datum p.1 p.2).trans (P.direction_datum 0 p.2).symm

/-- A family of operators between sections is continuous if this is seen near each point. -/
private theorem continuous_arrowCongr {Z : Type*} [TopologicalSpace Z] {s : Z → V}
    {X : ∀ z, Completion (SmoothSection (P.datum (s z)).pairs) →L[ℝ]
      Completion (SmoothSection (P'.datum (s z)).pairs)}
    (h : ∀ w, ContinuousAt (fun z => (P.sliceChange (s z) (s w)).arrowCongr
      (P'.sliceChange (s z) (s w)) (X z)) w) (t : V) :
    Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P'.sliceChange (s z) t) (X z) :=
  continuous_iff_continuousAt.2 fun w => (((P.sliceChange (s w) t).arrowCongr
    (P'.sliceChange (s w) t)).continuous.continuousAt.comp (h w)).congr (.of_forall fun z =>
      arrowCongr_arrowCongr (P.sliceChange_sliceChange (s z) (s w) t)
        (P'.sliceChange_sliceChange (s z) (s w) t) (X z))

variable {j : OpenPartialHomeomorph Y Y}

/-- **Carrying fields** does not depend on the metrics. -/
theorem arrowCongr_carryTerm {A : Y → SpinorPair →L[ℝ] SpinorPair}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) (hAj : tsupport A ⊆ j.source)
    {s t : V} (hs : IsFrameIdentification (P'.frame s) (P.frame s) j)
    (ht : IsFrameIdentification (P'.frame t) (P.frame t) j) :
    (P.sliceChange s t).arrowCongr (P'.sliceChange s t)
      (SliceDatum.carryTerm (D := P.datum s) (D' := P'.datum s) hs hA hAj) =
        SliceDatum.carryTerm (D := P.datum t) (D' := P'.datum t) ht hA hAj := by
  refine arrowCongr_eq_of_coe fun x => ?_
  obtain ⟨v, rfl⟩ := (P.datum s).sectionEquiv.surjective x
  let w : FrameFields (P.datum t).isLocalFrameOn SpinorPair := .mk _ ⇑v v.contMDiff
  have h1 := SliceDatum.carryTerm_coe (D := P.datum s) (D' := P'.datum s) hs hA hAj v
  have h2 := SliceDatum.carryTerm_coe (D := P.datum t) (D' := P'.datum t) ht hA hAj w
  have h3 := P.sliceChange_sectionEquiv (v := v) (w := w) rfl
  refine (congrArg (P'.sliceChange s t) h1).trans (Eq.trans ?_ (h2.symm.trans (congrArg _ h3.symm)))
  exact P'.sliceChange_sectionEquiv rfl

variable {Z : Type*} [TopologicalSpace Z] {s : Z → V} (hs : Continuous s)

/-- The fields `A z` of linear maps are a smooth family `F` in the open set `U`, and zero off it. -/
private structure IsPart (s : Z → V) (F : V → Y → SpinorPair →L[ℝ] SpinorPair) (U : Set Y)
    (A : Z → Y → SpinorPair →L[ℝ] SpinorPair) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun p : V × Y =>
    F p.1 p.2
  eventuallyEq (z : Z) {y : Y} (hy : y ∈ U) : A z =ᶠ[𝓝 y] F (s z)
  eventuallyEq_zero (z : Z) {y : Y} (hy : y ∉ U) : A z =ᶠ[𝓝 y] 0

section Part

variable (hj : ∀ z, IsFrameIdentification (P'.frame (s z)) (P.frame (s z)) j)
  {F : V → Y → SpinorPair →L[ℝ] SpinorPair} {U : Set Y} {A : Z → Y → SpinorPair →L[ℝ] SpinorPair}
  (h : IsPart s F U A) (hA : ∀ z, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (A z))
  (hAj : ∀ z, tsupport (A z) ⊆ j.source)

include h hs in
/-- Carrying fields, for one metric. -/
private theorem continuous_carryTerm (w : Z) : Continuous fun z =>
    SliceDatum.carryTerm (D := P.datum (s w)) (D' := P'.datum (s w)) (hj w) (hA z) (hAj z) := by
  let G : C(V, C(Y, SpinorPair →L[ℝ] SpinorPair)) := ContinuousMap.curry ⟨_, h.contMDiff.continuous⟩
  refine continuous_iff_continuousAt.2 fun r => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun z => ‖G (s z) - G (s r)‖) (fun _ => norm_nonneg _)
    (fun z => SliceDatum.norm_carryTerm_sub_le _ _ _ _ _ (norm_nonneg _) fun (y : Y) => ?_) ?_
  · by_cases hy : y ∈ U
    · rw [(h.eventuallyEq z hy).eq_of_nhds, (h.eventuallyEq r hy).eq_of_nhds]
      exact (G (s z) - G (s r)).norm_coe_le_norm y
    · rw [(h.eventuallyEq_zero z hy).eq_of_nhds, (h.eventuallyEq_zero r hy).eq_of_nhds, sub_self,
        norm_zero]
      exact norm_nonneg _
  · have h2 : Continuous fun z => ‖G (s z) - G (s r)‖ := by fun_prop
    simpa using h2.tendsto r

include h hs in
private theorem continuous_carryTerm_carriedDefect (w : Z) : Continuous fun z =>
    SliceDatum.carryTerm (D := P.datum (s w)) (D' := P'.datum (s w)) (hj w)
      (SliceDatum.contMDiff_carriedDefect (D := P.datum (s z)) (D' := P'.datum (s z)) (hj z) (hA z)
        (hAj z)) (SliceDatum.tsupport_carriedDefect_subset (hAj z)) := by
  have h1 : Continuous fun p : V × Y =>
      ∑ i, sliceSymbol i ∘L frameDeriv (P'.frame p.1) i (F p.1) p.2 +
        sliceTerm (P'.datum p.1).field 0 (P'.isLocalFrameOn p.1) p.2 ∘L F p.1 p.2 :=
    (continuous_finsetSum _ fun i _ => continuous_const.clm_comp
      (SeibergWitten.contMDiff_frameDeriv_family' (P'.isLocalFrameOn 0) (P'.contMDiff_frameMatrix 0)
        i h.contMDiff).continuous).add
      (P'.contMDiff_sliceTerm_datum.continuous.clm_comp h.contMDiff.continuous)
  let F₁ : C(V, C(Y, SpinorPair →L[ℝ] SpinorPair)) := ContinuousMap.curry ⟨_, h1⟩
  let F₀ : C(V, C(Y, SpinorPair →L[ℝ] SpinorPair)) :=
    ContinuousMap.curry ⟨_, h.contMDiff.continuous⟩
  let G : C(V, C(Y, SpinorPair →L[ℝ] SpinorPair)) :=
    ContinuousMap.curry ⟨_, P.contMDiff_sliceTerm_datum.continuous⟩
  refine continuous_iff_continuousAt.2 fun r => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  let N (z : Z) : ℝ := ‖F₁ (s z) - F₁ (s r)‖ + (‖F₀ (s z) - F₀ (s r)‖ * ‖G (s z)‖ +
    ‖F₀ (s r)‖ * ‖G (s z) - G (s r)‖)
  refine squeeze_zero (g := N) (fun _ => norm_nonneg _)
    (fun z => SliceDatum.norm_carryTerm_sub_le _ _ _ _ _ (by positivity) fun (y : Y) => ?_) ?_
  · by_cases hy : y ∈ U
    · have h2 (z : Z) : SliceDatum.carriedDefect (P.datum (s z)) (P'.datum (s z)) j (A z) y =
          F₁ (s z) y - F₀ (s z) y ∘L G (s z) (j y) :=
        SliceDatum.carriedDefect_congr (D := P.datum (s z)) (D' := P'.datum (s z))
          (h.eventuallyEq z hy)
      have h3 : F₁ (s z) y - F₀ (s z) y ∘L G (s z) (j y) -
          (F₁ (s r) y - F₀ (s r) y ∘L G (s r) (j y)) = (F₁ (s z) - F₁ (s r)) y -
            ((F₀ (s z) - F₀ (s r)) y ∘L G (s z) (j y) +
              F₀ (s r) y ∘L (G (s z) - G (s r)) (j y)) := by
        ext1 p
        simp only [ContinuousMap.sub_apply, _root_.sub_apply,
          _root_.add_apply, ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [h2, h2, h3]
      refine (norm_sub_le _ _).trans (add_le_add ((F₁ (s z) - F₁ (s r)).norm_coe_le_norm y)
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          ((F₀ (s z) - F₀ (s r)).norm_coe_le_norm y) ((G (s z)).norm_coe_le_norm _) (norm_nonneg _)
            (norm_nonneg _))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          ((F₀ (s r)).norm_coe_le_norm y) ((G (s z) - G (s r)).norm_coe_le_norm _) (norm_nonneg _)
            (norm_nonneg _))
    · have h2 (z : Z) : SliceDatum.carriedDefect (P.datum (s z)) (P'.datum (s z)) j (A z) y = 0 :=
        (SliceDatum.carriedDefect_congr (D := P.datum (s z)) (D' := P'.datum (s z))
          (h.eventuallyEq_zero z hy)).trans SliceDatum.carriedDefect_zero
      rw [h2, h2, sub_self, norm_zero]
      positivity
  · have h2 : Continuous N := by fun_prop
    simpa [N] using h2.tendsto r

include h hs in
/-- Carrying fields by linear maps which depend continuously on the data. -/
private theorem continuous_arrowCongr_carryTerm (t : V) : Continuous fun z =>
    (P.sliceChange (s z) t).arrowCongr (P'.sliceChange (s z) t)
      (SliceDatum.carryTerm (D := P.datum (s z)) (D' := P'.datum (s z)) (hj z) (hA z) (hAj z)) :=
  P.continuous_arrowCongr P' (fun w =>
    (P.continuous_carryTerm P' hs hj h hA hAj w).continuousAt.congr
      (.of_forall fun z => (P.arrowCongr_carryTerm P' _ _ (hj z) (hj w)).symm)) t

include h hs in
private theorem continuous_arrowCongr_carriedDefect (t : V) : Continuous fun z =>
    (P.sliceChange (s z) t).arrowCongr (P'.sliceChange (s z) t) (SliceDatum.carryTerm
      (D := P.datum (s z)) (D' := P'.datum (s z)) (hj z) (SliceDatum.contMDiff_carriedDefect
        (D := P.datum (s z)) (D' := P'.datum (s z)) (hj z) (hA z) (hAj z))
          (SliceDatum.tsupport_carriedDefect_subset (hAj z))) :=
  P.continuous_arrowCongr P' (fun w =>
    (P.continuous_carryTerm_carriedDefect P' hs hj h hA hAj w).continuousAt.congr
      (.of_forall fun z => (P.arrowCongr_carryTerm P' _ _ (hj z) (hj w)).symm)) t

include h hs in
/-- **The commutators** with the Green operators depend continuously on the data. -/
private theorem exists_hasCommutator_carryTerm
    (hAσ : ∀ z i y p, A z y (sliceSymbol i p) = sliceSymbol i (A z y p)) (t : V)
    {β : ∀ z, (P.datum (s z)).ZeroTerm} {β' : ∀ z, (P'.datum (s z)).ZeroTerm}
    (hβ : Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t) (β z))
    (hβ' : Continuous fun z =>
      (P'.sliceChange (s z) t).arrowCongr (P'.sliceChange (s z) t) (β' z))
    (hi : ∀ z, ((P.datum (s z)).line (.const ℝ (β z))).IsInvertible)
    (hi' : ∀ z, ((P'.datum (s z)).line (.const ℝ (β' z))).IsInvertible) :
    ∃ X : ∀ z, Completion (SmoothSection (P.datum (s z)).pairs) →L[ℝ]
        Completion (SmoothSection (P'.datum (s z)).pairs),
      (∀ z, HasCommutator ((P.datum (s z)).green (β z)) ((P'.datum (s z)).green (β' z))
        (SliceDatum.carryTerm (D := P.datum (s z)) (D' := P'.datum (s z)) (hj z) (hA z) (hAj z))
          (X z)) ∧
      Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P'.sliceChange (s z) t) (X z) := by
  refine ⟨_, fun z => SliceDatum.hasCommutator_green (D := P.datum (s z)) (D' := P'.datum (s z))
    (hj z) (hA z) (hAj z) (hAσ z) (hi z) (hi' z), ?_⟩
  have h1 := P.continuous_arrowCongr_carryTerm P' hs hj h hA hAj t
  exact (((P.continuous_arrowCongr_carriedDefect P' hs hj h hA hAj t).add (hβ'.clm_comp h1)).sub
    (h1.clm_comp hβ)).congr fun z => (arrowCongr_add_sub _ _ _ _ _ _).symm

end Part

section Cores

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
  {H H' : ι → OpenPartialHomeomorph X Y} {B : Matrix ι ι ℝ}

/-- **The fields in cores** which are exchanged do not depend on the metrics. -/
theorem arrowCongr_coreTerm {χ χ' : Y → ℝ} {s t : V}
    (h : SliceDatum.AreCores (P.datum s) (P'.datum s) H H' B χ χ')
    (h' : SliceDatum.AreCores (P.datum t) (P'.datum t) H H' B χ χ') :
    (P.sliceChange s t).arrowCongr (P'.sliceChange s t) h.coreTerm = h'.coreTerm := by
  refine arrowCongr_sum_sum fun k i => ?_
  by_cases hB : B k i = 0
  · exact (congrArg _ (h.coreEntry_of_eq hB)).trans
      ((map_zero _).trans (h'.coreEntry_of_eq hB).symm)
  · exact (congrArg _ (h.coreEntry_of_ne hB)).trans ((P.arrowCongr_carryTerm P' _ _ _ _).trans
      (h'.coreEntry_of_ne hB).symm)

variable {χ χ' : V → Y → ℝ}
  (h : ∀ z, SliceDatum.AreCores (P.datum (s z)) (P'.datum (s z)) H H' B (χ (s z)) (χ' (s z)))
  (hχ' : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × Y => χ' p.1 p.2)

omit [TopologicalSpace Z] [Fintype ι] in
include h hχ' in
private theorem isPart_coreField (k i : ι) : IsPart s
    (fun v y => (B k i * χ' v y) • ContinuousLinearMap.id ℝ SpinorPair) (H' k).target
      fun z => SliceDatum.AreCores.coreField (B k i) (H' k).target (χ' (s z)) where
  contMDiff := (contMDiff_const.mul hχ').smul contMDiff_const
  eventuallyEq z y hy := by
    filter_upwards [(H' k).open_target.mem_nhds hy] with x hx
    rw [SliceDatum.AreCores.coreField, indicator_of_mem hx]
  eventuallyEq_zero z y hy := notMem_tsupport_iff_eventuallyEq.1 fun h0 =>
    hy ((h z).tsupport_coreField_subset (B k i) k i h0).1

include hs h hχ' in
/-- The fields in cores which are exchanged, carried to one metric. -/
theorem continuous_coreTerm (t : V) : Continuous fun z =>
    (P.sliceChange (s z) t).arrowCongr (P'.sliceChange (s z) t) (h z).coreTerm := by
  have h2 (k i : ι) : Continuous fun z => (P.sliceChange (s z) t).arrowCongr
      (P'.sliceChange (s z) t) ((h z).coreEntry k i) := by
    by_cases hB : B k i = 0
    · exact continuous_const.congr fun z =>
        ((congrArg _ ((h z).coreEntry_of_eq hB)).trans (map_zero _)).symm
    · exact (P.continuous_arrowCongr_carryTerm P' (j := (H' k).symm.trans (H i)) hs
        (fun z => (h z).isFrameIdentification hB) (isPart_coreField P P' h hχ' k i)
          (fun z => (h z).contMDiff_coreField (B k i) k)
            (fun z => (h z).tsupport_coreField_subset (B k i) k i) t).congr fun z =>
              congrArg _ ((h z).coreEntry_of_ne hB).symm
  exact (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ => h2 k i).congr
    fun z => (arrowCongr_sum_sum fun _ _ => rfl).symm

include hs hχ' in
/-- **The commutators** with the fields in the cores depend continuously on the data. -/
theorem exists_hasCommutator_coreTerm (t : V)
    {β : ∀ z, (P.datum (s z)).ZeroTerm} {β' : ∀ z, (P'.datum (s z)).ZeroTerm}
    (hβ : Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t) (β z))
    (hβ' : Continuous fun z =>
      (P'.sliceChange (s z) t).arrowCongr (P'.sliceChange (s z) t) (β' z))
    (hi : ∀ z, ((P.datum (s z)).line (.const ℝ (β z))).IsInvertible)
    (hi' : ∀ z, ((P'.datum (s z)).line (.const ℝ (β' z))).IsInvertible) :
    ∃ X : ∀ z, Completion (SmoothSection (P.datum (s z)).pairs) →L[ℝ]
        Completion (SmoothSection (P'.datum (s z)).pairs),
      (∀ z, HasCommutator ((P.datum (s z)).green (β z)) ((P'.datum (s z)).green (β' z))
        (h z).coreTerm (X z)) ∧
      Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P'.sliceChange (s z) t) (X z) := by
  refine ⟨_, fun z => (h z).hasCommutator_coreTerm (hi z) (hi' z), ?_⟩
  have h1 := P.continuous_coreTerm P' hs h hχ' t
  have h2 (k i : ι) : Continuous fun z => (P.sliceChange (s z) t).arrowCongr
      (P'.sliceChange (s z) t) ((h z).entryDefect k i) := by
    by_cases hB : B k i = 0
    · exact continuous_const.congr fun z =>
        ((congrArg _ ((h z).entryDefect_of_eq hB)).trans (map_zero _)).symm
    · exact (P.continuous_arrowCongr_carriedDefect P' (j := (H' k).symm.trans (H i)) hs
        (fun z => (h z).isFrameIdentification hB) (isPart_coreField P P' h hχ' k i)
          (fun z => (h z).contMDiff_coreField (B k i) k)
            (fun z => (h z).tsupport_coreField_subset (B k i) k i) t).congr fun z =>
              congrArg _ ((h z).entryDefect_of_ne hB).symm
  have h3 : Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P'.sliceChange (s z) t)
      (h z).coreDefect := (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
    h2 k i).congr fun z => (arrowCongr_sum_sum fun _ _ => rfl).symm
  exact ((h3.add (hβ'.clm_comp h1)).sub (h1.clm_comp hβ)).congr fun z =>
    (arrowCongr_add_sub _ _ _ _ _ _).symm

end Cores

section Field

omit [ConnectedSpace Y] in
private theorem isFrameIdentification_refl (t : V) :
    IsFrameIdentification (P.frame t) (P.frame t) (.refl Y) := by
  rw [← OpenPartialHomeomorph.ofSet_univ_eq_refl]
  exact .ofSet isOpen_univ

/-- **Multiplication with a field** of linear maps does not depend on the metric. -/
theorem arrowCongr_fieldTerm {K : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hK : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ K) (s t : V) :
    (P.sliceChange s t).arrowCongr (P.sliceChange s t) ((P.datum s).fieldTerm K) =
      (P.datum t).fieldTerm K := by
  have h1 (t : V) := SliceDatum.fieldTerm_eq_carryTerm (D := P.datum t) hK
    (P.isFrameIdentification_refl t)
  exact (congrArg _ (h1 s)).trans ((P.arrowCongr_carryTerm P hK _ _ _).trans (h1 t).symm)

variable {K : V → C(Y, SpinorPair →L[ℝ] SpinorPair)}
  (hK : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun p : V × Y =>
    K p.1 p.2)
include hs hK

/-- Multiplication with fields of linear maps, carried to one metric. -/
theorem continuous_fieldTerm (t : V) : Continuous fun z =>
    (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t)
      ((P.datum (s z)).fieldTerm (K (s z))) := by
  have h0 (v : V) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (K v) :=
    hK.comp (contMDiff_const.prodMk contMDiff_id)
  have hj (z : Z) := P.isFrameIdentification_refl (s z)
  have h1 := P.continuous_arrowCongr_carryTerm P hs hj (F := fun v => K v) (U := univ)
    (A := fun z => K (s z)) ⟨hK, fun z _ _ => .rfl, fun z _ h => (h (mem_univ _)).elim⟩
      (fun z => h0 (s z)) (fun _ => subset_univ _) t
  exact h1.congr fun z => congrArg _ (SliceDatum.fieldTerm_eq_carryTerm (D := P.datum (s z))
    (h0 (s z)) (hj z)).symm

/-- Its commutators with the Green operators depend continuously on the data. -/
theorem exists_hasCommutator_fieldTerm
    (hKσ : ∀ v i y p, K v y (sliceSymbol i p) = sliceSymbol i (K v y p)) (t : V)
    {β : ∀ z, (P.datum (s z)).ZeroTerm}
    (hβ : Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t) (β z))
    (hi : ∀ z, ((P.datum (s z)).line (.const ℝ (β z))).IsInvertible) :
    ∃ X : ∀ z, (P.datum (s z)).ZeroTerm,
      (∀ z, HasCommutator ((P.datum (s z)).green (β z)) ((P.datum (s z)).green (β z))
        ((P.datum (s z)).fieldTerm (K (s z))) (X z)) ∧
      Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t) (X z) := by
  have h0 (v : V) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (K v) :=
    hK.comp (contMDiff_const.prodMk contMDiff_id)
  have hj (z : Z) := P.isFrameIdentification_refl (s z)
  refine (P.exists_hasCommutator_carryTerm P hs hj (F := fun v => K v) (U := univ)
    (A := fun z => K (s z)) ⟨hK, fun z _ _ => .rfl, fun z _ h => (h (mem_univ _)).elim⟩
      (fun z => h0 (s z)) (fun _ => subset_univ _) (fun z => hKσ (s z)) t hβ hβ hi hi).imp
        fun X h => ⟨fun z => ?_, h.2⟩
  rw [SliceDatum.fieldTerm_eq_carryTerm (D := P.datum (s z)) (h0 (s z)) (hj z)]
  exact h.1 z

end Field

end DataPath

end FurtherProofs.MonopoleKnot
