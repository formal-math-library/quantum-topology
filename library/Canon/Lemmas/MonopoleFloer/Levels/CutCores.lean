/-
Cut terms between two metrics, and the fields which are exchanged in the cores.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CarriedFamilies
import Canon.Lemmas.MonopoleFloer.Levels.CutTerms

/-!
# Cores and functions

The cores of two slices are exchanged.  A function which is constant on the cores multiplies the
exchanged fields with its value there.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.coreTerm_comp_cutTerm`: **the exchange of the cores** is
  compatible with the terms between two metrics which are cut off outside the cores.
-/

open ContinuousLinearMap (adjoint)
open Manifold MeasureTheory Set Topology UniformSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

section Abstract

variable {X S S' : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']

/-- Symmetric operators are carried by isometries. -/
private theorem adjoint_eq_of_isometry [CompleteSpace S] (U : X ≃ₗᵢ[ℝ] S) {T : S →L[ℝ] S}
    {T₀ : X → X} (h : ∀ x, T (U x) = U (T₀ x)) (h₀ : ∀ x y, ⟪T₀ x, y⟫ = ⟪x, T₀ y⟫) :
    adjoint T = T := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  obtain ⟨x, rfl⟩ := U.surjective x
  obtain ⟨y, rfl⟩ := U.surjective y
  rw [h, h, U.inner_map_map, U.inner_map_map, h₀]

/-- Products with the adjoint of an operator. -/
private theorem comp_eq_smul_of_adjoint [CompleteSpace S] [CompleteSpace S'] {A : S →L[ℝ] S'}
    {A' : S' →L[ℝ] S} (hA : adjoint A = A') {T : S →L[ℝ] S} (hT : adjoint T = T) {a : ℝ}
    (h : T ∘L A' = a • A') : A ∘L T = a • A := by
  subst hA
  simpa [ContinuousLinearMap.adjoint_comp, hT] using congrArg adjoint h

private theorem coe_map_smul (U : X ≃ₗᵢ[ℝ] S) (a : ℝ) (x : X) :
    ((U (a • x) : S) : Completion S) = a • (U x : Completion S) := by
  rw [map_smul, Completion.coe_smul]

/-- Operators which are determined by a dense set of sections. -/
private theorem ext_of_surjective {T T' : Completion S →L[ℝ] S'} (U : X ≃ₗᵢ[ℝ] S)
    (h : ∀ x, T (U x) = T' (U x)) : T = T' :=
  ContinuousLinearMap.ext fun x => Completion.induction_on x
    (isClosed_eq T.continuous T'.continuous) fun x => by
      obtain ⟨x, rfl⟩ := U.surjective x
      exact h x

/-- Operators which correspond to each other. -/
private theorem comp_eq_of_arrowCongr {Z Z' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] {U : X ≃L[ℝ] S} {U' : Z ≃L[ℝ] Z'} {T : X →L[ℝ] Z}
    {T' : S →L[ℝ] Z'} (h : U.arrowCongr U' T = T') {F : S →L[ℝ] S} {F' : Z' →L[ℝ] Z'}
    (hF : T' ∘L F = (1 : ℝ) • T') (hF' : F' ∘L T' = (1 : ℝ) • T') :
    T' ∘L F ∘L U.toContinuousLinearMap = (F' ∘L U'.toContinuousLinearMap) ∘L T := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : T' (U x) = U' (T x) := by simp [← h]
  have h2 := DFunLike.congr_fun hF (U x)
  have h3 := DFunLike.congr_fun hF' (U x)
  rw [one_smul] at h2 h3
  exact h2.trans (h3.symm.trans (congrArg F' h1))

end Abstract

namespace SliceDatum

variable {D D' : SliceDatum}

/-- Multiplication with a function is symmetric. -/
private theorem adjoint_fieldTerm_smul (f : C(D.Slice, ℝ)) :
    adjoint (D.fieldTerm (f • 1)) = D.fieldTerm (f • 1) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D.isLocalFrameOn
  have h1 := FarTopology.InstantonClosed.coeFn_fieldOp (frameVolume D.frame)
    (f • 1 : C(D.Slice, SpinorPair →L[ℝ] SpinorPair))
  refine adjoint_eq_of_isometry D.sliceLp (fun x => fieldTerm_sliceLp (h1 x)) fun x y => ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1 x, h1 y] with t h1 h2
  rw [h1, h2]
  exact (real_inner_smul_left _ _ _).trans (real_inner_smul_right _ _ _).symm

/-- Carried fields times a function with the value `a` where they are not zero. -/
private theorem fieldTerm_comp_carryTerm {j : OpenPartialHomeomorph D'.Slice D.Slice}
    (hj : IsFrameIdentification D'.frame D.frame j) {A : D'.Slice → SpinorPair →L[ℝ] SpinorPair}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) (hAj : tsupport A ⊆ j.source)
    {f : C(D'.Slice, ℝ)} {a : ℝ} (h : ∀ y, A y ≠ 0 → f y = a) :
    D'.fieldTerm (f • 1) ∘L carryTerm hj hA hAj = a • carryTerm hj hA hAj := by
  refine ext_of_surjective D.sectionEquiv fun v => ?_
  have h0 := carryTerm_coe hj hA hAj v
  refine (congrArg (D'.fieldTerm (f • 1)) h0).trans ((fieldTerm_coe fun y => ?_).trans
    ((coe_map_smul D'.sectionEquiv a _).trans (congrArg (a • ·) h0.symm)))
  change a • A y (v (j y)) = f y • A y (v (j y))
  by_cases hy : A y = 0
  · rw [hy, zero_apply, smul_zero, smul_zero]
  · rw [h y hy]

section Cores

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
  {H : ι → OpenPartialHomeomorph X D.Slice} {H' : ι → OpenPartialHomeomorph X D'.Slice}
  {B : Matrix ι ι ℝ} {χ : D.Slice → ℝ} {χ' : D'.Slice → ℝ}

/-- Sums of operators with the same range. -/
private theorem comp_sum_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : F →L[ℝ] F} {T : ι → ι → E →L[ℝ] F} {a : ℝ}
    (h : ∀ k i, S ∘L T k i = a • T k i) : S ∘L ∑ k, ∑ i, T k i = a • ∑ k, ∑ i, T k i := by
  simp only [ContinuousLinearMap.comp_finsetSum, h, Finset.smul_sum]

/-- Functions which are constant on the cores. -/
private theorem fieldTerm_comp_coreTerm (h : AreCores D D' H H' B χ χ') {f : C(D'.Slice, ℝ)}
    {a : ℝ} (hf : ∀ y, χ' y ≠ 0 → f y = a) :
    D'.fieldTerm (f • 1) ∘L h.coreTerm = a • h.coreTerm := by
  refine comp_sum_sum fun k i => ?_
  by_cases hB : B k i = 0
  · rw [h.coreEntry_of_eq hB, ContinuousLinearMap.comp_zero, smul_zero]
  · rw [h.coreEntry_of_ne hB]
    refine fieldTerm_comp_carryTerm _ _ _ fun y hy => hf y fun h0 => hy ?_
    rw [AreCores.coreField, indicator_apply_eq_zero.2 fun _ => h0, mul_zero, zero_smul]

/-- Functions which are constant on the cores. -/
private theorem coreTerm_comp_fieldTerm (h : AreCores D D' H H' B χ χ') {f : C(D.Slice, ℝ)}
    {a : ℝ} (hf : ∀ y, χ y ≠ 0 → f y = a) :
    h.coreTerm ∘L D.fieldTerm (f • 1) = a • h.coreTerm :=
  comp_eq_smul_of_adjoint h.adjoint_coreTerm (adjoint_fieldTerm_smul f)
    (fieldTerm_comp_coreTerm h.symm hf)

end Cores

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P P' : DataPath Y V} {X ι : Type*}
  [TopologicalSpace X] [Fintype ι] {c c' : ι → OpenPartialHomeomorph X Y} {B : Matrix ι ι ℝ}
  {χ χ' : Y → ℝ}

/-- **Fields which are exchanged in the cores**, while the metrics move. -/
theorem coreTerm_comp_cutTerm {s t : V} (h : (P.datum s).AreCores (P'.datum s) c c' B χ χ')
    (h₀ : (P.datum t).AreCores (P'.datum t) c c' B χ χ') {ϕ ϕ' : C(Y, ℝ)}
    (hϕ : ∀ y, χ y ≠ 0 → ϕ y = 1) (hϕ' : ∀ y, χ' y ≠ 0 → ϕ' y = 1) :
    h₀.coreTerm ∘L P.cutTerm ϕ s t = P'.cutTerm ϕ' s t ∘L h.coreTerm :=
  comp_eq_of_arrowCongr (P.arrowCongr_coreTerm P' h h₀)
    (SliceDatum.coreTerm_comp_fieldTerm h₀ hϕ) (SliceDatum.fieldTerm_comp_coreTerm h₀ hϕ')

end DataPath

end FurtherProofs.MonopoleKnot
