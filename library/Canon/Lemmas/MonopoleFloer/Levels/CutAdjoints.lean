/-
Parts of sections over a slice, and their adjoints, for a family of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FieldChange

/-!
# Parts of sections and the metric

If the metric over a slice moves, but not on an open set, then the sections with support in this
set have the same inner products for all metrics.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.HasValuesIn`: maps whose values have support in a set.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.adjoint_cutTerm`: **the adjoint** of the multiplication
  with a function which is zero where the metric moves.
* `FurtherProofs.MonopoleKnot.DataPath.HasValuesIn.adjoint_comp`: the adjoints of maps whose
  values are sections with support in this set.
-/

open FarTopology.InstantonClosed Manifold MeasureTheory Set UniformSpace
open ContinuousLinearMap (adjoint)
open scoped ContDiff Topology

open private sliceChange_sectionEquiv from Canon.Lemmas.MonopoleFloer.Levels.CarriedFamilies

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- Multiplication with a function does not depend on the metric. -/
theorem functionTerm_sliceChange (ψ : C(Y, ℝ)) (s t : V)
    (x : Completion (SmoothSection (P.datum s).pairs)) :
    P.functionTerm ψ t (P.sliceChange s t x) = P.sliceChange s t (P.functionTerm ψ s x) :=
  P.fieldTerm_sliceChange s t (ψ • 1) x

theorem functionTerm_one_sub_add (θ : C(Y, ℝ)) (t : V) :
    P.functionTerm (1 - θ) t + P.functionTerm θ t = P.functionTerm 1 t := by
  have h : (1 : C(Y, ℝ)) • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair)) = (1 - θ) • 1 + θ • 1 :=
    ContinuousMap.ext fun y => by
      change (1 : ℝ) • (1 : SpinorPair →L[ℝ] SpinorPair) = (1 - θ y) • 1 + θ y • 1
      rw [← add_smul, sub_add_cancel]
  exact ((congrArg (P.datum t).fieldTerm h).trans (map_add (P.datum t).fieldTerm _ _)).symm

theorem cutTerm_self (ψ : C(Y, ℝ)) (t : V) : P.cutTerm ψ t t = P.functionTerm ψ t :=
  ContinuousLinearMap.ext fun x => congrArg (P.functionTerm ψ t)
    ((P.sliceChange t t).injective (P.sliceChange_sliceChange t t t x))

section Adjoint

omit [ConnectedSpace Y] in
private theorem isFrameIdentification_ofSet {O : Set Y} (hO : IsOpen O) {s t : V}
    (h : ∀ y ∈ O, ∀ k, P.frame s k y = P.frame t k y) :
    IsFrameIdentification (P.frame t) (P.frame s) (.ofSet O hO) := by
  have h1 := IsFrameIdentification.ofSet (I := 𝓡 3) (e := P.frame s) hO
  exact ⟨h1.contMDiffOn, h1.contMDiffOn_symm, fun y hy k => (congrArg _ (h y hy k).symm).trans
    (h1.mfderiv_eq y hy k)⟩

private theorem eq_of_coe {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X X' : Completion S →L[ℝ] E}
    (h : ∀ x : S, X x = X' x) : X = X' := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq X.continuous X'.continuous
  | ih x => exact h x

private theorem fieldTerm_eq_carryTerm_coe {D D' : SliceDatum}
    {j : OpenPartialHomeomorph D'.Slice D.Slice}
    (hj : IsFrameIdentification D'.frame D.frame j)
    {A : D'.Slice → SpinorPair →L[ℝ] SpinorPair}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) (hAj : tsupport A ⊆ j.source)
    {K : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)} {v : FrameFields D.isLocalFrameOn SpinorPair}
    {w : FrameFields D'.isLocalFrameOn SpinorPair} (h : ∀ y, A y (v (j y)) = K y (w y)) :
    D'.fieldTerm K (D'.sectionEquiv w) = SliceDatum.carryTerm hj hA hAj (D.sectionEquiv v) :=
  (SliceDatum.fieldTerm_coe (w := FrameFields.carry (he' := D'.isLocalFrameOn) hj hA hAj v) h).trans
    (SliceDatum.carryTerm_coe hj hA hAj v).symm

private theorem cutTerm_eq_carryTerm {ψ : C(Y, ℝ)} {A : Y → SpinorPair →L[ℝ] SpinorPair}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) {j : OpenPartialHomeomorph Y Y}
    (hAj : tsupport A ⊆ j.source) (hψ : ∀ (v : Y → SpinorPair) y, A y (v (j y)) = ψ y • v y)
    {s t : V} (hj : IsFrameIdentification (P.frame t) (P.frame s) j) :
    P.cutTerm ψ s t = SliceDatum.carryTerm (D := P.datum s) (D' := P.datum t) hj hA hAj := by
  refine eq_of_coe fun x => ?_
  obtain ⟨v, rfl⟩ := (P.datum s).sectionEquiv.surjective x
  let w : FrameFields (P.datum t).isLocalFrameOn SpinorPair := .mk _ ⇑v v.contMDiff
  have h1 := sliceChange_sectionEquiv P (v := v) (w := w) rfl
  have h2 := fieldTerm_eq_carryTerm_coe (D := P.datum s) (D' := P.datum t) hj hA hAj
    (K := ψ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) (v := v) (w := w) (hψ v)
  exact (congrArg (P.functionTerm ψ t) h1).trans h2

private theorem adjoint_eq_of_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {S S' : E →L[ℝ] F} {T T' : F →L[ℝ] E} (hS : S = S') (hT : T = T') (h : adjoint S' = T') :
    adjoint S = T := hS ▸ hT ▸ h

private theorem adjoint_cutTerm_of_eq {ψ : C(Y, ℝ)} {A : Y → SpinorPair →L[ℝ] SpinorPair}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) {j j' : OpenPartialHomeomorph Y Y}
    (hjj' : j' = j.symm) (hAj : tsupport A ⊆ j.source) (hAj' : tsupport A ⊆ j'.source)
    (hψ : ∀ (v : Y → SpinorPair) y, A y (v (j y)) = ψ y • v y)
    (hψ' : ∀ (v : Y → SpinorPair) y, A y (v (j' y)) = ψ y • v y)
    (hA' : ∀ x ∈ j.source, ∀ p q, inner ℝ (A x p) q = inner ℝ p (A (j x) q)) {s t : V}
    (hj : IsFrameIdentification (P.frame t) (P.frame s) j)
    (hj' : IsFrameIdentification (P.frame s) (P.frame t) j') :
    adjoint (P.cutTerm ψ s t) = P.cutTerm ψ t s :=
  adjoint_eq_of_eq (P.cutTerm_eq_carryTerm hA hAj hψ hj) (P.cutTerm_eq_carryTerm hA hAj' hψ' hj')
    (SliceDatum.adjoint_carryTerm (D := P.datum s) (D' := P.datum t) hj hA hAj hj' hjj' hA hAj' hA')

/-- **The adjoint** if both metrics agree where the function is not zero. -/
theorem adjoint_cutTerm {ψ : C(Y, ℝ)} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ψ) {O : Set Y} (hO : IsOpen O)
    (hψO : tsupport ψ ⊆ O) {s t : V} (h : ∀ y ∈ O, ∀ k, P.frame s k y = P.frame t k y) :
    adjoint (P.cutTerm ψ s t) = P.cutTerm ψ t s := by
  have h1 : tsupport (fun y => ψ y • (1 : SpinorPair →L[ℝ] SpinorPair)) ⊆ O :=
    (tsupport_smul_subset_left _ _).trans hψO
  refine P.adjoint_cutTerm_of_eq (hψ.smul contMDiff_const) (j := .ofSet O hO) (j' := .ofSet O hO)
    rfl h1 h1 (fun _ _ => rfl) (fun _ _ => rfl) (fun x _ p q => ?_)
    (P.isFrameIdentification_ofSet hO h)
    (P.isFrameIdentification_ofSet hO fun y hy k => (h y hy k).symm)
  exact (real_inner_smul_left _ _ _).trans (real_inner_smul_right _ _ _).symm

end Adjoint

section Support

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The values of the map `n` are sections with support in `L`. -/
def HasValuesIn (L : Set Y) (t : V)
    (n : H →L[ℝ] Completion (SmoothSection (P.datum t).pairs)) : Prop :=
  ∀ ψ : C(Y, ℝ), (∀ y ∈ L, ψ y = 1) → P.functionTerm ψ t ∘L n = n

namespace HasValuesIn

variable {P} {L : Set Y} {s t : V} {n : H →L[ℝ] Completion (SmoothSection (P.datum t).pairs)}

/-- Multiplication with a function which is one in the support. -/
theorem cutTerm_comp (h : P.HasValuesIn L t n) {ϕ : C(Y, ℝ)} (hϕ : ∀ y ∈ L, ϕ y = 1) (s : V) :
    P.cutTerm ϕ s t ∘L P.sliceChange t s ∘L n = n :=
  ContinuousLinearMap.ext fun x => (congrArg (P.functionTerm ϕ t)
    ((P.sliceChange_sliceChange t s t (n x)).trans ((P.sliceChange t t).injective
      (P.sliceChange_sliceChange t t t (n x))))).trans (DFunLike.congr_fun (h ϕ hϕ) x)

/-- Multiplication with a function which is zero in the support. -/
theorem functionTerm_comp_eq_zero (h : P.HasValuesIn L t n) {θ : C(Y, ℝ)} (hθ : ∀ y ∈ L, θ y = 0)
    (s : V) : P.functionTerm θ s ∘L P.sliceChange t s ∘L n = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : P.functionTerm θ t (n x) = 0 := left_eq_add.1
    ((DFunLike.congr_fun (h 1 fun _ _ => rfl) x).symm.trans
      ((DFunLike.congr_fun (P.functionTerm_one_sub_add θ t) (n x)).symm.trans
        (congrArg (· + P.functionTerm θ t (n x)) (DFunLike.congr_fun (h (1 - θ) fun y hy =>
          (congrArg (1 - ·) (hθ y hy)).trans (sub_zero 1)) x))))
  exact (P.functionTerm_sliceChange θ t s (n x)).trans
    ((congrArg (P.sliceChange t s) h1).trans (map_zero (P.sliceChange t s)))

variable [CompleteSpace H]

private theorem adjoint_comp_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {n : H →L[ℝ] E} {A : F →L[ℝ] E} {B Z : E →L[ℝ] F} {Z' : F →L[ℝ] E} {f : E →L[ℝ] E}
    (hA : adjoint A = B) (hf : adjoint f = f) (hn : f ∘L n = n) (hB : B ∘L n = Z ∘L n)
    (hA' : A = f ∘L Z') :
    adjoint (Z ∘L n) = adjoint n ∘L Z' := by
  rw [← hB, ContinuousLinearMap.adjoint_comp, ← hA, ContinuousLinearMap.adjoint_adjoint, hA',
    ← ContinuousLinearMap.comp_assoc]
  nth_rw 1 [← hf]
  rw [← ContinuousLinearMap.adjoint_comp, hn]

omit [ConnectedSpace Y] in
private theorem exists_cutoff {O : Set Y} (hL : IsClosed L) (hO : IsOpen O) (hLO : L ⊆ O) :
    ∃ ψ : C(Y, ℝ), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ψ ∧ tsupport ψ ⊆ O ∧ ∀ y ∈ L, ψ y = 1 := by
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hO.isClosed_compl hL (disjoint_compl_left_iff_subset.2 hLO)
  refine ⟨⟨ψ, ψ.contMDiff.continuous⟩, ψ.contMDiff, fun y hy => ?_,
    fun y hy => hψ1.self_of_nhdsSet y hy⟩
  by_contra h2
  exact notMem_tsupport_iff_eventuallyEq.2 (mem_nhdsSet_iff_forall.1 hψ0 y h2) hy

omit [CompleteSpace H] in
private theorem cutTerm_comp_eq {ϕ : C(Y, ℝ)} (h : P.functionTerm ϕ t ∘L n = n) (s : V) :
    P.cutTerm ϕ t s ∘L n = (P.sliceChange t s).toContinuousLinearMap ∘L n :=
  ContinuousLinearMap.ext fun x => (P.functionTerm_sliceChange ϕ t s (n x)).trans
    (congrArg (P.sliceChange t s) (DFunLike.congr_fun h x))

private theorem adjoint_functionTerm {ϕ : C(Y, ℝ)} (hϕ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ϕ) (t : V) :
    adjoint (P.functionTerm ϕ t) = P.functionTerm ϕ t :=
  (congrArg adjoint (P.cutTerm_self ϕ t)).symm.trans
    ((P.adjoint_cutTerm hϕ isOpen_univ (subset_univ _) fun _ _ _ => rfl).trans (P.cutTerm_self ϕ t))

/-- Multiplication with a function which is one in the support, before the adjoint. -/
theorem adjoint_comp_cutTerm (h : P.HasValuesIn L t n) {ϕ : C(Y, ℝ)}
    (hϕ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ϕ) (hϕL : ∀ y ∈ L, ϕ y = 1) (s : V) :
    adjoint n ∘L P.cutTerm ϕ s t = adjoint n ∘L (P.sliceChange s t).toContinuousLinearMap :=
  congrArg (· ∘L (P.sliceChange s t).toContinuousLinearMap)
    ((congrArg (adjoint n ∘L ·) (adjoint_functionTerm hϕ t).symm).trans
      ((ContinuousLinearMap.adjoint_comp _ _).symm.trans (congrArg adjoint (h ϕ hϕL))))

/-- **The adjoints** of maps whose values have their support where the metric does not move. -/
theorem adjoint_comp (h : P.HasValuesIn L t n) (hL : IsClosed L) {O : Set Y} (hO : IsOpen O)
    (hLO : L ⊆ O) (hst : ∀ y ∈ O, ∀ k, P.frame s k y = P.frame t k y) :
    adjoint ((P.sliceChange t s).toContinuousLinearMap ∘L n) =
      adjoint n ∘L (P.sliceChange s t).toContinuousLinearMap :=
  (exists_cutoff hL hO hLO).elim fun ϕ hϕ => adjoint_comp_eq
    (P.adjoint_cutTerm hϕ.1 hO hϕ.2.1 hst) (adjoint_functionTerm hϕ.1 t) (h ϕ hϕ.2.2)
      (cutTerm_comp_eq (h ϕ hϕ.2.2) s) rfl

end HasValuesIn

end Support

end FurtherProofs.MonopoleKnot.DataPath
