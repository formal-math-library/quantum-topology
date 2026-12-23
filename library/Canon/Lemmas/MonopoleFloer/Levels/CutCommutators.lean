/-
Commutators with functions for data which agree where the functions are not zero.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FieldChange
import Canon.Lemmas.MonopoleFloer.Levels.SpinorLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BackwardCommutators
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol

/-!
# Functions and Green operators for two metrics

Let two data of a family agree on an open set `O`, for example near the vortices.  Sections are
multiplied with a function `ϕ` with support in `O` and read as sections for the other metric.  This
commutes with the linearised monopole equations over the cylinders up to the derivative of `ϕ`.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_hasCommutator_cutTerm`: **the commutator.**
-/

open Manifold Set Topology UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

/-- Commutators with the terms `β` and `β'` replaced by `T` and `T'`. -/
private theorem exists_hasCommutator {H H' G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {R : PathOperator H} {R' : PathOperator H'} {S S' X : H →L[ℝ] H'}
    {β T : H →L[ℝ] H} {β' T' : H' →L[ℝ] H'} {M : H →L[ℝ] G} {c : ℝ} (hS : S = S')
    (h : HasCommutator R R' S' (X + β' ∘L S' - S' ∘L β)) (hT : ∀ v, T' (S v) = S (T v))
    (hX : ∀ v, ‖X v‖ ≤ c * ‖M v‖) : ∃ X', HasCommutator (-R) (-R') S X' ∧
      ∀ v, ‖(X' + (β' - T') ∘L S - S ∘L (β - T)) v‖ ≤ c * ‖M v‖ := by
  subst hS
  refine ⟨_, h.neg_left, fun v => ((congrArg norm ?_).trans (norm_neg (X v))).trans_le (hX v)⟩
  simp only [add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply, map_sub, hT]
  abel

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

private theorem fieldTerm_fieldTerm (t : V) {A B C : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (h : A * B = C) (x : Completion (SmoothSection (P.datum t).pairs)) :
    (P.datum t).fieldTerm A ((P.datum t).fieldTerm B x) = (P.datum t).fieldTerm C x :=
  (congrArg (fun X => X x) (SliceDatum.fieldTerm_mul (D := P.datum t) A B)).symm.trans
    (congrArg (fun C => (P.datum t).fieldTerm C x) h)

/-- Smooth sections for two metrics are the same functions. -/
private theorem sliceChange_sectionEquiv {s t : V}
    {v : FrameFields (P.datum s).isLocalFrameOn SpinorPair}
    {w : FrameFields (P.datum t).isLocalFrameOn SpinorPair} (h : ⇑v = ⇑w) :
    P.sliceChange s t ((P.datum s).sectionEquiv v) =
      ((P.datum t).sectionEquiv w : Completion (SmoothSection (P.datum t).pairs)) :=
  P.sliceChange_coe fun y => (congrFun (congrFun (P.toSection_datum t s) _) y).trans
    (congrArg (fun v => (P.datum s).toSection (extendedSection.symm v) y) h.symm)

section Same

variable {P} {O : Set Y} {hO : IsOpen O} {s t : V}

omit [ConnectedSpace Y] in
private theorem isFrameIdentification_ofSet (h : ∀ y ∈ O, ∀ k, P.frame s k y = P.frame t k y) :
    IsFrameIdentification (P.frame t) (P.frame s) (.ofSet O hO) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  mfderiv_eq y hy k := ((IsFrameIdentification.ofSet (e := P.frame t) hO).mfderiv_eq y hy k).trans
    (h y hy k).symm

variable (hj : IsFrameIdentification (P.frame t) (P.frame s) (.ofSet O hO))
  {A : C(Y, SpinorPair →L[ℝ] SpinorPair)}
  (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) (hAO : tsupport A ⊆ O)

/-- Multiplication with fields whose supports are in the open set. -/
private theorem carryTerm_apply (x : Completion (SmoothSection (P.datum s).pairs)) :
    SliceDatum.carryTerm (D := P.datum s) (D' := P.datum t) hj hA hAO x =
      (P.datum t).fieldTerm A (P.sliceChange s t x) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    obtain ⟨v, rfl⟩ := (P.datum s).sectionEquiv.surjective x
    let w : FrameFields (P.datum t).isLocalFrameOn SpinorPair := .mk _ ⇑v v.contMDiff
    have h1 := P.sliceChange_sectionEquiv (v := v) (w := w) rfl
    refine (SliceDatum.carryTerm_coe (D := P.datum s) (D' := P.datum t) hj hA hAO v).trans
      (Eq.trans ?_ (congrArg ((P.datum t).fieldTerm A) h1.symm))
    exact (SliceDatum.fieldTerm_coe fun _ => rfl).symm

include hj hA hAO

private theorem norm_fieldTerm_sliceChange_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖A y‖ ≤ C)
    (x : Completion (SmoothSection (P.datum s).pairs)) :
    ‖(P.datum t).fieldTerm A (P.sliceChange s t x)‖ ≤ C * ‖x‖ := by
  have h0 : tsupport (0 : C(Y, SpinorPair →L[ℝ] SpinorPair)) ⊆ O := by simp
  have h1 := ContinuousLinearMap.le_of_opNorm_le _ (SliceDatum.norm_carryTerm_sub_le
    (D := P.datum s) (D' := P.datum t) hj hA hAO contMDiff_const h0 hC0
      (fun y => (congrArg norm (sub_zero (A y))).trans_le (hC y))) x
  have h2 := (carryTerm_apply hj (A := 0) contMDiff_const h0 x).trans
    (congrArg (fun X => X (P.sliceChange s t x)) (map_zero (P.datum t).fieldTerm))
  exact (congrArg norm ((congrArg₂ (· - ·) (carryTerm_apply hj hA hAO x) h2).trans
    (sub_zero _))).symm.trans_le h1

/-- The norm of a product with a field of symmetric maps. -/
private theorem norm_sq_fieldTerm_sliceChange (hs : ∀ y p q, ⟪A y p, q⟫ = ⟪p, A y q⟫)
    (x : Completion (SmoothSection (P.datum s).pairs)) :
    ‖(P.datum t).fieldTerm A (P.sliceChange s t x)‖ ^ 2 =
      ⟪x, (P.datum s).fieldTerm A ((P.datum s).fieldTerm A (P.sliceChange s s x))⟫ := by
  have h1 := SliceDatum.adjoint_carryTerm (D := P.datum s) (D' := P.datum t) hj hA hAO
    (j' := .ofSet O hO) hj.symm rfl hA hAO fun y _ => hs y
  have h2 := carryTerm_apply hj hA hAO x
  have h3 := (congrArg (P.sliceChange t s) h2).trans
    ((P.fieldTerm_sliceChange t s A _).symm.trans (congrArg ((P.datum s).fieldTerm A)
      (P.sliceChange_sliceChange s t s x)))
  have h4 := (congrArg (fun X => X (SliceDatum.carryTerm (D := P.datum s) (D' := P.datum t) hj hA
    hAO x)) h1).trans ((carryTerm_apply hj.symm hA hAO _).trans
      (congrArg ((P.datum s).fieldTerm A) h3))
  refine (congrArg (‖·‖ ^ 2) h2.symm).trans ((real_inner_self_eq_norm_sq _).symm.trans ?_)
  exact (ContinuousLinearMap.adjoint_inner_right _ x _).symm.trans (congrArg (inner ℝ x) h4)

/-- **Products with fields of symmetric maps** have the same norm for both metrics. -/
private theorem norm_fieldTerm_sliceChange (hs : ∀ y p q, ⟪A y p, q⟫ = ⟪p, A y q⟫)
    (x : Completion (SmoothSection (P.datum s).pairs)) :
    ‖(P.datum t).fieldTerm A (P.sliceChange s t x)‖ = ‖(P.datum s).fieldTerm A x‖ := by
  have h1 : P.sliceChange s s x = x :=
    (P.sliceChange s s).injective (P.sliceChange_sliceChange s s s x)
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  exact (norm_sq_fieldTerm_sliceChange hj hA hAO hs x).trans
    ((norm_sq_fieldTerm_sliceChange (.ofSet hO) hA hAO hs x).symm.trans
      (congrArg (fun x => ‖(P.datum s).fieldTerm A x‖ ^ 2) h1))

omit hA in
/-- The commutator with a function is the derivative of the function. -/
private theorem carriedDefect_eq (hc : ∀ y L, L ∘L A y = A y ∘L L) (y : Y) :
    SliceDatum.carriedDefect (P.datum s) (P.datum t) (.ofSet O hO) A y =
      ∑ i, sliceSymbol i ∘L frameDeriv (P.frame t) i A y := by
  refine (add_sub_assoc _ _ _).trans ((congrArg (_ + ·) (sub_eq_zero.2 ?_)).trans (add_zero _))
  by_cases hy : y ∈ O
  · have h1 (J) := SeibergWitten.Cylinder.linearizationSymbol_of_identification
      (he := (P.datum s).isLocalFrameOn) (he' := (P.datum t).isLocalFrameOn) hj
      ⟨(P.datum s).contMDiff_field, (P.datum s).field_ne_zero⟩
      (fun y _ => (P.direction_datum t y).trans (P.direction_datum s y).symm) hy
      ((2 : ℝ) • (0 : ℍ[ℝ])) 0 J
    exact (congrArg (fun L => (tripleValue ∘L LinearMap.toContinuousLinearMap
      (L ∘ₗ LinearMap.inl ℝ _ _) ∘L valueTriple) ∘L A y) (LinearMap.ext h1)).trans (hc y _)
  · have h1 : A y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hAO h)
    exact (congrArg (_ ∘L ·) h1).trans ((ContinuousLinearMap.comp_zero _).trans
      ((congrArg (· ∘L _) h1).trans (ContinuousLinearMap.zero_comp _)).symm)

omit hj hA hAO

section Functions

variable {ϕ θ : C(Y, ℝ)} (hϕ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ϕ)

include hϕ in
omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
private theorem contMDiff_smul_one : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
    (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) := hϕ.smul contMDiff_const

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] in
private theorem inner_smul_one (y : Y) (p q : SpinorPair) :
    ⟪(ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) y p, q⟫ =
      ⟪p, (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) y q⟫ :=
  (real_inner_smul_left p q (ϕ y)).trans (real_inner_smul_right p q (ϕ y)).symm

/-- Fields which agree where the function is not zero. -/
private theorem fieldTerm_cutTerm {s t : V} {T T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hT : ∀ y, ϕ y ≠ 0 → T y = T₀ y) (v : Completion (SmoothSection (P.datum s).pairs)) :
    (P.datum t).fieldTerm T₀ (P.cutTerm ϕ s t v) =
      P.cutTerm ϕ s t ((P.datum s).fieldTerm T v) := by
  have h1 : T₀ * ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair)) = ϕ • 1 * T := by
    refine ContinuousMap.ext fun y => ContinuousLinearMap.ext fun p => ?_
    refine (map_smul (T₀ y) (ϕ y) p).trans ?_
    by_cases h : ϕ y = 0
    · exact (congrArg (· • T₀ y p) h).trans ((zero_smul ℝ _).trans ((congrArg (· • T y p) h).trans
        (zero_smul ℝ _)).symm)
    · exact congrArg (fun L => ϕ y • L p) (hT y h).symm
  have h2 := P.fieldTerm_fieldTerm t h1 (P.sliceChange s t v)
  have h3 := P.fieldTerm_fieldTerm t (A := ϕ • 1) (B := T) rfl (P.sliceChange s t v)
  have h4 := congrArg (P.functionTerm ϕ t) (P.fieldTerm_sliceChange s t T v)
  exact (h2.trans h3.symm).trans h4

/-- Near the vortices a section is given by its part there. -/
private theorem norm_le_add {s t : V} (hj : IsFrameIdentification (P.frame t) (P.frame s)
    (.ofSet O hO)) (hϕ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ϕ) (hϕO : tsupport ϕ ⊆ O)
    (hϕθ : ∀ y, ϕ y = 1 ∨ θ y = 1) (x : Completion (SmoothSection (P.datum s).pairs)) :
    ‖x‖ ≤ ‖P.cutTerm ϕ s t x‖ + ‖1 - ϕ‖ * ‖P.functionTerm θ s x‖ := by
  have h1 : (1 - ϕ) * θ = 1 - ϕ := ContinuousMap.ext fun y => by
    rcases hϕθ y with h | h <;> simp [h]
  have h2 : P.functionTerm (1 - ϕ) s (P.functionTerm θ s x) = P.functionTerm (1 - ϕ) s x :=
    congrArg (fun X => X x) ((P.functionTerm_comp_functionTerm _ _ s).trans
      (congrArg (P.functionTerm · s) h1))
  have h3 : ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair)) + (1 - ϕ) • 1 = 1 :=
    ContinuousMap.ext fun y => (add_smul (ϕ y) (1 - ϕ y) 1).symm.trans
      ((congrArg (· • (1 : SpinorPair →L[ℝ] SpinorPair)) (add_sub_cancel _ _)).trans (one_smul ℝ _))
  have h4 : P.functionTerm ϕ s x + P.functionTerm (1 - ϕ) s x = x :=
    congrArg (fun X => X x) (((P.datum s).fieldTerm.map_add _ _).symm.trans
      ((congrArg (P.datum s).fieldTerm h3).trans SliceDatum.fieldTerm_one))
  have h5 := norm_fieldTerm_sliceChange hj (contMDiff_smul_one hϕ)
    ((tsupport_smul_subset_left ϕ _).trans hϕO) inner_smul_one x
  refine (congrArg norm h4).symm.trans_le ((norm_add_le _ _).trans (add_le_add h5.symm.le ?_))
  exact (congrArg norm h2).symm.trans_le (P.norm_functionTerm_le (1 - ϕ).norm_coe_le_norm s _)

/-- Products with fields which are zero unless `θ` is one. -/
private theorem norm_carryTerm_le {s t : V} (hj : IsFrameIdentification (P.frame t) (P.frame s)
    (.ofSet O hO)) {δ : Y → SpinorPair →L[ℝ] SpinorPair}
    (hδ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ δ) (hδO : tsupport δ ⊆ O)
    (hδθ : ∀ y, δ y = 0 ∨ θ y = 1) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖δ y‖ ≤ C)
    (x : Completion (SmoothSection (P.datum s).pairs)) :
    ‖SliceDatum.carryTerm (D := P.datum s) (D' := P.datum t) hj hδ hδO x‖ ≤
      C * ‖P.functionTerm θ s x‖ := by
  let A : C(Y, SpinorPair →L[ℝ] SpinorPair) := ⟨δ, hδ.continuous⟩
  have h2 : A * θ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair)) = A := ContinuousMap.ext fun y => by
    refine ContinuousLinearMap.ext fun p => (map_smul (δ y) (θ y) p).trans ?_
    rcases hδθ y with h | h
    · exact (congrArg (fun L => θ y • L p) h).trans ((smul_zero _).trans
        (congrArg (fun L => L p) h).symm)
    · exact (congrArg (· • δ y p) h).trans (one_smul ℝ _)
  have h3 := (P.fieldTerm_fieldTerm t h2 (P.sliceChange s t x)).symm.trans
    (congrArg ((P.datum t).fieldTerm A) (P.fieldTerm_sliceChange s t _ x))
  exact (congrArg norm ((carryTerm_apply (A := A) hj hδ hδO x).trans h3)).trans_le
    (norm_fieldTerm_sliceChange_le hj (A := A) hδ hδO hC0 hC _)

/-- The commutator with the function `ϕ` is zero where the function is constant. -/
private theorem norm_carriedDefect_le {s t : V} (hj : IsFrameIdentification (P.frame t) (P.frame s)
    (.ofSet O hO)) (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))))
    (hAO : tsupport (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) ⊆ O)
    (hϕθ : ∀ y, (∀ᶠ z in 𝓝 y, ϕ z = 1) ∨ θ y = 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y, ‖∑ i, sliceSymbol i ∘L frameDeriv (P.frame t) i
      (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) y‖ ≤ C)
    (x : Completion (SmoothSection (P.datum s).pairs)) :
    ‖SliceDatum.carryTerm (D := P.datum s) (D' := P.datum t) hj
      (SliceDatum.contMDiff_carriedDefect (D := P.datum s) (D' := P.datum t) hj hA hAO)
        (SliceDatum.tsupport_carriedDefect_subset hAO) x‖ ≤ C * ‖P.functionTerm θ s x‖ := by
  have h1 := carriedDefect_eq hj hAO fun y L => ContinuousLinearMap.ext fun p => map_smul L (ϕ y) p
  refine norm_carryTerm_le hj _ _ (fun y => (hϕθ y).imp_left fun h => (h1 y).trans
    (Finset.sum_eq_zero fun i _ => ?_)) hC0 (fun y => (congrArg norm (h1 y)).trans_le (hC y)) x
  have h2 : ⇑(ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) =ᶠ[𝓝 y] fun _ => 1 :=
    h.mono fun z hz => (congrArg (· • (1 : SpinorPair →L[ℝ] SpinorPair)) hz).trans (one_smul ℝ _)
  rw [frameDeriv, h2.mfderiv_eq, mfderiv_const]
  exact ContinuousLinearMap.comp_zero _

end Functions

end Same

/-- **Functions and Green operators** for two data which agree near the support of the function. -/
theorem exists_hasCommutator_cutTerm {S : Set V} (hS : IsCompact S) {O : Set Y} (hO : IsOpen O)
    {ϕ θ : C(Y, ℝ)} (hϕ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ϕ) (hϕO : tsupport ϕ ⊆ O)
    (hϕθ : ∀ y, (∀ᶠ z in 𝓝 y, ϕ z = 1) ∨ θ y = 1) : ∃ c > 0, ∀ s ∈ S, ∀ t ∈ S,
      (∀ y ∈ O, ∀ k, P.frame s k y = P.frame t k y) → ∀ {β : (P.datum s).ZeroTerm}
      {β' : (P.datum t).ZeroTerm}, ((P.datum s).line (.const ℝ β)).IsInvertible →
      ((P.datum t).line (.const ℝ β')).IsInvertible → ∀ {T T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair)},
      (∀ y, ϕ y ≠ 0 → T y = T₀ y) →
      (∃ X', HasCommutator (-(P.datum s).green β) (-(P.datum t).green β') (P.cutTerm ϕ s t) X' ∧
        ∀ v, ‖(X' + (β' - (P.datum t).fieldTerm T₀) ∘L P.cutTerm ϕ s t -
          P.cutTerm ϕ s t ∘L (β - (P.datum s).fieldTerm T)) v‖ ≤ c * ‖P.functionTerm θ s v‖) ∧
      ∀ v, ‖v‖ ≤ c * (‖P.cutTerm ϕ s t v‖ + ‖P.functionTerm θ s v‖) ∧
        ‖P.cutTerm ϕ s t v‖ ≤ c * ‖v‖ := by
  have hA := contMDiff_smul_one hϕ
  have hAO : tsupport (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) ⊆ O :=
    (tsupport_smul_subset_left ϕ _).trans hϕO
  have h1 : Continuous fun p : V × Y => ∑ i, sliceSymbol i ∘L
      frameDeriv (P.frame p.1) i (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) p.2 :=
    continuous_finsetSum _ fun i _ => continuous_const.clm_comp
      (SeibergWitten.contMDiff_frameDeriv_family' (P.isLocalFrameOn 0) (P.contMDiff_frameMatrix 0)
        i (F := fun _ => ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair)))
        (hA.comp contMDiff_snd)).continuous
  obtain ⟨C, hC⟩ := (hS.prod isCompact_univ).exists_bound_of_continuousOn h1.continuousOn
  refine ⟨|C| + ‖ϕ‖ + ‖1 - ϕ‖ + 1, by positivity, fun s _ t ht h β β' hβ hβ' T T₀ hT => ?_⟩
  have hj := isFrameIdentification_ofSet (hO := hO) h
  have h2 : P.cutTerm ϕ s t =
      SliceDatum.carryTerm (D := P.datum s) (D' := P.datum t) hj hA hAO :=
    ContinuousLinearMap.ext fun x => (carryTerm_apply hj hA hAO x).symm
  have h3 := SliceDatum.hasCommutator_green (D := P.datum s) (D' := P.datum t) hj hA hAO
    (fun i y p => (map_smul (sliceSymbol i) (ϕ y) p).symm) hβ hβ'
  have h4 := norm_nonneg ϕ
  have h5 := norm_nonneg (1 - ϕ)
  have h6 := abs_nonneg C
  refine ⟨exists_hasCommutator h2 h3 (fieldTerm_cutTerm hT) fun v => ?_, fun v => ⟨?_, ?_⟩⟩
  · exact (norm_carriedDefect_le hj hA hAO hϕθ (abs_nonneg C)
      (fun y => (hC (t, y) ⟨ht, mem_univ y⟩).trans (le_abs_self C)) v).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact (norm_le_add hj hϕ hϕO (fun y => (hϕθ y).imp_left fun h => h.self_of_nhds) v).trans
      ((add_le_add (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))).trans_eq (mul_add _ _ _).symm)
  · have h7 : ‖P.cutTerm ϕ s t v‖ = ‖P.functionTerm ϕ s v‖ :=
      norm_fieldTerm_sliceChange hj hA hAO inner_smul_one v
    exact h7.trans_le ((P.norm_functionTerm_le ϕ.norm_coe_le_norm s v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

end FurtherProofs.MonopoleKnot.DataPath
