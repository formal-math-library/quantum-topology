/-
The linearised monopole equations over slices which correspond to each other.
-/
import Canon.Lemmas.MonopoleFloer.Copies.PairIso
import Canon.Lemmas.MonopoleFloer.Signs.CarriedSlices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldTerms
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# Sections over slices which correspond to each other

An isometry of two slices which carries one gradient of the Chern-Simons-Dirac functional to the
other one gives an isometry of the square integrable triples of a function, a one-form and a spinor.
It carries the linearised monopole equations at a pair to those at the corresponding pair.

## Main definitions

* `FurtherProofs.MonopoleKnot.PairIso.IsIsometry`: bijections of pairs which come from isometries.
* `FurtherProofs.MonopoleKnot.PairIso.sectionIso`: **the isometry of the triples.**

## Main results

* `FurtherProofs.MonopoleKnot.PairIso.CarriesGradient.pairHessian_extended`: extended Hessians.
* `FurtherProofs.MonopoleKnot.PairIso.hasCommutator_sectionIso`: **the linearised equations.**
* `FurtherProofs.MonopoleKnot.PairIso.fieldTerm_sectionIso`: fields of linear maps.
-/

open scoped Manifold ContDiff Quaternion Matrix RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten UniformSpace
open FarTopology.InstantonClosed (FrameFields fieldOp coeFn_fieldOp)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace PairIso

section Triples

variable {Y Y' : Type*} (F : PairIso Y Y')

/-- The triple of a function and a variation over `Y'` which corresponds to `w`. -/
def extended (w : Extended Y) : Extended Y' := (w.1 ∘ F.map, F.variation w.2)

/-- The values of triples which correspond to each other. -/
def value (y : Y') : SpinorPair →L[ℝ] SpinorPair :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    (reQL + imQCLM ∘L (F.form y : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) ∘L imVecCLM).prodMap (F.spinor y) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ] : SpinorPair →L[ℝ] ℍ[ℝ] × ℍ[ℝ])

theorem value_apply (y : Y') (p : SpinorPair) : F.value y p =
    WithLp.toLp 2 ((p.fst.re : ℍ[ℝ]) + imQ (F.form y (imVec p.fst)), F.spinor y p.snd) := rfl

theorem extendedSection_extended (w : Extended Y) (y : Y') :
    extendedSection (F.extended w) y = F.value y (extendedSection w (F.map y)) := by
  rw [value_apply, extendedSection_apply, extendedSection_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ rfl)
  have h1 : imVec ((1 / 2 : ℝ) • imQ (w.2.1 (F.map y)) - (w.1 (F.map y) : ℍ[ℝ])) =
      (1 / 2 : ℝ) • w.2.1 (F.map y) := by
    ext i
    fin_cases i <;> simp [imVec, imQ_imI, imQ_imJ, imQ_imK]
  show (1 / 2 : ℝ) • imQ (F.form y (w.2.1 (F.map y))) - (w.1 (F.map y) : ℍ[ℝ]) = _ + imQ (F.form y
    (imVec ((1 / 2 : ℝ) • imQ (w.2.1 (F.map y)) - (w.1 (F.map y) : ℍ[ℝ]))))
  rw [h1, map_smul, imQ_smul, add_comm, sub_eq_add_neg]
  simp [imQ_re]

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {e' : Fin 3 → (x : Y') → TangentSpace (𝓡 3) x}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (x : Y') → TangentSpace (𝓡 3) x} {q' : MonopoleFloer.Field Y' → MonopoleFloer.Field Y'}
  {F} (h : F.CarriesGradient he u q he' u' q') (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F.map)
  {x : MonopoleFloer.Field Y}

include h hF

/-- **The directions of the orbits** correspond to each other. -/
theorem CarriesGradient.orbitDirection_pair {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
    orbitDirection he' u' (F.pair x) (f ∘ F.map) = F.variation (orbitDirection he u x f) := by
  have h1 (s : ℝ) : orbitPath he' u' (F.pair x) (f ∘ F.map) s = F.pair (orbitPath he u x f s) := by
    rw [← gaugeField_exp (hf.comp hF), ← gaugeField_exp hf]
    exact h.gaugeField_pair _ (exp_mem_gaugeGroup hf s) x
  have h2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : V ≃L[ℝ] V) (c : V) (f : ℝ → V) :
      deriv (fun s => R (f s) + c) 0 = R (deriv f 0) := by
    have h3 : fderiv ℝ (R ∘ f) 0 = (R : V →L[ℝ] V).comp (fderiv ℝ f 0) := R.comp_fderiv
    exact (deriv_add_const c).trans (congrArg (fun L : ℝ →L[ℝ] V => L 1) h3)
  rw [← timeDeriv_orbitPath, ← timeDeriv_orbitPath, funext h1, timeDeriv_one, timeDeriv_one]
  exact Prod.ext (funext fun y => h2 (F.form y) _ _) (funext fun y => h2 (F.spinor y) _ _)

/-- **The extended Hessians** correspond to each other. -/
theorem CarriesGradient.pairHessian_extended (hx : IsSmoothField x) {w : Extended Y}
    (hw : IsSmoothExtended w) : pairHessian he' u' q' (F.pair x) (F.extended w) =
      F.extended (pairHessian he u q x w) := by
  refine Prod.ext (h.orbitAdjoint_variation x w.2 hw.2) ?_
  refine (congrArg₂ (· + ·) (F.fieldDerivative_variation fun s =>
    h.gradient_pair _ (isSmoothField_add_smul hx hw.2 s)) (h.orbitDirection_pair hF hw.1)).trans ?_
  exact (F.variation_add _ _).symm

end Triples

section Lift

private theorem hasCommutator_of_eq {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}
    {X L Y : H →L[ℝ] H'} {β l : H →L[ℝ] H} {β' l' : H' →L[ℝ] H'}
    (h : HasCommutator R R' X (Y + β' ∘L X - X ∘L β)) (hX : X = L) (hY : Y = L ∘L l - l' ∘L L) :
    HasCommutator R R' L ((β' - l') ∘L L - L ∘L (β - l)) := by
  subst hX hY
  refine (congrArg (HasCommutator R R' X) ?_).mp h
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  abel

variable {D D' : SliceDatum} (X : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D'.pairs)

/-- Isometries of smooth sections act on all square integrable sections. -/
private def lift : Completion (SmoothSection D.pairs) ≃ₗᵢ[ℝ] Completion (SmoothSection D'.pairs) :=
  X.toLinearEquiv.extendOfIsometry Completion.toComplₗᵢ.toLinearMap
    Completion.toComplₗᵢ.toLinearMap Completion.denseRange_coe Completion.denseRange_coe fun v =>
      (Completion.norm_coe _).trans ((X.norm_map v).trans (Completion.norm_coe _).symm)

private theorem lift_coe (v : SmoothSection D.pairs) :
    lift X v = (X v : Completion (SmoothSection D'.pairs)) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ v

private theorem lift_symm : lift X.symm = (lift X).symm := by
  refine LinearIsometryEquiv.ext fun s => Completion.induction_on s (isClosed_eq
    (LinearIsometryEquiv.continuous _) (LinearIsometryEquiv.continuous _)) fun s => ?_
  rw [lift_coe, LinearIsometryEquiv.eq_symm_apply, lift_coe, X.apply_symm_apply]

variable {X} {x : MonopoleFloer.Field D.Slice} {x' : MonopoleFloer.Field D'.Slice}

variable (X) in
/-- The commutator with the operators of first order. -/
private def commutator : SmoothSection D.pairs →ₗ[ℝ] SmoothSection D'.pairs :=
  D'.isParallelSymbol_slicePairSymbol.operator ∘ₗ X.toLinearEquiv.toLinearMap -
    X.toLinearEquiv.toLinearMap ∘ₗ D.isParallelSymbol_slicePairSymbol.operator

private theorem coe_commutator (hx : IsSmoothField x) (hx' : IsSmoothField x')
    (hX : ∀ v, D'.hessian hx' (X v) = X (D.hessian hx v)) (s : SmoothSection D.pairs) :
    (commutator X s : Completion (SmoothSection D'.pairs)) =
      lift X (D.limitTerm hx s) - D'.limitTerm hx' (lift X s) := by
  rw [D.limitTerm_coe, lift_coe, lift_coe, D'.limitTerm_coe, ← Completion.coe_sub, hX, map_sub,
    sub_sub_sub_cancel_left]
  rfl

/-- The commutator is bounded. -/
private theorem exists_commutator (hx : IsSmoothField x) (hx' : IsSmoothField x')
    (hX : ∀ v, D'.hessian hx' (X v) = X (D.hessian hx v)) :
    ∃ y : SmoothSection D.pairs →L[ℝ] SmoothSection D'.pairs, (∀ s, y s = commutator X s) ∧
      y.completion = (lift X).toContinuousLinearEquiv.toContinuousLinearMap ∘L D.limitTerm hx -
        D'.limitTerm hx' ∘L (lift X).toContinuousLinearEquiv.toContinuousLinearMap := by
  set B := (lift X).toContinuousLinearEquiv.toContinuousLinearMap ∘L D.limitTerm hx -
    D'.limitTerm hx' ∘L (lift X).toContinuousLinearEquiv.toContinuousLinearMap
  have hy (s : SmoothSection D.pairs) : (commutator X s : Completion (SmoothSection D'.pairs)) =
    B s := coe_commutator hx hx' hX s
  refine ⟨(commutator X).mkContinuous ‖B‖ fun s => ?_, fun s => rfl, ?_⟩
  · rw [← Completion.norm_coe, hy, ← Completion.norm_coe s]
    exact B.le_opNorm _
  · refine ContinuousLinearMap.ext fun s => Completion.induction_on s (isClosed_eq
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) fun s => ?_
    exact (ContinuousLinearMap.completion_apply_coe _ s).trans (hy s)

variable (X) in
private theorem hasCommutator_lift (hx : IsSmoothField x) (hx' : IsSmoothField x')
    (hX : ∀ v, D'.hessian hx' (X v) = X (D.hessian hx v))
    (hs : ∀ u (hu : D.pairs.cylinder.IsSmooth u),
      D'.pairs.cylinder.IsSmooth fun p => X (hu.path p.1) p.2) {β : D.ZeroTerm} {β' : D'.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) (hβ' : (D'.line (.const ℝ β')).IsInvertible) :
    HasCommutator (D.green β) (D'.green β') (lift X).toContinuousLinearEquiv.toContinuousLinearMap
      ((β' - D'.limitTerm hx') ∘L (lift X).toContinuousLinearEquiv.toContinuousLinearMap -
        (lift X).toContinuousLinearEquiv.toContinuousLinearMap ∘L (β - D.limitTerm hx)) := by
  obtain ⟨y, hy, hy'⟩ := exists_commutator hx hx' hX
  have h0 (s : SmoothSection D.pairs) : D'.isParallelSymbol_slicePairSymbol.operator (X s) =
      X (D.isParallelSymbol_slicePairSymbol.operator s) + y s :=
    (hy s).symm ▸ (add_sub_cancel _ _).symm
  have h1 : X.toContinuousLinearEquiv.toContinuousLinearMap.completion =
      (lift X).toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun s => ?_
    refine Completion.induction_on s (isClosed_eq (by fun_prop) (by fun_prop)) fun s => ?_
    exact (ContinuousLinearMap.completion_apply_coe _ s).trans (lift_coe X s).symm
  exact hasCommutator_of_eq (hasCommutator_completion D.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol D'.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol
    ((SliceDatum.isInvertible_line_iff _).1 hβ) (SliceDatum.green_evolution hβ)
    (SliceDatum.green_evolution hβ')
    (x := X.toContinuousLinearEquiv.toContinuousLinearMap) h0 hs) h1 hy'

end Lift

variable {D D' : SliceDatum} {F : PairIso D.Slice D'.Slice}

/-- The bijection `F` of pairs comes from an isometry. -/
structure IsIsometry (F : PairIso D.Slice D'.Slice) : Prop where
  contMDiff_map : ContMDiff (𝓡 3) (𝓡 3) ∞ F.map
  contMDiff_map_symm : ContMDiff (𝓡 3) (𝓡 3) ∞ F.map.symm
  measurePreserving_map : MeasurePreserving F.map (frameVolume D'.frame) (frameVolume D.frame)
  norm_value (y : D'.Slice) (p : SpinorPair) : ‖F.value y p‖ = ‖p‖

section Isometry

variable (h : F.CarriesGradient D.isLocalFrameOn D.field D.perturbation D'.isLocalFrameOn D'.field
  D'.perturbation) (hF : F.IsIsometry)

include h hF in
/-- The values depend smoothly on the point. -/
theorem contMDiff_value : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ F.value :=
  contMDiff_clm_of_apply fun p => by
    have h1 : IsSmoothExtended (extendedSection.symm fun _ : D.Slice => p) :=
      isSmoothExtended_symm contMDiff_const
    have h2 : IsSmoothExtended (F.extended (extendedSection.symm fun _ => p)) :=
      ⟨h1.1.comp hF.contMDiff_map, h.isSmoothField_variation_iff.2 h1.2⟩
    refine (contMDiff_extendedSection h2).congr fun y => ?_
    rw [extendedSection_extended, extendedSection.apply_symm_apply]

/-- Fields which correspond to each other. -/
private def fieldMap : FrameFields D.isLocalFrameOn SpinorPair →ₗᵢ[ℝ]
    FrameFields D'.isLocalFrameOn SpinorPair where
  toFun v := .mk D'.isLocalFrameOn (fun y => F.value y (v (F.map y)))
    ((contMDiff_value h hF).clm_apply (v.contMDiff.comp hF.contMDiff_map))
  map_add' v w := FrameFields.ext' (funext fun y => map_add (F.value y) _ _)
  map_smul' c v := FrameFields.ext' (funext fun y => map_smul (F.value y) c _)
  norm_map' v := by
    rw [FrameFields.norm_eq, FrameFields.norm_eq]
    refine congrArg ENNReal.toReal ((eLpNorm_congr_norm_ae (ae_of_all _ fun y =>
      hF.norm_value y _)).trans ?_)
    exact eLpNorm_comp_measurePreserving v.contMDiff.continuous.aestronglyMeasurable
      hF.measurePreserving_map

private theorem surjective_fieldMap : Function.Surjective (fieldMap h hF) := fun w => by
  have hw := isSmoothExtended_symm w.contMDiff
  obtain ⟨v, hv⟩ := F.surjective_variation (extendedSection.symm ⇑w).2
  have h1 : IsSmoothExtended ((extendedSection.symm ⇑w).1 ∘ F.map.symm, v) :=
    ⟨hw.1.comp hF.contMDiff_map_symm, h.isSmoothField_variation_iff.1 (hv ▸ hw.2)⟩
  refine ⟨.mk _ _ (contMDiff_extendedSection h1), FrameFields.ext' (funext fun y => ?_)⟩
  refine (F.extendedSection_extended _ y).symm.trans ?_
  have h2 : F.extended ((extendedSection.symm ⇑w).1 ∘ F.map.symm, v) = extendedSection.symm ⇑w :=
    Prod.ext (funext fun y => congrArg (extendedSection.symm ⇑w).1 (F.map.symm_apply_apply y)) hv
  rw [h2, extendedSection.apply_symm_apply]

/-- Fields which correspond to each other. -/
private def fieldIso : FrameFields D.isLocalFrameOn SpinorPair ≃ₗᵢ[ℝ]
    FrameFields D'.isLocalFrameOn SpinorPair :=
  .ofSurjective _ (surjective_fieldMap h hF)

open ContinuousLinearMap (adjoint) in
private theorem fieldIso_symm_apply (w : FrameFields D'.isLocalFrameOn SpinorPair) (y : D.Slice) :
    (fieldIso h hF).symm w y = adjoint (F.value (F.map.symm y)) (w (F.map.symm y)) := by
  obtain ⟨v, rfl⟩ := (fieldIso h hF).surjective w
  have h1 : fieldIso h hF v (F.map.symm y) = F.value (F.map.symm y) (v y) :=
    congrArg (fun z => F.value (F.map.symm y) (v z)) (F.map.apply_symm_apply y)
  let A : SpinorPair →ₗᵢ[ℝ] SpinorPair := ⟨F.value (F.map.symm y), hF.norm_value _⟩
  rw [(fieldIso h hF).symm_apply_apply, h1]
  refine (ext_inner_right ℝ fun p => ?_).symm
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (A.inner_map_map (v y) p)

/-- Smooth sections which correspond to each other. -/
private def smoothIso : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D'.pairs :=
  D.sectionEquiv.symm.trans ((fieldIso h hF).trans D'.sectionEquiv)

/-- **Sections which correspond to each other.** -/
def sectionIso : Completion (SmoothSection D.pairs) ≃ₗᵢ[ℝ] Completion (SmoothSection D'.pairs) :=
  lift (smoothIso h hF)

private theorem smoothIso_sectionEquiv (v : FrameFields D.isLocalFrameOn SpinorPair) :
    smoothIso h hF (D.sectionEquiv v) = D'.sectionEquiv (fieldIso h hF v) :=
  congrArg (fun v => D'.sectionEquiv (fieldIso h hF v)) (D.sectionEquiv.symm_apply_apply v)

theorem sectionIso_coe {v : FrameFields D.isLocalFrameOn SpinorPair}
    {w : FrameFields D'.isLocalFrameOn SpinorPair} (hw : ∀ y, w y = F.value y (v (F.map y))) :
    sectionIso h hF (D.sectionEquiv v : Completion (SmoothSection D.pairs)) =
      (D'.sectionEquiv w : Completion (SmoothSection D'.pairs)) := by
  rw [sectionIso, lift_coe, smoothIso_sectionEquiv]
  exact congrArg (fun w => (D'.sectionEquiv w : Completion (SmoothSection D'.pairs)))
    (FrameFields.ext' (funext fun y => (hw y).symm))

/-- The extended Hessians on sections which correspond to each other. -/
private theorem hessian_smoothIso {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (v : SmoothSection D.pairs) :
    D'.hessian ((h.isSmoothField_pair_iff x).2 hx) (smoothIso h hF v) =
      smoothIso h hF (D.hessian hx v) := by
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  have h1 (N : SliceDatum) {z : MonopoleFloer.Field N.Slice} (hz : IsSmoothField z)
      (v : FrameFields N.isLocalFrameOn SpinorPair) : N.hessian hz (N.sectionEquiv v) =
        N.sectionEquiv (sliceOperator (SeibergWitten.contMDiff_direction N.isLocalFrameOn N.field
          N.contMDiff_field N.field_ne_zero) N.isTame.smooth hz v) :=
    congrArg (fun v => N.sectionEquiv (sliceOperator _ N.isTame.smooth hz v))
      (N.sectionEquiv.symm_apply_apply v)
  rw [smoothIso_sectionEquiv, h1, h1, smoothIso_sectionEquiv]
  refine congrArg D'.sectionEquiv (FrameFields.ext' (funext fun y => ?_))
  have h2 : extendedSection.symm ⇑(fieldIso h hF v) = F.extended (extendedSection.symm ⇑v) := by
    refine (LinearEquiv.symm_apply_eq _).2 (funext fun y => ?_)
    rw [extendedSection_extended, extendedSection.apply_symm_apply]
    rfl
  show extendedSection (pairHessian D'.isLocalFrameOn D'.field D'.perturbation (F.pair x)
    (extendedSection.symm ⇑(fieldIso h hF v))) y = F.value y (extendedSection (pairHessian
      D.isLocalFrameOn D.field D.perturbation x (extendedSection.symm ⇑v)) (F.map y))
  rw [h2, h.pairHessian_extended hF.contMDiff_map hx (isSmoothExtended_symm v.contMDiff),
    extendedSection_extended]

private theorem isSmoothFamily_sectionEquiv_symm {u : ℝ × D.Slice → SlicePair}
    (hu : D.pairs.cylinder.IsSmooth u) : FarTopology.InstantonClosed.IsSmoothFamily
      fun t => ⇑(D.sectionEquiv.symm (hu.path t)) := by
  refine SliceDatum.isSmooth_sectionEquiv_iff.1 ((congrArg D.pairs.cylinder.IsSmooth ?_).mpr hu)
  exact funext fun p => congrArg (fun s : SmoothSection D.pairs => s p.2)
    (D.sectionEquiv.apply_symm_apply (hu.path p.1))

/-- Smooth families of sections which correspond to each other. -/
private theorem isSmooth_smoothIso {u : ℝ × D.Slice → SlicePair}
    (hu : D.pairs.cylinder.IsSmooth u) :
    D'.pairs.cylinder.IsSmooth fun p => smoothIso h hF (hu.path p.1) p.2 :=
  (SliceDatum.isSmooth_sectionEquiv_iff (D := D')
    (v := fun t => fieldIso h hF (D.sectionEquiv.symm (hu.path t)))).2
      (((contMDiff_value h hF).comp contMDiff_snd).clm_apply
        ((isSmoothFamily_sectionEquiv_symm hu).comp
          (contMDiff_fst.prodMk (hF.contMDiff_map.comp contMDiff_snd))))

private theorem isSmooth_smoothIso_symm {u : ℝ × D'.Slice → SlicePair}
    (hu : D'.pairs.cylinder.IsSmooth u) :
    D.pairs.cylinder.IsSmooth fun p => (smoothIso h hF).symm (hu.path p.1) p.2 := by
  have h1 := isSmoothFamily_sectionEquiv_symm hu
  let T : (SpinorPair →L[ℝ] SpinorPair) →ₗ[ℝ] (SpinorPair →L[ℝ] SpinorPair) :=
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => by simp }
  refine (SliceDatum.isSmooth_sectionEquiv_iff (D := D)
    (v := fun t => (fieldIso h hF).symm (D'.sectionEquiv.symm (hu.path t)))).2 ?_
  refine ((T.toContinuousLinearMap.contMDiff.comp ((contMDiff_value h hF).comp
    (hF.contMDiff_map_symm.comp contMDiff_snd))).clm_apply (h1.comp (contMDiff_fst.prodMk
      (hF.contMDiff_map_symm.comp contMDiff_snd)))).congr fun p => fieldIso_symm_apply h hF _ _

/-- **The linearised monopole equations** correspond to each other. -/
theorem hasCommutator_sectionIso {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {β : D.ZeroTerm} {β' : D'.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hβ' : (D'.line (.const ℝ β')).IsInvertible) :
    let L := (sectionIso h hF).toContinuousLinearEquiv.toContinuousLinearMap
    let L' := (sectionIso h hF).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let γ := β - D.limitTerm hx
    let γ' := β' - D'.limitTerm ((h.isSmoothField_pair_iff x).2 hx)
    HasCommutator (D.green β) (D'.green β') L (γ' ∘L L - L ∘L γ) ∧
      HasCommutator (D'.green β') (D.green β) L' (γ ∘L L' - L' ∘L γ') := by
  refine ⟨hasCommutator_lift _ hx _ (hessian_smoothIso h hF hx) (fun _ => isSmooth_smoothIso h hF)
    hβ hβ', ?_⟩
  rw [sectionIso, ← lift_symm]
  refine hasCommutator_lift _ _ hx (fun v => ?_) (fun _ => isSmooth_smoothIso_symm h hF) hβ' hβ
  rw [LinearIsometryEquiv.eq_symm_apply, ← hessian_smoothIso h hF hx,
    LinearIsometryEquiv.apply_symm_apply]

/-- Square integrable functions which correspond to each other. -/
private def lpMap (f : Lp SpinorPair 2 (frameVolume D.frame)) :
    Lp SpinorPair 2 (frameVolume D'.frame) :=
  haveI := SeibergWitten.isFiniteMeasure_frameVolume D'.isLocalFrameOn
  haveI := SeibergWitten.secondCountableTopology_of_compact D'.isLocalFrameOn
  fieldOp (frameVolume D'.frame) ⟨F.value, (contMDiff_value h hF).continuous⟩
    (Lp.compMeasurePreserving F.map hF.measurePreserving_map f)

private theorem coeFn_lpMap (f : Lp SpinorPair 2 (frameVolume D.frame)) :
    lpMap h hF f =ᵐ[frameVolume D'.frame] fun y => F.value y (f (F.map y)) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume D'.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D'.isLocalFrameOn
  filter_upwards [coeFn_fieldOp (frameVolume D'.frame) ⟨F.value, (contMDiff_value h hF).continuous⟩
    (Lp.compMeasurePreserving F.map hF.measurePreserving_map f), Lp.coeFn_compMeasurePreserving f
      hF.measurePreserving_map] with y h1 h2
  exact h1.trans (congrArg (F.value y) h2)

private theorem continuous_lpMap : Continuous (lpMap h hF) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume D'.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D'.isLocalFrameOn
  exact (ContinuousLinearMap.continuous _).comp
    (Lp.isometry_compMeasurePreserving hF.measurePreserving_map).continuous

/-- **Square integrable functions** which correspond to each other. -/
theorem sectionIso_sliceLp {f : Lp SpinorPair 2 (frameVolume D.frame)}
    {g : Lp SpinorPair 2 (frameVolume D'.frame)}
    (hg : g =ᵐ[frameVolume D'.frame] fun y => F.value y (f (F.map y))) :
    sectionIso h hF (D.sliceLp f) = D'.sliceLp g := by
  obtain rfl : lpMap h hF f = g := Lp.ext ((coeFn_lpMap h hF f).trans hg.symm)
  refine (denseRange_toLpIsometry (he := D.isLocalFrameOn)).induction_on
    (p := fun f => sectionIso h hF (D.sliceLp f) = D'.sliceLp (lpMap h hF f)) f
    (isClosed_eq (by fun_prop) (D'.sliceLp.continuous.comp (continuous_lpMap h hF))) fun v => ?_
  let w : FrameFields D'.isLocalFrameOn SpinorPair := .mk D'.isLocalFrameOn
    (fun y => F.value y (v (F.map y)))
      ((contMDiff_value h hF).clm_apply (v.contMDiff.comp hF.contMDiff_map))
  refine (congrArg (sectionIso h hF) (D.sliceLp_toLp v)).trans
    ((sectionIso_coe h hF (w := w) fun y => rfl).trans ?_)
  rw [← SliceDatum.sliceLp_toLp]
  refine congrArg D'.sliceLp (Lp.ext ?_)
  filter_upwards [coeFn_lpMap h hF v.toLp, coeFn_toLp w,
    hF.measurePreserving_map.quasiMeasurePreserving.ae (coeFn_toLp v)] with y h1 h2 h3
  refine h2.trans (Eq.trans ?_ h1.symm)
  rw [h3]
  rfl

/-- **Fields of linear maps** which correspond to each other. -/
theorem fieldTerm_sectionIso {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    {K' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hK : ∀ y p, K' y (F.value y p) = F.value y (K (F.map y) p))
    (s : Completion (SmoothSection D.pairs)) :
    D'.fieldTerm K' (sectionIso h hF s) = sectionIso h hF (D.fieldTerm K s) := by
  obtain ⟨f, rfl⟩ := D.sliceLp.surjective s
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D.isLocalFrameOn
  have := SeibergWitten.isFiniteMeasure_frameVolume D'.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D'.isLocalFrameOn
  have hg := coeFn_lpMap h hF f
  have h1 := coeFn_fieldOp (frameVolume D.frame) K f
  have h2 := coeFn_fieldOp (frameVolume D'.frame) K' (lpMap h hF f)
  have h3 : sectionIso h hF (D.sliceLp (fieldOp (frameVolume D.frame) K f)) =
      D'.sliceLp (fieldOp (frameVolume D'.frame) K' (lpMap h hF f)) := by
    refine sectionIso_sliceLp h hF ?_
    filter_upwards [h2, hg, hF.measurePreserving_map.quasiMeasurePreserving.ae h1] with y h3 h4 h5
    rw [h3, h4, hK, h5]
  exact (congrArg (D'.fieldTerm K') (sectionIso_sliceLp h hF hg)).trans
    ((SliceDatum.fieldTerm_sliceLp h2).trans (h3.symm.trans
      (congrArg (sectionIso h hF) (SliceDatum.fieldTerm_sliceLp h1).symm)))

end Isometry

end PairIso

end FurtherProofs.MonopoleKnot
