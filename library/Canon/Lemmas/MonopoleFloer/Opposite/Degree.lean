/-
The degrees of monopoles for the opposite orientation.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.MonopoleFloer.Opposite.Datum
import Canon.Lemmas.MonopoleFloer.Opposite.ZeroPart
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.OppositeFrame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OppositeFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorFlow

/-!
# Degrees and the opposite orientation

For opposite data the extended Hessian of a pair is the opposite operator, if one-forms and
functions change their signs and spinors do not.  So the non-degenerate monopoles have the opposite
degrees.

## Main definition

* `FurtherProofs.MonopoleKnot.spinorPairReverse`: the change of the signs.

## Main results

* `MonopoleFloer.AreOpposite.pairHessian`: the extended Hessians.
* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_injective_spinor`: large constant spinors.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasDegree.opposite`: the degrees.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open FarTopology.InstantonClosed
open FurtherProofs.PropertyP (boundedFlow_neg_of_intertwines)
open SeibergWitten (imQ spinorSMul)
open SeibergWitten.SpinorFlow (coeFn_zeroPart_sub_zeroPart exists_forall_mul_norm_le
  imQ_direction_mem_gaugeGroup zeroPart_smul)
open SeibergWitten.VortexLine (inner_massTerm massTerm norm_massTerm_sq sliceSymbol_massTerm)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The values of sections, read in the opposite frame, with the opposite function. -/
def spinorPairReverse : SpinorPair ≃ₗᵢ[ℝ] SpinorPair :=
  LinearIsometryEquiv.withLpProdCongr 2 (.neg ℝ) (.refl ℝ ℍ[ℝ])

theorem spinorPairReverse_apply (v w : ℍ[ℝ]) :
    spinorPairReverse (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (-v, w) :=
  rfl

theorem spinorPairReverse_sliceSymbol (k : Fin 3) (v : SpinorPair) :
    spinorPairReverse (sliceSymbol k v) = sliceSymbol k (spinorPairReverse v) := by
  obtain ⟨v, w⟩ := v
  simp only [sliceSymbol_apply, spinorPairReverse_apply, map_neg]

/-- The section of a triple in the opposite frame. -/
theorem extendedSection_oppositeExtended {Y : Type*} (w : Extended Y) (y : Y) :
    extendedSection (oppositeExtended w) y = spinorPairReverse (extendedSection w y) := by
  have h : imQ (-w.2.1 y) = -imQ (w.2.1 y) := map_neg SeibergWitten.imQCLM _
  rw [extendedSection_apply, extendedSection_apply, spinorPairReverse_apply]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
  show (1 / 2 : ℝ) • imQ (-w.2.1 y) - ((-w.1 y : ℝ) : ℍ[ℝ]) = _
  rw [h, Quaternion.coe_neg, smul_neg]
  exact (neg_sub' _ _).symm

end FurtherProofs.MonopoleKnot

namespace MonopoleFloer.AreOpposite

open FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {q q' : Field Y → Field Y}
  (h : AreOpposite e e' u u' q q')
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
include h

/-- **The extended Hessians of pairs** are the opposite ones. -/
theorem pairHessian (x : Field Y) (w : Extended Y) :
    FurtherProofs.MonopoleKnot.pairHessian he' u' q' (oppositeField x) (oppositeExtended w) =
      -oppositeExtended (FurtherProofs.MonopoleKnot.pairHessian he u q x w) := by
  have h0 (f : Y → ℝ) (i : Fin 3) (y : Y) : Manifold.frameDeriv e' i (fun z => -f z) y =
      Manifold.frameDeriv e i f y := by
    rw [h.frameDeriv, Manifold.frameDeriv, show (fun z => -f z) = -f from rfl, mfderiv_neg]
    exact neg_neg _
  have h1 : AreOpposite e e' u u' (MonopoleFloer.gradient he u q)
      (MonopoleFloer.gradient he' u' q') := ⟨h.frame, h.field, h.gradient he he'⟩
  have h2 : MonopoleFloer.fieldDerivative (MonopoleFloer.gradient he' u' q') ![oppositeField w.2]
      (oppositeField x) = -oppositeField
        (MonopoleFloer.fieldDerivative (MonopoleFloer.gradient he u q) ![w.2] x) := by
    rw [h1.fieldDerivative_one, oppositeField_oppositeField, oppositeField_oppositeField]
  have h3 : frameDivergence he' = -frameDivergence he := by
    funext i y
    simp [frameDivergence, h.structureFunction he he']
  refine Prod.ext (funext fun y => ?_) ?_
  · show orbitAdjoint he' u' (oppositeField x) (oppositeField w.2) y =
      - -orbitAdjoint he u x w.2 y
    rw [neg_neg]
    simp only [orbitAdjoint, oppositeField, Pi.neg_apply, h0, h3, h.direction he he', neg_mul_neg]
  · have h4 : orbitDirection he' u' (oppositeField x) (-w.1) =
        -oppositeField (orbitDirection he u x w.1) := by
      refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
      · show -2 * Manifold.frameDeriv e' k (fun z => -w.1 z) y =
          - -(-2 * Manifold.frameDeriv e k w.1 y)
        rw [h0, neg_neg]
      · show -w.1 y • spinorSMul (SeibergWitten.direction he' u' y) Complex.I (x.2 y) = _
        rw [h.direction he he', neg_smul]
        rfl
    refine (congrArg₂ (· + ·) h2 h4).trans ?_
    rw [← neg_add]
    exact congrArg Neg.neg (Prod.ext (neg_add _ _).symm rfl)

end MonopoleFloer.AreOpposite

namespace FurtherProofs.MonopoleKnot

section Slice

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The extended Hessians on sections are the opposite ones. -/
theorem sliceOperator_opposite (h : AreOpposite e e' u u' q q') {x x' : MonopoleFloer.Field Y}
    (hxx' : x' = oppositeField x)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u))
    (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he' u'))
    (hq : IsSmoothMap q) (hq' : IsSmoothMap q') (hx : IsSmoothField x) (hx' : IsSmoothField x')
    (v : FrameFields he SpinorPair) (w : FrameFields he' SpinorPair)
    (hvw : ∀ y, w y = spinorPairReverse (v y)) (y : Y) :
    sliceOperator hn' hq' hx' w y = -spinorPairReverse (sliceOperator hn hq hx v y) := by
  subst hxx'
  have h1 : extendedSection.symm ⇑w = oppositeExtended (extendedSection.symm ⇑v) :=
    (LinearEquiv.symm_apply_eq _).2 (funext fun y => by
      rw [extendedSection_oppositeExtended, LinearEquiv.apply_symm_apply, hvw])
  rw [coe_sliceOperator, coe_sliceOperator, h1, h.pairHessian he he', map_neg, Pi.neg_apply,
    extendedSection_oppositeExtended]

end Slice

namespace SliceDatum

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice} {k : ℤ}

/-- **Large constant spinors**: the extended Hessian has no kernel. -/
theorem eventually_injective_spinor (D : SliceDatum) {c : MonopoleFloer.Field D.Slice}
    (hc : D.perturbation = fun _ => c) : ∀ᶠ t : ℝ in atTop, Function.Injective
      (perturbed (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
        (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one)
          (D.zeroPart (0, fun _ => (t : ℍ[ℝ])))) := by
  have hσ := isCliffordSystem_sliceSymbol
  have hn := imQ_direction_mem_gaugeGroup D
  let x : MonopoleFloer.Field D.Slice := (0, fun _ => 1)
  have hx : IsSmoothField x := ⟨contMDiff_const, contMDiff_const⟩
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun y =>
      massTerm (x.2 y * imQ (SeibergWitten.direction D.isLocalFrameOn D.field y)) :=
    contMDiff_clm_of_apply fun v => (massTerm.flip v).contMDiff.comp
      (hn.1.congr fun y => one_mul _)
  have h2 (y : D.Slice) (v : SpinorPair) : 1 * ‖v‖ ≤
      ‖massTerm (x.2 y * imQ (SeibergWitten.direction D.isLocalFrameOn D.field y)) v‖ := by
    have h3 : ‖x.2 y * imQ (SeibergWitten.direction D.isLocalFrameOn D.field y)‖ = 1 :=
      (congrArg norm (one_mul _)).trans (hn.2 y)
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_massTerm_sq, h3, one_pow,
      one_mul]
  obtain ⟨t₀, h⟩ := exists_forall_mul_norm_le D.isLocalFrameOn hσ h1 (fun _ => inner_massTerm _)
    (fun _ k v => by rw [sliceSymbol_massTerm, neg_neg]) one_pos h2
      (coeFn_zeroPart_sub_zeroPart hc hx) ‖D.zeroPart (x.1, 0)‖
  filter_upwards [eventually_ge_atTop (max 1 t₀)] with t ht
  have h3 : ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field D.Slice) = (x.1, t • x.2) :=
    Prod.ext rfl (funext fun y => Algebra.algebraMap_eq_smul_one (A := ℍ[ℝ]) t)
  rw [h3, zeroPart_smul hc hx]
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have h4 := h t ((le_max_right _ _).trans ht) _ le_rfl a
  rw [ha, norm_zero] at h4
  have h5 : 0 < 1 * t / 2 := by linarith [(le_max_left _ _).trans ht]
  exact (map_eq_zero_iff _ (compactResolvent_diracL hσ D.isLocalFrameOn
    isFrameChange_one).injective).1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h4 h5))

/-- **Degrees** for the opposite orientation. -/
theorem HasDegree.opposite (hk : D.HasDegree x k)
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (hN : MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation
      (blowUp D.frame x)) :
    D.opposite.HasDegree (oppositeField x) (-k) := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.opposite.isLocalFrameOn
  have hσ := isCliffordSystem_sliceSymbol
  have hcr := compactResolvent_diracL hσ D.isLocalFrameOn
    (isFrameChange_one (I := 𝓡 3) (M := D.Slice))
  have hcr' := compactResolvent_diracL hσ D.opposite.isLocalFrameOn
    (isFrameChange_one (I := 𝓡 3) (M := D.Slice))
  obtain ⟨U, hU, hi⟩ := exists_intertwines_turn D.isLocalFrameOn D.opposite.isLocalFrameOn
    spinorPairReverse rfl hσ spinorPairReverse_sliceSymbol
  have hx' : IsSmoothField (oppositeField x) := ⟨hx.smooth.1.neg, hx.smooth.2⟩
  have h0 : AreOpposite D.frame D.opposite.frame D.field D.opposite.field 0 0 :=
    { D.areOpposite with perturbation := fun _ => Prod.ext (by simp [oppositeField]) neg_zero.symm }
  have h1 (f) : D.opposite.zeroPart (oppositeField x) (U f) = -U (D.zeroPart x f) :=
    (isZeroPart_zeroPart hx.smooth).apply_turn rfl hU hσ hi
      (isZeroPart_zeroPart (D := D.opposite) hx')
        (sliceOperator_opposite D.areOpposite rfl _ _ _ _ _ _) f
  unfold HasDegree HasFlow at hk ⊢
  filter_upwards [hk, D.unperturbed.eventually_injective_spinor (c := 0) rfl] with t ht ht'
  rw [← ht]
  have hs : IsSmoothField ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field D.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have hs' : ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field D.Slice) =
    oppositeField (0, fun _ => (t : ℍ[ℝ])) := Prod.ext neg_zero.symm rfl
  have h2 (f) : D.opposite.unperturbed.zeroPart (0, fun _ => (t : ℍ[ℝ])) (U f) =
      -U (D.unperturbed.zeroPart (0, fun _ => (t : ℍ[ℝ])) f) :=
    (isZeroPart_zeroPart (D := D.unperturbed) hs).apply_turn rfl hU hσ hi
      (isZeroPart_zeroPart (D := D.opposite.unperturbed) hs)
        (sliceOperator_opposite h0 hs' _ _ _ _ _ _) f
  exact boundedFlow_neg_of_intertwines hcr hcr' hi h1 h2
    (zeroPart_mem_symmOps hx.smooth) (zeroPart_mem_symmOps (D := D.unperturbed) hs)
    (zeroPart_mem_symmOps (D := D.opposite) hx')
    (zeroPart_mem_symmOps (D := D.opposite.unperturbed) hs)
    (injective_perturbed_zeroPart hx hN) ht'

end SliceDatum

end FurtherProofs.MonopoleKnot
