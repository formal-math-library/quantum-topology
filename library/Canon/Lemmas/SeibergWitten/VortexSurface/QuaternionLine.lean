/-
The linearised monopole equations over a cylinder, made complex linear, in terms of quaternions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedMultiples
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearOperators
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Deformed monopole equations in terms of quaternions

The linearised monopole equations over a cylinder are made complex linear at some times.  On fields
with values in the quaternions they are the deformed linearised Seiberg-Witten equations, up to the
derivative of the perturbation.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_line_deformedPath_sub_le`: the comparison.
-/

open FarTopology.InstantonClosed (FrameFields)
open Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.VortexSurface Set
open UniformSpace WithLp
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- Differences of square integrable functions whose values are close. -/
private theorem norm_sub_le_of_ae_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {E : Type*}
    [NormedAddCommGroup E] {f g h : Lp E 2 μ} {x y z : X → E} (hf : f =ᵐ[μ] x) (hg : g =ᵐ[μ] y)
    (hh : h =ᵐ[μ] z) {C : ℝ} (H : ∀ t, ‖x t - y t‖ ≤ C * ‖z t‖) : ‖f - g‖ ≤ C * ‖h‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf, hg, hh, Lp.coeFn_sub f g] with t h1 h2 h3 h4
  rw [h4, Pi.sub_apply, h1, h2, h3]
  exact H t

namespace SliceDatum

open InstantonKnot

variable {D : SliceDatum}

variable (D) in
/-- The values of test fields and of sections. -/
theorem exists_section_isometry : ∃ L : D.Slice → SpinorPair ≃ₗᵢ[ℝ] SlicePair,
    (∀ V p, slicePair (D.quaternionPath V p) = L p.2 (V p.1 p.2)) ∧
      ∀ (g : FrameFields D.isLocalFrameOn SpinorPair) y, D.sectionEquiv g y = L y (g y) := by
  choose A hA using D.exists_isometry
  have h1 (V : ℝ → D.Slice → SpinorPair) (p : ℝ × D.Slice) :
      slicePair (D.quaternionPath V p) = ((A p.2).trans slicePair) (V p.1 p.2) :=
    congrArg slicePair ((hA p.2 p.1 _ _).trans (congrArg (A p.2)
      (congrFun (extendedSection.apply_symm_apply (V p.1)) p.2)))
  exact ⟨fun y => (A y).trans slicePair, h1, fun g y => h1 (fun _ => g) (0, y)⟩

section Paths

variable {V : ℝ → D.Slice → SpinorPair}

/-- Test fields as smooth sections. -/
theorem isSmooth_slicePair (hV : IsTestField univ V) :
    D.pairs.cylinder.IsSmooth fun p => slicePair (D.quaternionPath V p) :=
  D.isParallel_slicePair.isSmooth (isSmooth_path.2 (isSmoothFamily_triple hV.1))

/-- The derivative in the time. -/
theorem deriv_path_apply {L : D.Slice → SpinorPair ≃ₗᵢ[ℝ] SlicePair}
    (hL : ∀ V p, slicePair (D.quaternionPath V p) = L p.2 (V p.1 p.2)) (hV : IsTestField univ V)
    (t : ℝ) (y : D.Slice) : (isSmooth_slicePair hV).cylinder_deriv_zero.path t y =
      L y (deriv (fun s => V s y) t) := by
  refine (MetricBundle.cylinder_deriv_zero ((isSmooth_slicePair hV).isDiffAt (t, y))).trans ?_
  simp only [hL]
  exact ((L y).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (IsSmoothFunctionFamily.differentiableAt hV.1 y t).hasDerivAt).deriv

end Paths

variable {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : IsComplexField D.pairs slicePairSymbol (structureOf G)) {v : D.Slice → Fin 3 → ℝ}
  (hv : D.IsTurnStructure G v) {L : D.Slice → SpinorPair ≃ₗᵢ[ℝ] SlicePair}
  (hL : ∀ V p, slicePair (D.quaternionPath V p) = L p.2 (V p.1 p.2))

include hv hL in
/-- The complex structure at a point. -/
private theorem structureOf_apply (y : D.Slice) (x : SpinorPair) : structureOf G y (L y x) =
    L y (-VortexSurface.turnPair (v y) (direction D.isLocalFrameOn D.field y) x) := by
  have h := hv (fun _ _ => x) (0, y)
  rwa [hL, hL] at h

section Hessian

variable {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)

/-- The direction of the spin-c structure is smooth. -/
private theorem contMDiff_normal :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field) :=
  SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero

/-- The extended Hessian without the perturbation. -/
private def freeHessian (t : ℝ) : Module.End ℝ (SmoothSection D.pairs) :=
  D.sectionEquiv.toLinearEquiv.conj (sliceOperator contMDiff_normal isSmoothMap_zero
    (isSmoothField_slice hz t))

/-- The derivative of the perturbation. -/
private def error (t : ℝ) : Module.End ℝ (SmoothSection D.pairs) :=
  D.sectionEquiv.toLinearEquiv.conj (perturbationOperator D.isTame.smooth
    (isSmoothField_slice hz t))

/-- The extended Hessian as a sum. -/
private theorem hessian_eq_freeHessian_add (t : ℝ) :
    D.hessian (isSmoothField_slice hz t) = freeHessian hz t + error hz t :=
  (congrArg D.sectionEquiv.toLinearEquiv.conj (sliceOperator_eq_add contMDiff_normal
    D.isTame.smooth (isSmoothField_slice hz t))).trans (map_add _ _ _)

variable (hL' : ∀ (g : FrameFields D.isLocalFrameOn SpinorPair) y, D.sectionEquiv g y = L y (g y))

include hL hL' in
/-- The linearised equations as an evolution equation. -/
private theorem pathHessian_apply {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    (t : ℝ) (y : D.Slice) : L y (pathHessian D.isLocalFrameOn D.field 1
        (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V t y) =
      ((isSmooth_slicePair hV).cylinder_deriv_zero.path t +
        freeHessian hz t ((isSmooth_slicePair hV).path t)) y := by
  rw [pathHessian_one_eq contMDiff_normal isSmoothMap_zero rfl (isSmoothField_slice hz t)
    (IsSmoothFunctionFamily.contMDiff hV.1 t), map_add, ← deriv_path_apply hL hV]
  refine congrArg (_ + ·) ?_
  set g : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk D.isLocalFrameOn (V t) (IsSmoothFunctionFamily.contMDiff hV.1 t)
  have h1 : freeHessian hz t ((isSmooth_slicePair hV).path t) = D.sectionEquiv
      (sliceOperator contMDiff_normal isSmoothMap_zero (isSmoothField_slice hz t) g) :=
    congrArg (fun g => D.sectionEquiv (sliceOperator contMDiff_normal isSmoothMap_zero
      (isSmoothField_slice hz t) g)) (D.sectionEquiv.symm_apply_apply g)
  exact (hL' _ y).symm.trans (DFunLike.congr_fun h1.symm y)

variable {a : MonopoleFloer.Field D.Slice} {η : ℝ} {t : ℝ}

/-- The derivative of the perturbation is small. -/
private theorem norm_error_le (hq : ∀ h, IsSmoothField h → fieldNorm D.frame 0
      (fieldDerivative (D.perturbation - fun _ => a) ![h] (z t)) ≤ η * fieldNorm D.frame 0 h)
    (s : SmoothSection D.pairs) : ‖error hz t s‖ ≤ 2 * η * ‖s‖ := by
  obtain ⟨f, rfl⟩ := D.sectionEquiv.surjective s
  have h1 : error hz t (D.sectionEquiv f) = D.sectionEquiv (perturbationOperator D.isTame.smooth
      (isSmoothField_slice hz t) f) :=
    congrArg (fun g => D.sectionEquiv (perturbationOperator D.isTame.smooth
      (isSmoothField_slice hz t) g)) (D.sectionEquiv.symm_apply_apply f)
  have h2 (h : MonopoleFloer.Field D.Slice) : fieldDerivative (D.perturbation - fun _ => a) ![h]
      (z t) = fieldDerivative D.perturbation ![h] (z t) :=
    Prod.ext (funext fun y => deriv_sub_const _) (funext fun y => deriv_sub_const _)
  simp only [h2] at hq
  rw [h1, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact norm_perturbationOperator_le D.isTame.smooth (isSmoothField_slice hz t)
    (nonneg_of_fieldNorm_le D.isLocalFrameOn hq) hq f

end Hessian

section Terms

/-- Half of the sum of two terms, from half of their difference. -/
private theorem combine {C : Type*} [AddCommGroup C] [Module ℝ C] {p q r l m w : C}
    (h1 : p + q = r) (h2 : l + q = (1 / 2 : ℝ) • (r - m)) (c δ : ℝ) :
    q + (p + c • (l - δ • w - p)) = r - c • ((1 / 2 : ℝ) • (r + m) + δ • w) := by
  rw [eq_sub_of_add_eq h1, eq_sub_of_add_eq h2]
  module

/-- The deformed terms in the completion. -/
private theorem coe_combine (r m w : SmoothSection D.pairs) (c δ : ℝ) :
    ((r - c • ((1 / 2 : ℝ) • (r + m) + δ • w) : SmoothSection D.pairs) :
      Completion (SmoothSection D.pairs)) = r - c • ((1 / 2 : ℝ) • (r + m) + δ • w) := by
  rw [Completion.coe_sub, Completion.coe_smul, Completion.coe_add, Completion.coe_smul,
    Completion.coe_add, Completion.coe_smul]

variable {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)

/-- The extended Hessian from its term of order zero. -/
private theorem limitTerm_add (u : SmoothSection D.pairs) : D.limitTerm hx u +
      (D.isParallelSymbol_slicePairSymbol.operator u : SmoothSection D.pairs) =
        ((D.hessian hx u : SmoothSection D.pairs) : Completion (SmoothSection D.pairs)) := by
  rw [D.limitTerm_coe hx, ← Completion.coe_add, sub_add_cancel]

/-- The deformed terms as complex linear parts. -/
private theorem exists_linearPart (δ : ℝ) :
    ∃ b, hG.IsLinearTerm D.isParallelSymbol_slicePairSymbol b ∧
      ∀ β, deformedTerm hG δ β = hG.linearPart b β - δ • D.spinorTerm :=
  ⟨_, Exists.choose_spec _, fun _ => rfl⟩

/-- The complex linear part of the extended Hessian. -/
private theorem linearPart_limitTerm_add {b : D.ZeroTerm}
    (hb : hG.IsLinearTerm D.isParallelSymbol_slicePairSymbol b) (u : SmoothSection D.pairs) :
    hG.linearPart b (D.limitTerm hx) u +
      (D.isParallelSymbol_slicePairSymbol.operator u : SmoothSection D.pairs) = (1 / 2 : ℝ) •
        (((D.hessian hx u : SmoothSection D.pairs) : Completion (SmoothSection D.pairs)) -
          (hG.sections (D.hessian hx (hG.sections u)) : SmoothSection D.pairs)) := by
  rw [hG.linearPart_add_operator hb, limitTerm_add, limitTerm_add, hG.term_coe]

/-- The deformed terms on smooth sections. -/
private theorem deformedTerm_apply (c δ : ℝ) {u w : SmoothSection D.pairs}
    (hw : ∀ y, w y = toLp 2 (0, (u y).snd)) :
    ((D.isParallelSymbol_slicePairSymbol.operator u : SmoothSection D.pairs) :
      Completion (SmoothSection D.pairs)) + (D.limitTerm hx u +
        c • (deformedTerm hG δ (D.limitTerm hx) u - D.limitTerm hx u)) =
      ((D.hessian hx u - c • ((1 / 2 : ℝ) • (D.hessian hx u +
        hG.sections (D.hessian hx (hG.sections u))) + δ • w) : SmoothSection D.pairs) :
          Completion (SmoothSection D.pairs)) := by
  obtain ⟨b, hb, hδ⟩ := exists_linearPart hG δ
  have h3 : D.spinorTerm u = w := by
    obtain ⟨w', h3, h4⟩ := exists_spinorTerm_coe u
    rw [h3]
    exact congrArg _ (DFunLike.ext _ _ fun y => (h4 y).trans (hw y).symm)
  have h5 : deformedTerm hG δ (D.limitTerm hx) u = hG.linearPart b (D.limitTerm hx) u -
      δ • (w : Completion (SmoothSection D.pairs)) := by
    rw [hδ, ← h3]
    rfl
  rw [h5]
  exact (combine (limitTerm_add hx u) (linearPart_limitTerm_add hG hx hb u) c δ).trans
    (coe_combine _ _ _ c δ).symm

end Terms

/-- The derivative of a turned path. -/
private theorem deriv_turnPair {a b : Fin 3 → ℝ} {g : ℝ → SpinorPair} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) : deriv (fun s => VortexSurface.turnPair a b (g s)) t =
      VortexSurface.turnPair a b (deriv g t) := by
  let C : SpinorPair →L[ℝ] SpinorPair := LinearMap.toContinuousLinearMap
    { toFun := VortexSurface.turnPair a b
      map_add' := fun x y => ofLp_injective 2 (Prod.ext (add_mul _ _ _) (add_mul _ _ _))
      map_smul' := fun c x => ofLp_injective 2 (Prod.ext (smul_mul_assoc _ _ _)
        (smul_mul_assoc _ _ _)) }
  exact (C.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).deriv

section Turned

variable {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
  (hV' : IsTestField univ fun t y =>
    VortexSurface.turnPair (v y) (direction D.isLocalFrameOn D.field y) (V t y))

include hv in
/-- A turned test field. -/
private theorem path_turnPair (t : ℝ) : (isSmooth_slicePair hV').path t =
      -hG.sections ((isSmooth_slicePair hV).path t) ∧
    (isSmooth_slicePair hV').cylinder_deriv_zero.path t =
      -hG.sections ((isSmooth_slicePair hV).cylinder_deriv_zero.path t) := by
  obtain ⟨L, hL, -⟩ := D.exists_section_isometry
  have h1 (p : ℝ × D.Slice) : slicePair (D.quaternionPath (fun t y =>
      VortexSurface.turnPair (v y) (direction D.isLocalFrameOn D.field y) (V t y)) p) =
        -structureOf G p.2 (slicePair (D.quaternionPath V p)) := by
    rw [hL, hL, structureOf_apply hv hL, map_neg, neg_neg]
  have h3 (s : SmoothSection D.pairs) (y : D.Slice) :
      (-hG.sections s) y = -structureOf G y (s y) := rfl
  constructor
  · refine DFunLike.ext _ _ fun y => ?_
    rw [h3, MetricBundle.IsSmooth.path_apply, MetricBundle.IsSmooth.path_apply]
    exact h1 (t, y)
  · refine DFunLike.ext _ _ fun y => ?_
    refine (deriv_path_apply hL hV' t y).trans (Eq.trans ?_
      (h3 ((isSmooth_slicePair hV).cylinder_deriv_zero.path t) y).symm)
    rw [deriv_path_apply hL hV]
    rw [structureOf_apply hv hL, map_neg, neg_neg,
      deriv_turnPair (IsSmoothFunctionFamily.differentiableAt hV.1 y t)]

include hL in
/-- The projection to the spinors. -/
private theorem toLp_snd_apply (y : D.Slice) (x : SpinorPair) (δ : ℝ) :
    L y (toLp 2 (0, δ • x.snd)) = δ • toLp 2 (0, (L y x).snd) := by
  have h1 (x : SpinorPair) : L y x = D.toSection (extendedSection.symm fun _ => x) y :=
    (hL (fun _ _ => x) (0, y)).symm
  have h2 : (toLp 2 (0, δ • x.snd) : SpinorPair) = δ • toLp 2 (0, x.snd) :=
    ofLp_injective 2 (Prod.ext (smul_zero δ).symm rfl)
  rw [h2, map_smul, h1, h1 x]
  refine congrArg (δ • ·) (ofLp_injective 2 (Prod.ext (ofLp_injective 2 (Prod.ext ?_ ?_)) rfl))
  · exact neg_zero
  · refine ofLp_injective 2 (funext fun i => ?_)
    fin_cases i <;> simp [extendedSection, toSection]

include hv hL in
/-- The deformed equations at a point. -/
private theorem deformed_apply {d u w : SmoothSection D.pairs}
    {H : Module.End ℝ (SmoothSection D.pairs)} {y : D.Slice} {P P' x : SpinorPair} (c δ : ℝ)
    (hP : L y P = (d + H u) y) (hP' : L y P' = (-hG.sections d + H (-hG.sections u)) y)
    (hx : u y = L y x) (hw : w y = toLp 2 (0, (u y).snd)) :
    L y (P - c • ((1 / 2 : ℝ) • (P + VortexSurface.turnPair (v y)
      (direction D.isLocalFrameOn D.field y) P') + toLp 2 (0, δ • x.snd))) =
        (d + H u - c • ((1 / 2 : ℝ) • (H u + hG.sections (H (hG.sections u))) + δ • w)) y := by
  have h6 : H u + hG.sections (H (hG.sections u)) =
      d + H u + -hG.sections (-hG.sections d + H (-hG.sections u)) := by
    rw [map_neg, ← neg_add, map_neg, neg_neg, map_add, hG.sections_sections]
    abel
  rw [h6]
  generalize -hG.sections d + H (-hG.sections u) = S at *
  generalize d + H u = R at *
  have h7 : (R - c • ((1 / 2 : ℝ) • (R + -hG.sections S) + δ • w)) y =
      R y - c • ((1 / 2 : ℝ) • (R y + -structureOf G y (S y)) + δ • w y) := rfl
  rw [h7, ← hP, ← hP', hw, hx, structureOf_apply hv hL, map_neg, neg_neg, ← toLp_snd_apply hL,
    ← map_add, ← map_smul, ← map_add, ← map_smul, ← map_sub]

include hv hV' in
/-- The deformed equations on the slices. -/
private theorem path_deformedHessian {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    {θ : ℝ → ℝ} {δ : ℝ} (hW : IsTestField univ (deformedHessian D.isLocalFrameOn D.field
      (fun _ => v) 1 (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) θ δ V)) (t : ℝ)
    {w : SmoothSection D.pairs}
    (hw : ∀ y, w y = toLp 2 (0, ((isSmooth_slicePair hV).path t y).snd)) :
    (isSmooth_slicePair hW).path t = (isSmooth_slicePair hV).cylinder_deriv_zero.path t +
      freeHessian hz t ((isSmooth_slicePair hV).path t) - θ t • ((1 / 2 : ℝ) •
        (freeHessian hz t ((isSmooth_slicePair hV).path t) + hG.sections
          (freeHessian hz t (hG.sections ((isSmooth_slicePair hV).path t)))) + δ • w) := by
  obtain ⟨L, hL, hL'⟩ := D.exists_section_isometry
  obtain ⟨h1, h2⟩ := path_turnPair hG hv hV hV' t
  refine DFunLike.ext _ _ fun y => (hL _ (t, y)).trans (deformed_apply hG hv hL (θ t) δ
    (pathHessian_apply hL hz hL' hV t y) ?_ (hL V (t, y)) (hw y))
  rw [pathHessian_apply hL hz hL' hV' t y, h1, h2]

end Turned

section Assembly

include hG hv in
/-- The values of the deformed equations at a test field. -/
private theorem isTestField_deformedHessian {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (δ : ℝ)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ (deformedHessian D.isLocalFrameOn D.field (fun _ => v) 1
      (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) θ δ V) := by
  obtain ⟨hv', -⟩ := hv.contMDiff_and_dotProduct_self hG
  have turn {W : ℝ → D.Slice → SpinorPair} (hW : IsTestField univ W) :=
    isTestField_turnPair (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero hv' hW
  have hess {W : ℝ → D.Slice → SpinorPair} (hW : IsTestField univ W) :=
    IsTestField.pathHessian (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero
      (A := fun t y => imQ ((z t).1 y)) (φ := fun t => (z t).2) (imQCLM.contMDiff.comp hz.1)
        hz.2 hW 1
  have add {W W' : ℝ → D.Slice → SpinorPair} (hW : IsTestField univ W)
      (hW' : IsTestField univ W') : IsTestField univ fun t y => W t y + W' t y :=
    ⟨hW.1.add hW'.1, hW.2.1.add hW'.2.1, subset_univ _⟩
  have h1 : IsTestField univ fun t y => (toLp 2 (0, δ • (V t y).snd) : SpinorPair) :=
    hV.of_eq_zero ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_const.prodMk_space ((δ • WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1)))
        fun t y h => by simp [h]
  have h2 := add ((add (hess hV) (turn (hess (turn hV)))).smul (1 / 2)) h1
  exact (hess hV).sub (h2.of_eq_zero ((hθ.contMDiff.comp contMDiff_fst).smul h2.1)
    fun t y h => (congrArg (θ t • ·) h).trans (smul_zero _))

/-- A small operator minus a multiple of the part that is not complex linear. -/
private theorem norm_error_sub_smul_le {E : Module.End ℝ (SmoothSection D.pairs)} {C c : ℝ}
    (hE : ∀ s, ‖E s‖ ≤ C * ‖s‖) (hc : c ∈ Icc 0 1) (u : SmoothSection D.pairs) :
    ‖E u - c • (1 / 2 : ℝ) • (E u + hG.sections (E (hG.sections u)))‖ ≤ C * ‖u‖ := by
  have h1 : E u - c • (1 / 2 : ℝ) • (E u + hG.sections (E (hG.sections u))) =
      (1 - c / 2) • E u - (c / 2) • hG.sections (E (hG.sections u)) := by
    module
  have h2 : ‖hG.sections (E (hG.sections u))‖ ≤ C * ‖u‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact (hE _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg
      (sub_nonneg.2 ((div_le_one₀ zero_lt_two).2 (hc.2.trans one_le_two))),
    Real.norm_of_nonneg (div_nonneg hc.1 zero_le_two)]
  nlinarith [hc.1, hc.2, mul_le_mul_of_nonneg_left (hE u) (show 0 ≤ 1 - c / 2 from sub_nonneg.2
      ((div_le_one₀ zero_lt_two).2 (hc.2.trans one_le_two))),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ c / 2 from div_nonneg hc.1 zero_le_two)]

/-- Operators whose difference is small have close deformations. -/
private theorem norm_coe_add_sub_le {H H' E : Module.End ℝ (SmoothSection D.pairs)}
    (h : H = H' + E) {C c δ : ℝ} (hE : ∀ s, ‖E s‖ ≤ C * ‖s‖) (hc : c ∈ Icc 0 1)
    {d u w : SmoothSection D.pairs} {x : Completion (SmoothSection D.pairs)}
    (hx : x = ((H u - c • ((1 / 2 : ℝ) • (H u + hG.sections (H (hG.sections u))) + δ • w) :
      SmoothSection D.pairs) : Completion (SmoothSection D.pairs))) :
    ‖(d : Completion (SmoothSection D.pairs)) + x - ((d + H' u - c • ((1 / 2 : ℝ) • (H' u +
      hG.sections (H' (hG.sections u))) + δ • w) : SmoothSection D.pairs) :
        Completion (SmoothSection D.pairs))‖ ≤ C * ‖u‖ := by
  have h1 : d + (H u - c • ((1 / 2 : ℝ) • (H u + hG.sections (H (hG.sections u))) + δ • w)) -
      (d + H' u - c • ((1 / 2 : ℝ) • (H' u + hG.sections (H' (hG.sections u))) + δ • w)) =
        E u - c • (1 / 2 : ℝ) • (E u + hG.sections (E (hG.sections u))) := by
    rw [h, LinearMap.add_apply, LinearMap.add_apply, map_add]
    module
  rw [hx, ← Completion.coe_add, ← Completion.coe_sub, Completion.norm_coe, h1]
  exact norm_error_sub_smul_le hG hE hc u

include hv in
/-- The difference of the equations at a time. -/
private theorem norm_coe_sub_le {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    {a : MonopoleFloer.Field D.Slice} {η : ℝ} {t : ℝ} (hq : ∀ h, IsSmoothField h →
      fieldNorm D.frame 0 (fieldDerivative (D.perturbation - fun _ => a) ![h] (z t)) ≤
        η * fieldNorm D.frame 0 h) {θ : ℝ → ℝ} (hθ : θ t ∈ Icc 0 1) (δ : ℝ)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    (hW : IsTestField univ (deformedHessian D.isLocalFrameOn D.field
      (fun _ => v) 1 (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) θ δ V)) :
    ‖((((isSmooth_slicePair hV).cylinder_deriv_zero.path t +
        D.isParallelSymbol_slicePairSymbol.operator ((isSmooth_slicePair hV).path t) :
          SmoothSection D.pairs) : Completion (SmoothSection D.pairs)) +
      (D.limitTerm (isSmoothField_slice hz t) + θ t • (deformedTerm hG δ
        (D.limitTerm (isSmoothField_slice hz t)) - D.limitTerm (isSmoothField_slice hz t)))
          ((isSmooth_slicePair hV).path t)) - ((isSmooth_slicePair hW).path t)‖ ≤
            2 * η * ‖(isSmooth_slicePair hV).path t‖ := by
  obtain ⟨hv', -⟩ := hv.contMDiff_and_dotProduct_self hG
  have hV' := isTestField_turnPair (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero hv' hV
  obtain ⟨w, -, hw⟩ := exists_spinorTerm_coe ((isSmooth_slicePair hV).path t)
  rw [path_deformedHessian hG hv hV hV' hz hW t hw, Completion.coe_add, add_assoc]
  exact norm_coe_add_sub_le hG (hessian_eq_freeHessian_add hz t)
    (norm_error_le hz hq) hθ
      (deformedTerm_apply hG (isSmoothField_slice hz t) (θ t) δ hw)

/-- Test fields as functions of the time. -/
private theorem coeFn_sliceEquiv_pairLp {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    {f : Lp PairSpace 2 D.metric.cylinder.volume}
    (hf : f =ᵐ[D.metric.cylinder.volume] D.quaternionPath V) :
    D.pairs.sliceEquiv (D.pairLp f) =ᵐ[volume] fun t =>
      ((isSmooth_slicePair hV).path t : Completion (SmoothSection D.pairs)) := by
  refine (isSmooth_slicePair hV).coeFn_sliceEquiv ?_
  filter_upwards [coeFn_pairLp f, hf] with p h1 h2
  rw [h1, h2]

/-- Pairs and triples have the same norms. -/
private theorem norm_sliceEquiv_pairLp (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    ‖D.pairs.sliceEquiv (D.pairLp f)‖ = ‖f‖ := by
  have h1 : ‖D.pairLp f‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg _ (eLpNorm_congr_norm_ae ?_)
    filter_upwards [coeFn_pairLp f] with p hp
    rw [hp, slicePair.norm_map]
  exact (LinearIsometryEquiv.norm_map D.pairs.sliceEquiv (D.pairLp f)).trans h1

/-- Differences as functions of the time. -/
private theorem sliceEquiv_pairLp_sub (f g : Lp PairSpace 2 D.metric.cylinder.volume) :
    D.pairs.sliceEquiv (D.pairLp (f - g)) =
      D.pairs.sliceEquiv (D.pairLp f) - D.pairs.sliceEquiv (D.pairLp g) := by
  have h1 : D.pairLp (f - g) = D.pairLp f - D.pairLp g := D.pairLp.map_sub f g
  exact (congrArg D.pairs.sliceEquiv h1).trans (D.pairs.sliceEquiv.map_sub _ _)

/-- Differences of fields whose values at each time are close. -/
private theorem norm_sub_le_of_forall {f g h : Lp PairSpace 2 D.metric.cylinder.volume}
    {x y z : ℝ → Completion (SmoothSection D.pairs)}
    (hf : D.pairs.sliceEquiv (D.pairLp f) =ᵐ[volume] x)
    (hg : D.pairs.sliceEquiv (D.pairLp g) =ᵐ[volume] y)
    (hh : D.pairs.sliceEquiv (D.pairLp h) =ᵐ[volume] z) {C : ℝ}
    (H : ∀ t, ‖x t - y t‖ ≤ C * ‖z t‖) : ‖f - g‖ ≤ C * ‖h‖ := by
  have h1 := norm_sub_le_of_ae_eq hf hg hh H
  have h2 : ‖f - g‖ = ‖D.pairs.sliceEquiv (D.pairLp f) - D.pairs.sliceEquiv (D.pairLp g)‖ :=
    (norm_sliceEquiv_pairLp (f - g)).symm.trans (congrArg norm (sliceEquiv_pairLp_sub f g))
  have h3 : C * ‖D.pairs.sliceEquiv (D.pairLp h)‖ = C * ‖h‖ :=
    congrArg (C * ·) (norm_sliceEquiv_pairLp h)
  exact h2.trans_le (h1.trans_eq h3)

end Assembly

include hv in
/-- **The deformed equations** over the cylinder in terms of quaternions. -/
theorem exists_norm_line_deformedPath_sub_le {a : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) {B : ℝ →ᵇ D.ZeroTerm}
    (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice hz t)) {η : ℝ}
    (hq : ∀ t h, IsSmoothField h → fieldNorm D.frame 0
      (fieldDerivative (D.perturbation - fun _ => a) ![h] (z t)) ≤ η * fieldNorm D.frame 0 h)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, θ t ∈ Icc 0 1) (δ : ℝ)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    ∃ J : D.spinc.pairs.jets, D.spinc.pairs.jetValue J = D.quaternionLp V ∧
      ‖D.line (deformedPath hG δ θ B) J - D.quaternionLp (deformedHessian D.isLocalFrameOn D.field
        (fun _ => v) 1 (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) θ δ V)‖ ≤
          2 * η * ‖D.spinc.pairs.jetValue J‖ := by
  have hW := isTestField_deformedHessian hG hv hz hθ δ hV
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have hq' {W : ℝ → D.Slice → SpinorPair} (hW : IsTestField univ W) :
      D.quaternionLp W =ᵐ[D.metric.cylinder.volume] D.quaternionPath W :=
    (coeFn_quaternionLp hU (IsTestField.isCompactPath hW)).trans
      (.of_eq (quaternionPath_eq hU W).symm)
  obtain ⟨h1, h2⟩ := isSmooth_section hU hV
  obtain ⟨J, hJ⟩ := h1.exists_isJet h2
  rw [← quaternionPath_eq hU] at hJ
  refine ⟨J, Lp.ext (hJ.fst_ae_eq.trans (hq' hV).symm), ?_⟩
  have e1 := D.isParallelSymbol_slicePairSymbol.coeFn_sliceEquiv_evolution
    (B := deformedPath hG δ θ B) inner_slicePairSymbol slicePairSymbol_slicePairSymbol
      (isJet_pairJets hJ)
  rw [evolution_pairJets] at e1
  refine norm_sub_le_of_forall e1 (coeFn_sliceEquiv_pairLp hW (hq' hW))
    (coeFn_sliceEquiv_pairLp hV hJ.fst_ae_eq) fun t => ?_
  rw [Completion.norm_coe, deformedPath_apply hG hθ.continuous
    (C := 1) (fun t => abs_le.2 ⟨le_trans (by norm_num) (hθ' t).1, (hθ' t).2⟩), hB]
  exact norm_coe_sub_le hG hv hz (hq t) (hθ' t) δ hV hW

end SliceDatum

end FurtherProofs.MonopoleKnot
