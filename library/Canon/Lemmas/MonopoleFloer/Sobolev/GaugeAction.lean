/-
The action of gauge transformations on sections in every order.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.MonopoleFloer.BlownUp.PairField

/-!
# Gauge transformations in every order

In every order from the second on the product `i f φ` of a function and the spinor of a section is
continuous.  So is `exp (i f) φ`, in `f` and `φ` together: it is the exponential of the product.

## Main definitions

* `MonopoleFloer.orbitProduct hn f v`: the product.
* `MonopoleFloer.IsOrbitProduct hT n B`: the operator `B` is the product in the order `n`.

## Main results

* `MonopoleFloer.exists_isOrbitProduct`: the products.
* `MonopoleFloer.IsOrbitProduct.exp_apply`: gauge transformations are their exponentials.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

variable (hn) in
/-- The spinor of the section `v` times `i f`, for the function `f` of another section. -/
def orbitProduct (f v : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
  .mk e.isFrame _ (contMDiff_extendedSection (w := (0, 0, fun y => (extendedSection.symm ⇑f).1 y •
    spinorSMul (direction e.isFrame u y) Complex.I ((extendedSection.symm ⇑v).2.2 y)))
      ⟨contMDiff_const, contMDiff_const, (isSmoothExtended_symm f.contMDiff).1.smul
        (contMDiff_spinorSMul hn contMDiff_const (isSmoothExtended_symm v.contMDiff).2.2)⟩)

/-- The operator `B` is the product in the order `n`. -/
def IsOrbitProduct (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) (n : ℕ)
    (B : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair)) : Prop :=
  ∀ f v : FrameFields e.isFrame SpinorPair,
    B (hT.embed n f) (hT.embed n v) = hT.embed n (orbitProduct hn f v)

variable [T2Space Y] {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The products are continuous in every order from the second on. -/
theorem exists_isOrbitProduct [ConnectedSpace Y] {n : ℕ} (hn2 : 2 ≤ n) :
    ∃ B, IsOrbitProduct hT n B := by
  obtain ⟨J, hJ⟩ := exists_phaseOperator hu0 hT
  obtain ⟨B, hB⟩ := exists_bilinear_lift (isJetScale_freeOperator hu hu0 hn hT)
    (ContinuousLinearMap.lsmul ℝ ℝ ∘L .fst ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ]) ∘L
      (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])) hn2
  refine ⟨(B.flip.comp J).flip, fun f v => ?_⟩
  obtain ⟨j, hj, hJj⟩ := hJ v
  refine (congrArg (B (hT.embed n f)) (hJj n)).trans ((hB f j).trans (congrArg _
    (FrameFields.ext' (funext fun y => ?_))))
  rw [orbitProduct, FrameFields.coe_mk, FrameFields.coe_mk, hj, orbitDirection_one]
  refine (map_smul extendedValue ((extendedSection.symm ⇑f).1 y) (0, 0, spinorSMul
    (direction e.isFrame u y) Complex.I ((extendedSection.symm ⇑v).2.2 y))).symm.trans ?_
  rw [extendedSection_eq]
  simp

variable {n : ℕ} {B : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)} (hB : IsOrbitProduct hT n B)
include hB

/-- **Gauge transformations are exponentials** of the products with functions. -/
theorem IsOrbitProduct.exp_apply {f v w : FrameFields e.isFrame SpinorPair}
    (hw : ⇑w = extendedSection ((extendedSection.symm ⇑v).1, (extendedSection.symm ⇑v).2.1,
      fun y => spinorSMul (direction e.isFrame u y) (Complex.exp
        ((extendedSection.symm ⇑f).1 y * Complex.I)) ((extendedSection.symm ⇑v).2.2 y))) :
    NormedSpace.exp (B (hT.embed n f)) (hT.embed n v) = hT.embed n w := by
  -- the path of the transforms by `exp (i r f)`
  set ξ := (extendedSection.symm ⇑f).1
  set x := (extendedSection.symm ⇑v).2
  have hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ := (isSmoothExtended_symm f.contMDiff).1
  have hx : IsSmoothField x := (isSmoothExtended_symm v.contMDiff).2
  have hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => p.1 * ξ p.2 :=
    contMDiff_fst.mul (hξ.comp contMDiff_snd)
  have hz : IsSmoothFamily fun _ : ℝ => x := isSmoothFamily_const hx
  have hW := isSmoothFamily_gaugeField e.isFrame hu hu0 hz
    (G := fun r y => Complex.exp ((r * ξ y : ℝ) * Complex.I)) ((show ContDiff ℝ ∞ fun t : ℝ =>
      Complex.exp (t * Complex.I) from (Complex.ofRealCLM.contDiff.mul
        contDiff_const).cexp).comp_contMDiff hθ) fun t y => Complex.norm_exp_ofReal_mul_I _
  set W : ℝ → Field Y := fun r =>
    gaugeField e.isFrame u (fun y => Complex.exp ((r * ξ y : ℝ) * Complex.I)) x
  have hd (r : ℝ) (y : Y) : HasDerivAt (fun s => (W s).2 y)
      (ξ y • spinorSMul (direction e.isFrame u y) Complex.I ((W r).2 y)) r := by
    refine (hasDerivAt_timeDeriv hW r y).2.congr_deriv ?_
    have h1 := timeDeriv_gaugeField_exp e.isFrame hu0 (θ := fun r y => r * ξ y) hθ hz r
    have h2 : timeDeriv 1 (fun _ : ℝ => x) r = 0 := by
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_const _ _) (funext fun y => deriv_const _ _)
    rw [show timeDeriv 1 W r = _ from h1, h2]
    simp [turnField, orbitDirection, spinorSMul, W]
  let p (r : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := ((extendedSection.symm ⇑v).1, x.1, (W r).2))
      ⟨(isSmoothExtended_symm v.contMDiff).1, hx.1, (isSmoothField_slice hW r).2⟩)
  have hp (r : ℝ) : HasDerivAt (fun r => hT.embed n (p r)) (B (hT.embed n f) (hT.embed n (p r)))
      r := by
    rw [hB f (p r)]
    refine (isJetScale_freeOperator hu hu0 hn hT).hasDerivAt_embed
      (isSmoothFamily_extendedSection_iff.2 ⟨(isSmoothExtended_symm v.contMDiff).1.comp
        contMDiff_snd, hx.1.comp contMDiff_snd, hW.2⟩) (fun y => ?_) n
    rw [orbitProduct, FrameFields.coe_mk, FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
    exact (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hd r y)))
  set L := B (hT.embed n f)
  have h1 (r : ℝ) : HasDerivAt (fun r : ℝ => NormedSpace.exp ((1 - r) • L) (hT.embed n (p r))) 0
      r := by
    have h2 := (hasDerivAt_exp_smul_const L (1 - r)).scomp r ((hasDerivAt_id r).const_sub 1)
    refine (h2.clm_apply (hp r)).congr_deriv ?_
    simp
  have h2 := is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt)
    (fun r => (h1 r).deriv) 0 1
  have h3 : p 0 = v := FrameFields.ext' (by
    conv_rhs => rw [← extendedSection.apply_symm_apply ⇑v]
    refine congrArg extendedSection (Prod.ext rfl (Prod.ext rfl (funext fun y => ?_)))
    simp [W, gaugeField, spinorSMul, x])
  have h4 : p 1 = w := FrameFields.ext' (by
    rw [hw]
    refine congrArg extendedSection (Prod.ext rfl (Prod.ext rfl (funext fun y => ?_)))
    simp [W, gaugeField, x])
  simpa [h3, h4] using h2

end MonopoleFloer
