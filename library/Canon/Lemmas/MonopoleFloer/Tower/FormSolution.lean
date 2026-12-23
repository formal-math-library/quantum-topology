/-
The linearised equation for one-forms along a flat connection.
-/
import Canon.Lemmas.MonopoleFloer.Tower.DiracVariation
import Canon.Lemmas.MonopoleFloer.Tower.WeightedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Solutions

/-!
# The linearised equation for one-forms

The extended Hessian at a flat connection, on triples of a function, a one-form and a spinor, has no
one-forms in its kernel if the flat connections are gauge equivalent.  So the linearised flow
equation has a decaying solution for each one-form with compact support in time.

## Main definition

* `MonopoleFloer.HasOneZero.term h hn`: the terms of order zero of the extended Hessian.

## Main results

* `MonopoleFloer.HasOneZero.form_eq_zero`: the kernel of the extended Hessian.
* `MonopoleFloer.HasOneZero.exists_formPath`: decaying solutions.
-/

open scoped ContDiff Quaternion
open Set Manifold MeasureTheory Module
open FurtherProofs FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

section Kernel

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a)

include h

/-- **The kernel of the extended Hessian** at the flat connection contains no one-forms. -/
theorem HasOneZero.form_eq_zero {w : Extended Y} (hw : IsSmoothExtended w)
    (h0 : pairHessian he u q (a, 0) w = 0) : w.2.1 = 0 := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  obtain ⟨c, b, η⟩ := w
  obtain ⟨hc, hb, hη⟩ := hw
  have h1 : orbitAdjoint he u (a, 0) (b, η) = 0 := congrArg Prod.fst h0
  have h2 (y : Y) (k : Fin 3) : frameCurl he (fun i z => b z i) k y = 2 * frameDeriv e k c y := by
    have h3 := congrFun (congrFun (congrArg (fun w : Extended Y => w.2.1) h0) y) k
    simp only [pairHessian, fieldDerivative_reducible h.contMDiff_field h.field_ne_zero h.isTame
      h.contMDiff hb hη, h.fieldDerivative_form hb, orbitDirection] at h3
    have h4 : frameCurl he (fun i z => b z i) k y + -2 * frameDeriv e k c y = 0 := h3
    linarith
  have hC : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => frameCurl he (fun i z => b z i) k y :=
    FrameHodge.contMDiff_frameCurl_pi he hb
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (0 : Y → ℍ[ℝ]) := contMDiff_const
  have h3 : ((fun y k => frameCurl he (fun i z => b z i) k y, 0) : Field Y) = 0 := by
    refine eq_zero_of_fieldInner_self he ⟨hC, hz⟩ ?_
    have h4 := FrameHodge.integral_sum_frameCurl_mul_eq_zero he hb
      (FrameHodge.contMDiff_frameDeriv_pi he hc) fun k y => frameCurl_frameDeriv he hc k y
    have h5 (y : Y) :
        ∑ k, frameCurl he (fun i z => b z i) k y * frameCurl he (fun i z => b z i) k y =
          2 * ∑ k, frameCurl he (fun i z => b z i) k y * frameDeriv e k c y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_left_comm, ← h2]
    simp only [fieldInner, Pi.zero_apply, inner_zero_right, zero_add, h5, integral_const_mul, h4,
      mul_zero]
  obtain ⟨f, hf, hbf⟩ := h.exists_eq_sub (a + b) (h.contMDiff.add hb) (by
    funext y k
    have h4 := starCurvature_add_smul (he := he) (u := u) h.contMDiff hb 1 y k
    have h5 : frameCurl he (fun i z => b z i) k y = 0 :=
      congrFun (congrFun (congrArg Prod.fst h3) y) k
    rw [one_smul, h5, h.starCurvature_eq_zero] at h4
    simpa using h4)
  have h4 : orbitDirection he u (a, 0) f = ((b, 0) : Field Y) := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · have h5 : a y k + b y k = a y k - 2 * frameDeriv e k f y := congrFun (congrFun hbf y) k
      simp only [orbitDirection]
      linarith
    · simp [orbitDirection, spinorSMul]
  have h5 := fieldInner_orbitDirection hn h.isSmoothField (h := ((b, η) : Field Y)) ⟨hb, hη⟩ hf
  rw [h1, h4] at h5
  refine congrArg Prod.fst (eq_zero_of_fieldInner_self he (x := ((b, 0) : Field Y)) ⟨hb, hz⟩ ?_)
  simpa [fieldInner] using h5

end Kernel

/-- A term at a fixed vector. -/
theorem isSmoothTerm_const {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
    {hT : SolvableOperator T} {K : S → End ℝ S} (hK : IsSmoothTerm hT K) (x : S) :
    IsSmoothTerm hT fun _ => K x where
  isSymmetric _ := hK.isSymmetric x
  exists_lift n hn := by
    obtain ⟨Λ, -, h⟩ := hK.exists_lift n hn
    exact ⟨fun _ => Λ (hT.embed n x), contDiff_const, fun _ => h x⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero e.isFrame u q a)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- The terms of order zero of the extended Hessian at the flat connection. -/
def HasOneZero.term : End ℝ (FrameFields e.isFrame SpinorPair) :=
  pairTerm hn h.isTame.isSmoothMap (pairSection e.isFrame h.isSmoothField)

omit [ConnectedSpace Y] in
/-- The extended Hessian at the flat connection. -/
theorem HasOneZero.symm_term_sub (v : FrameFields e.isFrame SpinorPair) :
    extendedSection.symm ⇑(h.term hn v - freeOperator hn v) =
      pairHessian e.isFrame u q (a, 0) (extendedSection.symm ⇑v) := by
  have h1 := congrArg Neg.neg (LinearMap.congr_fun
    (freeOperator_sub_pairTerm hn h.isTame.isSmoothMap h.isSmoothField) v)
  rw [LinearMap.sub_apply, neg_sub, LinearMap.neg_apply, neg_neg] at h1
  rw [term, h1, coe_sliceOperator, LinearEquiv.symm_apply_apply]

variable {hn}

/-- **Decaying solutions** for right hand sides without spinors and with compact support in time. -/
theorem HasOneZero.exists_formPath {β : ℝ → Y → Fin 3 → ℝ} (hβ : IsSmoothFunctionFamily β) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → β t = 0) :
    ∃ r > 0, ∃ p ∈ InstantonKnot.weightedPaths hT (-r) r,
      InstantonKnot.SolvesPath (freeOperator hn) (fun _ => h.term hn) (fun t => pairSection
        e.isFrame (x := ((β t, 0) : Field Y)) ⟨hβ.contMDiff t, contMDiff_const⟩) p := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  set f : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    pairSection e.isFrame (x := ((β t, 0) : Field Y)) ⟨hβ.contMDiff t, contMDiff_const⟩ with hf
  have hf1 : f ∈ InstantonKnot.weightedPaths hT (0 - 1) (0 + 1) :=
    mem_weightedPaths_of_eq_zero (hJ.contDiff_embed (isSmoothFamily_pathSection
      ⟨fun t => (β t, 0), hβ, contMDiff_const⟩)) (R := R) (fun t ht => FrameFields.ext'
        ((congrArg (fun b => extendedSection (0, ((b, 0) : Field Y))) (hR t ht)).trans
          (map_zero extendedSection))) _ _
  obtain ⟨r, hr, p, hp, hs⟩ := exists_solvesPath_of_inner_eq_zero hc
    (isSmoothTerm_const (isSmoothTerm_pairTerm hu hu0 hn h.isTame hT)
      (pairSection e.isFrame h.isSmoothField)) one_pos hf1 fun v c h1 h2 hv t => by
        have h3 := h.symm_term_sub hn v
        rw [show h.term hn v - freeOperator hn v = _ from hv, le_antisymm h2 h1, zero_smul] at h3
        have h4 := h.form_eq_zero (isSmoothExtended_symm v.contMDiff)
          (h3.symm.trans (map_zero extendedSection.symm))
        rw [FrameFields.inner_def]
        refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
        have h5 := inner_extendedSection (0, ((β t, 0) : Field Y)) (extendedSection.symm ⇑v) y
        rw [LinearEquiv.apply_symm_apply, h4] at h5
        exact h5.trans (by simp)
  exact ⟨r, hr, p, by simpa using hp, hs⟩

end MonopoleFloer
