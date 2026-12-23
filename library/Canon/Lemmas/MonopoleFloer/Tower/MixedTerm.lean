/-
The variation of the Dirac operator along decaying one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Tower.DiracVariation
import Canon.Lemmas.MonopoleFloer.Tower.FormSolution

/-!
# The variation of the Dirac operator along paths

The variation of the Dirac operator at a flat connection along a path of one-forms, applied to a
fixed spinor, decays at the rates of the path.

## Main result

* `MonopoleFloer.HasOneZero.exists_mixedPath`
-/

open scoped Manifold ContDiff Quaternion
open FurtherProofs FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

omit [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The spinor part of a section. -/
theorem symm_fieldMul_sectionSpinor (v : FrameFields e.isFrame SpinorPair) :
    extendedSection.symm ⇑(fieldMul e (contMDiff_const (c := sectionSpinor)) v) =
      (0, 0, (extendedSection.symm ⇑v).2.2) := by
  have h0 : SeibergWitten.imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  refine extendedSection.symm_apply_eq.2 (funext fun y => ?_)
  have h1 := congrFun (extendedSection.apply_symm_apply ⇑v) y
  rw [fieldMul_apply, ← h1, extendedSection_apply, extendedSection_apply, sectionSpinor_apply]
  simp [h0]

variable (h : HasOneZero e.isFrame u q a)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

include h

/-- **The variation of the Dirac operator along weighted paths** of one-forms and functions has the
same weights. -/
theorem HasOneZero.exists_mixedPath {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) {r s : ℝ}
    {p : ℝ → FrameFields e.isFrame SpinorPair} (hp : p ∈ InstantonKnot.weightedPaths hT r s) :
    ∃ g ∈ InstantonKnot.weightedPaths hT r s, ∀ t, extendedSection.symm ⇑(g t) =
      (0, 0, fun y => diracVariation e.isFrame u q a (extendedSection.symm ⇑(p t)).2.1 ψ y +
        (extendedSection.symm ⇑(p t)).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I (ψ y)) := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hP {p : ℝ → FrameFields e.isFrame SpinorPair} (hp : p ∈ InstantonKnot.weightedPaths hT r s) :
      (fun t => fieldMul e (contMDiff_const (c := sectionSpinor)) (p t)) ∈
        InstantonKnot.weightedPaths hT r s := by
    obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms hJ (contMDiff_const (c := sectionSpinor))
    exact apply_mem_weightedPaths_of_isScaleBounded (fun n => (h1 n).1) hp
  have hw : IsSmoothField ((0, ψ) : Field Y) := ⟨contMDiff_const, hψ⟩
  obtain ⟨v, hv, hd⟩ := exists_mem_weightedPaths_hasDerivAt hc
    (isSmoothTerm_pairTerm hu hu0 hn h.isTame hT) (pairSection e.isFrame h.isSmoothField)
      (pairSection e.isFrame hw) (sub_mem hp (hP hp))
  refine ⟨_, hP hv, fun t => ?_⟩
  rw [symm_fieldMul_sectionSpinor]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  obtain ⟨n, C, hL⟩ := hJ.exists_evaluation []
  obtain ⟨L, hL, hC⟩ := hL y
  have h1 := hasDerivAt_of_norm_le hC (hd n t)
  simp only [hL, List.foldr_nil] at h1
  have h2 := (hasDerivAt_components h1).2.2
  set P := fieldMul e (contMDiff_const (c := sectionSpinor))
  have h3 : extendedSection.symm ⇑((p - fun t => P (p t)) t) =
      ((extendedSection.symm ⇑(p t)).1, (extendedSection.symm ⇑(p t)).2.1, 0) := by
    have h4 := map_sub extendedSection.symm ⇑(p t) ⇑(P (p t))
    rw [symm_fieldMul_sectionSpinor] at h4
    exact h4.trans (Prod.ext (sub_zero _) (Prod.ext (sub_zero _) (sub_self _)))
  obtain ⟨-, hb, -⟩ := isSmoothExtended_symm (p t).contMDiff
  have h4 (s : ℝ) : (extendedSection.symm ⇑(pairTerm hn h.isTame.isSmoothMap
      (pairSection e.isFrame h.isSmoothField + s • pairSection e.isFrame hw)
        ((p - fun t => P (p t)) t))).2.2 y =
      (fieldDerivative (gradient e.isFrame u q) ![((extendedSection.symm ⇑(p t)).2.1, 0)]
        (a, s • ψ)).2 y + s • ((extendedSection.symm ⇑(p t)).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I (ψ y)) +
        (extendedSection.symm ⇑(freeOperator hn ((p - fun t => P (p t)) t))).2.2 y := by
    have hs : IsSmoothField ((a, s • ψ) : Field Y) :=
      ⟨h.contMDiff, (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hψ⟩
    have h5 : pairSection e.isFrame h.isSmoothField + s • pairSection e.isFrame hw =
        pairSection e.isFrame hs := FrameFields.ext' (by
      have h6 := (map_add extendedSection (0, (a, 0)) (s • (0, (0, ψ)))).symm
      rw [map_smul] at h6
      exact h6.trans (congrArg extendedSection (by simp)))
    have h6 := LinearMap.congr_fun (freeOperator_sub_pairTerm hn h.isTame.isSmoothMap hs)
      ((p - fun t => P (p t)) t)
    rw [LinearMap.sub_apply, LinearMap.neg_apply, sub_eq_iff_eq_add, neg_add_eq_sub,
      eq_sub_iff_add_eq'] at h6
    rw [h5, ← h6, FrameFields.coe_add, coe_sliceOperator, map_add, LinearEquiv.symm_apply_apply, h3]
    simp [pairHessian, orbitDirection, SeibergWitten.spinorSMul_smul, smul_comm s]
  simp only [h4] at h2
  have h5 := ((h.hasDerivAt_fieldDerivative hb hψ y).add ((hasDerivAt_id (0 : ℝ)).smul_const
    ((extendedSection.symm ⇑(p t)).1 y • spinorSMul (direction e.isFrame u y) Complex.I
      (ψ y)))).add_const
        ((extendedSection.symm ⇑(freeOperator hn ((p - fun t => P (p t)) t))).2.2 y)
  rw [one_smul] at h5
  exact h2.unique h5

end MonopoleFloer
