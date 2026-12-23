/-
Rest points on the blow-up in Coulomb gauge.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RestPoint
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.Limits.Below
import Canon.Lemmas.MonopoleFloer.Limits.RestPoints

/-!
# Rest points in Coulomb gauge

The rest points of the gradient on triples are the stationary pairs with coclosed one-forms.  This
is true on the blow-up as well, since a rest point there gives one below.

## Main results

* `MonopoleFloer.coulombField_eq_zero_iff`: **rest points on the blow-up**.
* `MonopoleFloer.IsCoulombFlow.coulombField_eq_zero_of_tendsto`: the limits of lines.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction contMDiff_direction)
open SpectralFlow (SolvableOperator)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q)
include hu hu0 hq

/-- **Rest points on the blow-up** are critical points with coclosed one-forms. -/
theorem coulombField_eq_zero_iff {x : FrameFields e.isFrame SpinorPair}
    (h0 : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑x).2).radius) :
    coulombField e.isFrame u 1 q (extendedSection.symm ⇑x) = 0 ↔
      (extendedSection.symm ⇑x).1 = 0 ∧
        IsCriticalPoint e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x).2) ∧
          orbitAdjoint e.isFrame u 0 (extendedSection.symm ⇑x).2 = 0 := by
  have hz := (isSmoothExtended_symm x.contMDiff).2
  have hO (y : Y) (k : Fin 3) : frameDeriv e.toFun k (0 : Y → ℝ) y = 0 :=
    FrameHodge.frameDeriv_constant (0 : ℝ) k y
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c v : V}
      (h : HasDerivAt (fun _ : ℝ => c) (-v) 0) : v = 0 :=
    neg_eq_zero.1 (h.unique (hasDerivAt_const 0 c))
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · have hv : IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) univ fun _ => x :=
      ⟨x.contMDiff.comp contMDiff_snd, fun t y _ => (hasDerivAt_const t (x y)).congr_deriv (by
        rw [h, map_zero, Pi.zero_apply, neg_zero])⟩
    obtain ⟨w, hw, h1⟩ := hv.exists_isLineOver (fun _ => h0) hu hu0 fun _ => hq
    have h2 := hv.hasDerivAt_pairPoint hw.spinor_ne_zero (mem_univ 0)
    have h3 := (isSmoothLine_iff.1 h1).2.2 0 (mem_univ 0)
    simp only [hw.coe_eq, LinearEquiv.symm_apply_apply] at h3
    have h4 : pairField e.isFrame u q (extendedSection.symm ⇑(w 0)) = 0 := by
      rw [hw.coe_eq, LinearEquiv.symm_apply_apply]
      exact Prod.ext (funext fun y => key (h3 y).1) (Prod.ext (funext fun y => key (h3 y).2.1)
        (funext fun y => key (h3 y).2.2))
    obtain ⟨h5, -, h6⟩ := (pairField_eq_zero_iff hu hu0 hq
      (isSmoothExtended_symm (w 0).contMDiff)).1 h4
    rw [hw.coe_eq, LinearEquiv.symm_apply_apply] at h5 h6
    have h7 : (extendedSection.symm ⇑x).1 = 0 := h5
    refine ⟨h7, ⟨isConfiguration_pairPoint e.isFrame hz h0, ?_⟩, funext fun y => ?_⟩
    · have h8 (c : BlownUp Y) : gaugeDirection (e := e.toFun) e.isFrame u c 0 = 0 := by
        refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
        · simp [gaugeDirection, hO]
        · simp [gaugeDirection]
      rw [h7] at h2
      simp only [h8, add_zero] at h2
      exact Prod.ext (funext fun y => key (h2.2 y).1) (Prod.ext (key h2.1)
        (funext fun y => key (h2.2 y).2))
    · refine Eq.trans ?_ (congrFun h6 y)
      simp [orbitAdjoint, SeibergWitten.spinorSMul, belowTriple, BlownUp.blowDown, pairPoint]
  · refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
      (funext fun y => ?_))
    · simp [coulombField, h1, h3]
    · simp [coulombField, h1, h2.2, orbitDirection, hO]
    · simp [coulombField, h1, h2.2, orbitDirection]

omit hq in
/-- **The limits of lines on the blow-up** are rest points. -/
theorem IsCoulombFlow.coulombField_eq_zero_of_tendsto
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {ι P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
    {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)} {s : ℝ} {q : P → Field Y → Field Y}
    {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
      Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N) {ε : P}
    {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) univ v)
    (h0 : ∀ t, (extendedSection.symm ⇑(v t)).2.2 ≠ 0) {x x' : FrameFields e.isFrame SpinorPair}
    (hx0 : (extendedSection.symm ⇑x).2.2 ≠ 0) (hx0' : (extendedSection.symm ⇑x').2.2 ≠ 0)
    (hx : Tendsto (fun t => hT.embed 2 (v t)) atBot (𝓝 (hT.embed 2 x)))
    (hx' : Tendsto (fun t => hT.embed 2 (v t)) atTop (𝓝 (hT.embed 2 x'))) :
    coulombField e.isFrame u s (q ε) (extendedSection.symm ⇑x) = 0 ∧
      coulombField e.isFrame u s (q ε) (extendedSection.symm ⇑x') = 0 := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  choose w hw hN using fun t => h.exists_value ε (v t) (h0 t)
  have hl : SemilinearFlow.IsFlowLine b lam (N 0 ε) (hT.embed 2 x) (hT.embed 2 x')
      fun t => hT.embed 2 (v t) := by
    refine ⟨hj.continuous_embed hv.isSmoothFamily 2, ?_, hx, hx'⟩
    have h1 := SemilinearFlow.isSolution_embed (hT := hT) h.exists_eigenvector (n := 2)
      (v' := fun t => -w t) fun t => hj.hasDerivAt_embed hv.isSmoothFamily (fun y =>
        (hv.hasDerivAt t y (mem_univ t)).congr_deriv (congrArg Neg.neg (congrFun (hw t) y).symm)) 2
    have h2 (t : ℝ) : -N 0 ε (hT.embed 2 (v t)) = hT.embed 2 (-w t - freeOperator hn (v t)) := by
      rw [← neg_add', map_neg]
      exact congrArg Neg.neg (hN t 0)
    simpa only [h2] using h1
  have key {x : FrameFields e.isFrame SpinorPair} (hx : (extendedSection.symm ⇑x).2.2 ≠ 0)
      (hd : ContinuousAt (N 0 ε) (hT.embed 2 x) → FurtherProofs.InstantonKnot.IsDiagonal b lam
        (hT.embed 2 x) (-N 0 ε (hT.embed 2 x))) :
      coulombField e.isFrame u s (q ε) (extendedSection.symm ⇑x) = 0 := by
    obtain ⟨w, hw, hN⟩ := h.exists_value ε x hx
    have h1 := hd (h.contDiffAt 0 ε (mt (h.apply_embed_eq_zero_iff hu0 2 x).1 hx)).continuousAt
    have h2 : hT.embed 2 w = hT.embed 2 0 :=
      FurtherProofs.InstantonKnot.eq_of_forall_inner_basis (b := b) fun k => by
        have h3 := h1 k
        have h4 : N 0 ε (hT.embed 2 x) = _ := hN 0
        rw [h4, map_add, inner_neg_right, inner_add_right, h.inner_embed_freeOperator] at h3
        rw [map_zero, inner_zero_right]
        linarith
    rw [hT.embed_injective 2 h2] at hw
    exact (map_eq_zero_iff _ extendedSection.injective).1 hw.symm
  exact ⟨key hx0 hl.isDiagonal_left, key hx0' hl.isDiagonal_right⟩

end MonopoleFloer
