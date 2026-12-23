/-
Gauge transformations along a path of one-forms with a given divergence.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.SecondOrder
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Solutions
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A gauge along a path of one-forms

A smooth path `a` of one-forms on a closed three-manifold, which converges at both ends, is moved by
gauge transformations `exp (i θ)` to a path `a - 2 dθ`.  There are functions `θ` of mean zero whose
second derivative in the time is minus half the divergence of that path.  They converge at both ends
with zero velocity.

The functions are the first components of the sections `v` with `v'' = T² v - T (0, a, 0)`, for the
free operator `T`.

## Main result

* `MonopoleFloer.exists_coulombGauge`: the functions exist.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Operator

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  {v : FrameFields he SpinorPair}

variable (v) in
/-- The free operator is minus the extended Hessian at the zero pair. -/
private theorem symm_neg_freeOperator : extendedSection.symm ⇑(-freeOperator hn v) =
    pairHessian he u 0 0 (extendedSection.symm ⇑v) :=
  (congrArg (fun x : FrameFields he SpinorPair => extendedSection.symm ⇑x) (neg_neg _)).trans
    (LinearEquiv.symm_apply_apply _ _)

/-- The free operator vanishes on constant functions. -/
private theorem freeOperator_eq_zero (hv : ⇑v = extendedSection (1, 0)) :
    freeOperator hn v = 0 := by
  have h : pairHessian he u 0 0 (1, 0) = 0 := by
    refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
      (funext fun y => ?_))
    · simp [pairHessian, orbitAdjoint, FrameHodge.frameDeriv_constant]
    · simp [pairHessian, orbitDirection, fieldDerivative, Pi.one_def,
        FrameHodge.frameDeriv_constant]
    · simp [pairHessian, orbitDirection, fieldDerivative, spinorSMul]
  rw [← LinearEquiv.symm_apply_apply extendedSection (1, 0), ← hv, ← symm_neg_freeOperator hn,
    LinearEquiv.map_eq_zero_iff] at h
  exact neg_eq_zero.1 (FrameFields.ext' h)

end Operator

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- Of the extended Hessian at the zero pair only the gauge direction has a divergence. -/
private theorem orbitAdjoint_pairHessian {w : Extended Y} (hw : IsSmoothExtended w)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (y : Y) :
    orbitAdjoint e.isFrame u 0 ((pairHessian e.isFrame u 0 0 w).2 + (a, 0)) y =
      orbitAdjoint e.isFrame u 0 (fun y k => a y k - 2 * frameDeriv e.toFun k w.1 y, 0) y := by
  have h0 : IsTame e.isFrame u 0 := isTame_zero_of_frame hu hu0
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hz : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn h0.smooth) hz hw.2
  have hS := isSmoothField_orbitDirection hw.1 hn hz
  have ha' : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have h1 : (pairHessian e.isFrame u 0 0 w).2 + (a, 0) =
      fieldDerivative (gradient e.isFrame u 0) ![w.2] 0 +
        (orbitDirection e.isFrame u 0 w.1 + (a, 0)) := add_assoc _ _ _
  have h2 : orbitAdjoint e.isFrame u 0
      (fieldDerivative (gradient e.isFrame u 0) ![w.2] 0) y = 0 := by
    rw [orbitAdjoint_fieldDerivative hu hu0 h0 hz hw.2, show (gradient e.isFrame u 0 0).2 = 0 from
      gradient_reducible_snd hu hu0 h0 contMDiff_const]
    simp [spinorSMul]
  rw [h1, orbitAdjoint_add hn hz hD ⟨hS.1.add ha'.1, hS.2.add ha'.2⟩, h2, zero_add]
  congr 1
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp [orbitDirection]
    exact neg_add_eq_sub _ _
  · simp [orbitDirection, spinorSMul]

/-- The equation of second order for sections, which has the gauge as the first component. -/
private theorem exists_section_solution
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    {z : ℝ → Field Y} {x₀ x₁ : Field Y} (hz : IsSmoothFamily z) (hx₀ : IsSmoothField x₀)
    (hx₁ : IsSmoothField x₁) (h₀ : TendsToField e.toFun atBot z x₀)
    (h₁ : TendsToField e.toFun atTop z x₁) :
    ∃ (v w : ℝ → FrameFields e.isFrame SpinorPair) (v₀ v₁ : FrameFields e.isFrame SpinorPair),
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(v t)) ∧
      (∀ t y, HasDerivAt (fun s => v s y) (w t y) t) ∧
      (∀ t y, HasDerivAt (fun s => w s y) ((-freeOperator hn (-freeOperator hn (v t) + pairSection
        e.isFrame (isSmoothField_slice hz t)) : FrameFields e.isFrame SpinorPair) y) t) ∧
      (∀ t x, freeOperator hn x = 0 → ⟪v t, x⟫ = 0) ∧
      TendsSmoothly e.toFun atBot (fun t => ⇑(v t)) ⇑v₀ ∧
      TendsSmoothly e.toFun atTop (fun t => ⇑(v t)) ⇑v₁ ∧
      TendsSmoothly e.toFun atBot (fun t => ⇑(w t)) ⇑(0 : FrameFields e.isFrame SpinorPair) ∧
      TendsSmoothly e.toFun atTop (fun t => ⇑(w t)) ⇑(0 : FrameFields e.isFrame SpinorPair) := by
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  set T := freeOperator (he := e.isFrame) hn
  set p : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    pairSection e.isFrame (isSmoothField_slice hz t)
  have hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t) :=
    isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hz⟩
  have hp' := (hj.isSmoothFamily_iff hc).1 hp
  have hL (n : ℕ) (x : FrameFields e.isFrame SpinorPair) : hT.embed n (-T x) =
      -SolvableOperator.scaleMap (hT.isScaleBounded_self n) (hT.embed (n + 1) x) := by
    rw [map_neg, SolvableOperator.scaleMap_embed]
  have hlim {l : Filter ℝ} {x : Field Y} (hx : IsSmoothField x) (h : TendsToField e.toFun l z x)
      (n : ℕ) : Tendsto (fun t => hT.embed n (-T (p t))) l
        (𝓝 (hT.embed n (-T (pairSection e.isFrame hx)))) := by
    simp only [hL]
    exact (((SolvableOperator.scaleMap (hT.isScaleBounded_self n)).continuous.tendsto _).comp
      (tendsto_embed_pairSection hj (isSmoothField_slice hz) hx h (n + 1))).neg
  obtain ⟨v, w, v₀, v₁, hv, hw, hvd, hwd, hvk, hv₀, hv₁, hw₀, hw₁⟩ :=
    SemilinearFlow.exists_solution_sq hc (f := fun t => -T (p t)) (fun n => by
      simp only [hL]
      exact ((SolvableOperator.scaleMap (hT.isScaleBounded_self n)).contDiff.comp
        (hp' (n + 1))).neg) (fun t x hx => by
      rw [inner_neg_left, hT.isSymmetric, hx, inner_zero_right, neg_zero]) (hlim hx₀ h₀)
      (hlim hx₁ h₁)
  have hv' := (hj.isSmoothFamily_iff hc).2 hv
  have hw' := (hj.isSmoothFamily_iff hc).2 hw
  refine ⟨v, w, v₀, v₁, hv', fun t y => hj.hasDerivAt_of_coe hv' (hvd 0 t) y, fun t y => ?_, hvk,
    hj.tendsSmoothly hv₀, hj.tendsSmoothly hv₁, hj.tendsSmoothly fun n => ?_,
    hj.tendsSmoothly fun n => ?_⟩
  · rw [map_add, map_neg, neg_add, neg_neg]
    exact hj.hasDerivAt_of_coe hw' (hwd 0 t) y
  · rw [map_zero]
    exact hw₀ n
  · rw [map_zero]
    exact hw₁ n

/-- **A gauge with a given divergence equation**: functions `θ t` of mean zero with
`θ'' = - div (a - 2 dθ) / 2`, which converge with zero velocity if the one-forms `a t` converge. -/
theorem exists_coulombGauge {a : ℝ → Y → Fin 3 → ℝ} {a₀ a₁ : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
    (ha₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a₀) (ha₁ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a₁)
    (h₀ : TendsSmoothly e.toFun atBot a a₀) (h₁ : TendsSmoothly e.toFun atTop a a₁) :
    ∃ (θ : ℝ → Y → ℝ) (θ₀ θ₁ : Y → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₁ ∧
      TendsSmoothly e.toFun atBot θ θ₀ ∧ TendsSmoothly e.toFun atTop θ θ₁ ∧
      TendsSmoothly e.toFun atBot (fun t y => deriv (fun s => θ s y) t) 0 ∧
      TendsSmoothly e.toFun atTop (fun t y => deriv (fun s => θ s y) t) 0 ∧
      (∀ t, ∫ y, θ t y ∂frameVolume e.toFun = 0) ∧
      ∀ t y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
        (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hz : IsSmoothFamily fun t => ((a t, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have hconst (l : Filter ℝ) : TendsSmoothly e.toFun l (fun _ => (0 : Y → ℍ[ℝ])) 0 :=
    fun w ε hε => .of_forall fun t x => by simpa using hε
  have h := exists_section_solution hu hu0 hn hz (x₀ := (a₀, 0)) (x₁ := (a₁, 0))
    ⟨ha₀, contMDiff_const⟩ ⟨ha₁, contMDiff_const⟩ ⟨h₀, hconst _⟩ ⟨h₁, hconst _⟩
  obtain ⟨v, w, v₀, v₁, hv, hvd, hwd, hvk, hv₀, hv₁, hw₀, hw₁⟩ := h
  have hd (y : Y) : deriv (fun s => (extendedSection.symm ⇑(v s)).1 y) =
      fun t => (extendedSection.symm ⇑(w t)).1 y :=
    funext fun t => (hasDerivAt_components (hvd t y)).1.deriv
  have h0 : (extendedSection.symm ⇑(0 : FrameFields e.isFrame SpinorPair)).1 = 0 :=
    congrArg Prod.fst (map_zero extendedSection.symm)
  refine ⟨fun t => (extendedSection.symm ⇑(v t)).1, (extendedSection.symm ⇑v₀).1,
    (extendedSection.symm ⇑v₁).1, (isSmoothFamily_triple hv).1,
    (isSmoothExtended_symm v₀.contMDiff).1, (isSmoothExtended_symm v₁.contMDiff).1,
    (tendsSmoothly_triple hv₀).1, (tendsSmoothly_triple hv₁).1, ?_, ?_, fun t => ?_, fun t y => ?_⟩
  · simp only [hd]
    exact h0 ▸ (tendsSmoothly_triple hw₀).1
  · simp only [hd]
    exact h0 ▸ (tendsSmoothly_triple hw₁).1
  · have h1 := hvk t (.mk e.isFrame (extendedSection (1, 0)) (contMDiff_extendedSection
      ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)) (freeOperator_eq_zero hn rfl)
    rw [FrameFields.inner_def] at h1
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h1
    have h2 := inner_extendedSection (extendedSection.symm ⇑(v t)) (1, 0) y
    rw [LinearEquiv.apply_symm_apply] at h2
    simpa using h2.symm
  · have h1 : extendedSection.symm ⇑(-freeOperator hn (v t) + pairSection e.isFrame
        (isSmoothField_slice hz t)) = pairHessian e.isFrame u 0 0 (extendedSection.symm ⇑(v t)) +
          (0, (a t, 0)) := (map_add extendedSection.symm _ _).trans (congrArg₂ (· + ·)
            (symm_neg_freeOperator hn (v t)) (LinearEquiv.symm_apply_apply _ _))
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd, (hasDerivAt_components (hwd t y)).1.deriv,
      symm_neg_freeOperator, h1]
    exact orbitAdjoint_pairHessian hu hu0 (isSmoothExtended_symm (v t).contMDiff)
      (FarTopology.InstantonClosed.contMDiff_slice ha t) y

end MonopoleFloer
