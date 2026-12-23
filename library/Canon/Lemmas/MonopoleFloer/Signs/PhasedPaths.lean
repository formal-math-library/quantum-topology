/-
Solutions of the linearised equation after gauge transformations which depend on the time.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.InteriorLimits
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVariation
import Canon.Lemmas.MonopoleFloer.BlownUp.MeanTerm
import Canon.Lemmas.MonopoleFloer.Opposite.DecayingPaths
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms
import Canon.Lemmas.SeibergWitten.VortexLine.QuadraticEquation

/-!
# Solutions and moving phases

A solution of the linearised equation along a path, after gauge transformations `exp (i η)` which
depend on the time, solves the equation along the transform of the path up to the product with the
time derivative of `i η`.  So solutions which converge in square mean converge in every order, if
these derivatives and the terms of order zero in the equations are bounded.

## Main results

* `MonopoleFloer.turnField_mem_decayingPaths`: decaying paths stay decaying.
* `MonopoleFloer.tendsto_embed_of_solutions`: solutions which converge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_nonneg contMDiff_slice
  contMDiff_timeDeriv hasDerivAt_timePartial)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul norm_spinorSMul direction_sq_add_sq_add_sq)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

section Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {η : ℝ → Y → ℝ}
  (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => η p.1 p.2)

include hu hu0 hη

/-- Smooth paths of pairs stay smooth under moving phases. -/
private theorem isSmoothFamily_turnField {z : ℝ → Field Y} (hz : IsSmoothFamily z) :
    IsSmoothFamily fun t => turnField he u (fun y => Complex.exp (η t y * Complex.I)) (z t) :=
  ⟨hz.1, (isSmoothFamily_gaugeField he hu hu0 hz (((Complex.contDiff_exp (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)).comp_contMDiff hη) fun _ _ =>
      Complex.norm_exp_ofReal_mul_I _).2⟩

/-- Slow paths stay slow under moving phases. -/
theorem turnField_mem_slowPaths {δ : ℝ} {v : ExtendedPath Y} (hv : v ∈ slowPaths Y δ) :
    (fun t => ((v t).1, turnField he u (fun y => Complex.exp (η t y * Complex.I)) (v t).2)) ∈
      slowPaths Y δ := by
  have h1 (t : ℝ) (y : Y) : ‖spinorSMul (direction he u y) (Complex.exp (η t y * Complex.I))
      ((v t).2.2 y)‖ = ‖(v t).2.2 y‖ :=
    norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (Complex.norm_exp_ofReal_mul_I _) _
  refine ⟨hv.1, isSmoothFamily_turnField hu hu0 hη hv.2.1, ?_, ?_⟩
  · simpa only [turnField, h1] using hv.2.2.1
  · simpa only [turnField, h1] using hv.2.2.2

/-- **Decaying paths** stay decaying under moving phases. -/
theorem turnField_mem_decayingPaths {v : ExtendedPath Y} (hv : v ∈ decayingPaths Y) :
    (fun t => ((v t).1, turnField he u (fun y => Complex.exp (η t y * Complex.I)) (v t).2)) ∈
      decayingPaths Y := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨turnField_mem_slowPaths hu hu0 hη hv.1,
    turnField_mem_slowPaths (η := fun t => η (-t)) hu hu0 (hη.comp h1) hv.2⟩

end Paths

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

section Oriented

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hj : IsJetScale hT)

include hj in
/-- The velocity of a smooth path of sections in every order. -/
private theorem exists_hasDerivAt_embed {V : ℝ → FrameFields e.isFrame SpinorPair}
    (hV : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(V t)) :
    ∃ d : ℝ → FrameFields e.isFrame SpinorPair, (∀ n, (Continuous fun t => hT.embed n (d t)) ∧
      ∀ t, HasDerivAt (fun s => hT.embed n (V s)) (hT.embed n (d t)) t) ∧
        ∀ t y, HasDerivAt (fun s => V s y) (d t y) t := by
  let d (t : ℝ) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (contMDiff_slice (contMDiff_timeDeriv hV) t)
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (fun s => hT.embed n (V s)) (hT.embed n (d t)) t :=
    hj.hasDerivAt_embed hV (fun y => hasDerivAt_timePartial hV t y) n
  refine ⟨d, fun n => ⟨?_, hd n⟩, fun t y => hasDerivAt_timePartial hV t y⟩
  rw [← funext fun t => (hd n t).deriv]
  exact (hj.contDiff_embed hV n).continuous_deriv (by simp)

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) [T2Space Y]

include hu hu0

/-- Products with functions are bounded by the functions in every order. -/
private theorem exists_norm_embed_phase_le [ConnectedSpace Y] (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ v m : FrameFields e.isFrame SpinorPair,
      (⇑m = extendedSection (0, 0, fun y => f y • spinorSMul (direction e.isFrame u y) Complex.I
        ((extendedSection.symm ⇑v).2.2 y))) →
      ‖hT.embed n m‖ ≤ C * (fieldNorm e.toFun (n + 2) (fun y _ => f y, 0) * ‖hT.embed n v‖) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨J, ⟨_, hJ, -⟩, -, -, hI⟩ := exists_extendedI_eq hu hu0 hn hT
  obtain ⟨_, hP, -⟩ := fieldMul_mem_adjointableTerms hj (contMDiff_const (c := sectionSpinor))
  obtain ⟨A, hA⟩ := (hP n).1.comp (hJ n).1
  obtain ⟨B, hB⟩ := hj.exists_norm_embed_le n
  obtain ⟨B', hB'⟩ := hj.exists_jetNorm_le n
  obtain ⟨D, hD⟩ := exists_jetNorm_extendedSection_le e.isFrame (n + 2)
  obtain ⟨M, hM0, hM⟩ := SeibergWitten.VortexLine.exists_jetNorm_bilin_le_add_two e.isFrame
    (ContinuousLinearMap.lsmul ℝ ℝ (E := SpinorPair)) n
  let L : SpinorPair →L[ℝ] ℝ := ContinuousLinearMap.proj 0 ∘L ContinuousLinearMap.fst ℝ _ ℍ[ℝ] ∘L
    ContinuousLinearMap.snd ℝ ℝ _ ∘L extendedValue.symm.toContinuousLinearMap
  refine ⟨|B| * M * (‖L‖ * |D|) * (|B'| * |A|), by positivity, fun f hf v m hm => ?_⟩
  have h1 : ⇑m = fun y => ContinuousLinearMap.lsmul ℝ ℝ (f y) (spinorPart e (J v) y) := by
    rw [hm, spinorPart_eq (hI _ v (extendedSection.apply_symm_apply _)).symm]
    funext y
    refine Eq.trans ?_ (extendedValue.map_smul (f y) (0, 0, _))
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero]
    rfl
  have hf' : IsSmoothField (fun y _ => f y, 0) :=
    ⟨contMDiff_pi_space.2 fun _ => hf, contMDiff_const⟩
  have h2 : jetNorm e.toFun (n + 2) f ≤
      ‖L‖ * |D| * fieldNorm e.toFun (n + 2) (fun y _ => f y, 0) := by
    have h3 : f = fun y => L (extendedSection (0, (fun y _ => f y, 0)) y) := funext fun y =>
      (congrArg (fun x => x.2.1 0) (extendedValue.symm_apply_apply (0, (fun _ => f y), 0))).symm
    conv_lhs => rw [h3]
    refine (FarTopology.InstantonClosed.jetNorm_clm_le e.isFrame L (n + 2)
      (contMDiff_extendedSection ⟨contMDiff_const, hf'⟩)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hD _ hf').trans
      (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.sqrt_nonneg _))) (norm_nonneg L)
  have h3 : jetNorm e.toFun n ⇑(spinorPart e (J v)) ≤ |B'| * |A| * ‖hT.embed n v‖ := by
    have h4 := hA v
    rw [← hT.norm_embed, ← hT.norm_embed] at h4
    rw [mul_assoc]
    exact (hB' _).trans ((mul_le_mul_of_nonneg_right (le_abs_self B') (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right (le_abs_self A)
        (norm_nonneg _))) (abs_nonneg B')))
  calc ‖hT.embed n m‖ ≤ |B| * jetNorm e.toFun n ⇑m :=
        (hB m).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (jetNorm_nonneg _ _))
    _ ≤ |B| * (M * (jetNorm e.toFun (n + 2) f * jetNorm e.toFun n ⇑(spinorPart e (J v)))) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hM f hf _ (spinorPart e (J v)).contMDiff) (abs_nonneg B)
    _ ≤ |B| * (M * (‖L‖ * |D| * fieldNorm e.toFun (n + 2) (fun y _ => f y, 0) *
          (|B'| * |A| * ‖hT.embed n v‖))) := by
        gcongr
        exacts [jetNorm_nonneg _ _, mul_nonneg (by positivity) (Real.sqrt_nonneg _)]
    _ = _ := by ring

/-- The equation of a solution after moving phases. -/
private theorem exists_phased_eq {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
    {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {η : ℝ → Y → ℝ}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => η p.1 p.2) {v : ExtendedPath Y}
    (hv : v ∈ slowPaths Y 0) (h0 : pathOperator e.isFrame u q γ (fun _ => 0) v = 0)
    {V : ℝ → FrameFields e.isFrame SpinorPair} (hV : ∀ t, ⇑(V t) = extendedSection ((v t).1,
      turnField e.isFrame u (fun y => Complex.exp (η t y * Complex.I)) (v t).2)) :
    ∃ d : ℝ → FrameFields e.isFrame SpinorPair, (∀ n, (Continuous fun t => hT.embed n (d t)) ∧
      ∀ t, HasDerivAt (fun s => hT.embed n (V s)) (hT.embed n (d t)) t) ∧
      ∀ t, ∃ m w : FrameFields e.isFrame SpinorPair, d t = m - w ∧
        (⇑m = extendedSection (0, 0, fun y => deriv (fun s => η s y) t •
          spinorSMul (direction e.isFrame u y) Complex.I ((extendedSection.symm ⇑(V t)).2.2 y))) ∧
        ⇑w = extendedSection (extendedHessian e.isFrame u q ((γ t).gauge e.isFrame u
          fun y => Complex.exp (η t y * Complex.I)) (extendedSection.symm ⇑(V t))) := by
  have hVs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(V t) := by
    simpa only [hV] using (isSmoothFamily_extendedSection_iff (w := fun t => ((v t).1,
      turnField e.isFrame u (fun y => Complex.exp (η t y * Complex.I)) (v t).2))).2
        ⟨hv.1, isSmoothFamily_turnField hu hu0 hη hv.2.1⟩
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_embed (isJetScale_freeOperator hu hu0 hn hT) hVs
  refine ⟨d, hd, fun t => ?_⟩
  have hm : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => deriv (fun s => η s y) t •
      spinorSMul (direction e.isFrame u y) Complex.I ((extendedSection.symm ⇑(V t)).2.2 y) :=
    (contMDiff_slice (contMDiff_timeDeriv hη) t).smul
      (contMDiff_spinorSMul hn contMDiff_const (isSmoothExtended_symm (V t).contMDiff).2.2)
  refine ⟨spinorField e hm, spinorField e hm - d t, (sub_sub_cancel _ _).symm, rfl, ?_⟩
  have hg : (fun y => Complex.exp (η t y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice hη t) 1
  have h2 := extendedHessian_gauge hu hu0 hq hg (hγ t) (x := v t) (isSmoothField_slice hv.2.1 t)
  have h3 : extendedHessian e.isFrame u q (γ t) (v t) = -extendedTimeDeriv v t := by
    refine eq_neg_of_add_eq_zero_right (Eq.trans ?_ (congrFun h0 t))
    simp [pathOperator, deformedHessian]
  have h5 : extendedSection.symm ⇑(V t) = ((v t).1,
      turnField e.isFrame u (fun y => Complex.exp (η t y * Complex.I)) (v t).2) := by
    rw [hV, LinearEquiv.symm_apply_apply]
  refine Eq.trans ?_ (congrArg extendedSection ((congrArg (extendedHessian _ _ _ _) h5).trans
    h2)).symm
  rw [h3]
  funext y
  have h6 : HasDerivAt (fun r => V r y) (extendedSection ((extendedTimeDeriv v t).1,
      ((extendedTimeDeriv v t).2.1, fun y => spinorSMul (direction e.isFrame u y)
        (Complex.exp (η t y * Complex.I)) ((extendedTimeDeriv v t).2.2 y) +
          deriv (fun s => η s y) t • spinorSMul (direction e.isFrame u y) Complex.I
            ((extendedSection.symm ⇑(V t)).2.2 y))) y) t := by
    have h7 := hasDerivAt_timeDeriv hv.2.1 t y
    rw [h5]
    simp only [hV]
    exact extendedValue.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_timePartial hv.1 t y).prodMk ((hasDerivAt_pi.2 fun i =>
        (hasDerivAt_pi.1 h7.1 i).differentiableAt.hasDerivAt).prodMk (hasDerivAt_spinorSMul_exp
          (direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) (hasDerivAt_timePartial hη t y)
            h7.2.differentiableAt.hasDerivAt)))
  rw [FrameFields.coe_sub, Pi.sub_apply, (hd' t y).unique h6]
  refine congrFun ((map_sub extendedSection (0, 0, fun y => deriv (fun s => η s y) t •
    spinorSMul (direction e.isFrame u y) Complex.I ((extendedSection.symm ⇑(V t)).2.2 y))
      _).symm.trans (congrArg extendedSection (Prod.ext (zero_sub _) (Prod.ext (zero_sub _)
        (funext fun y => (sub_add_cancel_right _ _).trans ?_))))) y
  have h8 := SeibergWitten.spinorSMul_smul (direction e.isFrame u y)
    (Complex.exp (η t y * Complex.I)) (-1) ((extendedTimeDeriv v t).2.2 y)
  rw [neg_one_smul, neg_one_smul] at h8
  exact h8.symm

end Oriented

variable [T2Space Y] [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator (he := he) hn)}

/-- **Solutions which converge in square mean** after moving phases converge in every order. -/
theorem tendsto_embed_of_solutions
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {q : ℕ → Field Y → Field Y} (hq : ∀ i, IsTame he u (q i)) {γ : ℕ → ℝ → BlownUp Y}
    (hγ : ∀ i t, IsConfiguration e (γ i t)) {η : ℕ → ℝ → Y → ℝ}
    (hη : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => η i p.1 p.2)
    (hη' : ∀ m, ∀ᶠ i in atTop, ∀ t,
      fieldNorm e m (fun y _ => deriv (fun s => η i s y) t, 0) < 1)
    {v : ℕ → ExtendedPath Y} (hv : ∀ i, v i ∈ slowPaths Y 0)
    (h0 : ∀ i, pathOperator he u (q i) (γ i) (fun _ => 0) (v i) = 0)
    (hK : ∀ m, m ≠ 1 → ∃ C, ∀ᶠ i in atTop, ∀ t, ∀ V w : FrameFields he SpinorPair,
      ⇑w = extendedSection (extendedHessian he u (q i) ((γ i t).gauge he u
        fun y => Complex.exp (η i t y * Complex.I)) (extendedSection.symm ⇑V)) →
          ‖hT.embed m (w + freeOperator hn V)‖ ≤ C * ‖hT.embed m V‖)
    {V : ℕ → ℝ → FrameFields he SpinorPair} (hV : ∀ i t, ⇑(V i t) = extendedSection ((v i t).1,
      turnField he u (fun y => Complex.exp (η i t y * Complex.I)) (v i t).2))
    {w : slowPaths Y 0}
    (h : Tendsto (fun i => ∫ t in (-1)..1, ‖V i t - slowSections he 0 w t‖ ^ 2) atTop (𝓝 0))
    (n : ℕ) :
    Tendsto (fun i => hT.embed n (V i 0)) atTop (𝓝 (hT.embed n (slowSections he 0 w 0))) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  choose d hd hd' using fun i => exists_phased_eq (hT := hT) hu hu0 (hq i) (hγ i) (hη i) (hv i)
    (h0 i) (hV i)
  obtain ⟨d₀, h1, -⟩ := exists_hasDerivAt_embed (isJetScale_freeOperator hu hu0 hn hT)
    (V := slowSections e.isFrame 0 w) (isSmoothFamily_extendedSection_iff.2 ⟨w.2.1, w.2.2.1⟩)
  refine SemilinearFlow.tendsto_embed_of_tendsto_integral (hT := hT) one_pos
    (.of_forall fun i => ⟨fun n => (hd i n).1, fun n => (hd i n).2⟩) (fun m hm => ?_) (h1 0).1
      (h1 0).2 h n
  obtain ⟨C, hC0, hC⟩ := exists_norm_embed_phase_le hu hu0 (hT := hT) m
  obtain ⟨C', hC'⟩ := hK m hm
  refine ⟨C + C', ?_⟩
  filter_upwards [hη' (m + 2), hC'] with i h2 h3 t _
  obtain ⟨a, b, h4, ha, hb⟩ := hd' i t
  rw [h4, sub_sub, map_sub, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((hC _ (contMDiff_slice (contMDiff_timeDeriv (hη i)) t)
    _ _ ha).trans (mul_le_mul_of_nonneg_left ?_ hC0)) (h3 t _ _ hb))
  exact mul_le_of_le_one_left (norm_nonneg _) (h2 t).le

end MonopoleFloer
