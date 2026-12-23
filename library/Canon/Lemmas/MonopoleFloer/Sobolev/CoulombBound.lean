/-
The functions of the Coulomb gauge on the cylinder are bounded by the one-forms.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombGauge
import Canon.Lemmas.MonopoleFloer.Limits.Ends
import Canon.Lemmas.MonopoleFloer.Sobolev.LocalBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The Coulomb gauge on the cylinder

The functions `θ` with `θ'' = - div (a - 2 dθ) / 2`, which have limits at both ends, depend
continuously on the path of one-forms `a` in the Sobolev norms of the three-manifold, uniformly in
the time.

## Main results

* `MonopoleFloer.exists_coulombGauge_le`: functions for all paths of one-forms with bounded support,
  with the bound.
* `MonopoleFloer.exists_coulombGauge_cauchy`: functions for a Cauchy sequence of paths.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields jetNorm contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (exists_norm_le_of_tendsto)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The sections of the function of a path of one-forms in Coulomb gauge. -/
private theorem exists_functionSections
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) {a : ℝ → Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → a t = 0) :
    ∃ (θ : ℝ → Y → ℝ) (p w : ℝ → FrameFields e.isFrame SpinorPair),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
      (∀ t, ∫ y, θ t y ∂frameVolume e.toFun = 0) ∧
      (∀ t y, iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint e.isFrame u 0
        (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, 0) y) ∧
      (∀ t, ⇑(p t) = extendedSection (θ t, 0)) ∧
      (∀ t, ⇑(w t) = extendedSection (fun y => deriv (fun s => θ s y) t, 0)) ∧
      (∀ n t, HasDerivAt (fun r => hT.embed n (p r)) (hT.embed n (w t)) t) ∧
      (∀ n t, HasDerivAt (fun r => hT.embed n (w r)) (hT.embed n (-extendedFunction e
        (freeOperator hn (pairSection e.isFrame (x := (a t, 0)) ⟨contMDiff_slice ha t,
          contMDiff_const⟩)) + freeOperator hn (freeOperator hn (p t)))) t) ∧
      (∀ t z, freeOperator hn z = 0 → ⟪z, p t⟫ = 0) ∧ ∃ D, ∀ t, ‖p t‖ ≤ D := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hl {l : Filter ℝ} (h : ∀ᶠ t in l, R ≤ |t|) : TendsSmoothly e.toFun l a 0 := fun w ε hε => by
    filter_upwards [h] with t ht y
    simpa [hR t ht] using hε
  obtain ⟨θ, θ₀, θ₁, hθ, hθ₀, hθ₁, hl₀, hl₁, hd₀, hd₁, hm, h2⟩ := exists_coulombGauge hu hu0 ha
    (a₀ := 0) (a₁ := 0) contMDiff_const contMDiff_const
    (hl (tendsto_abs_atBot_atTop.eventually_ge_atTop R))
    (hl (tendsto_abs_atTop_atTop.eventually_ge_atTop R))
  have hθ' := FarTopology.InstantonClosed.contMDiff_timeDeriv hθ
  have hps : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection (θ t, 0) :=
    isSmoothFamily_extendedSection_iff.2 ⟨hθ, contMDiff_const, contMDiff_const⟩
  have hws : FarTopology.InstantonClosed.IsSmoothFamily fun t =>
      extendedSection (fun y => deriv (fun s => θ s y) t, 0) :=
    isSmoothFamily_extendedSection_iff.2 ⟨hθ', contMDiff_const, contMDiff_const⟩
  let p (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hps t)
  let w (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hws t)
  have hp (t : ℝ) : ⇑(p t) = extendedSection (θ t, 0) := rfl
  have hd (y : Y) : ContDiff ℝ ∞ fun s => θ s y :=
    (hθ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  refine ⟨θ, p, w, hθ, hm, h2, hp, fun t => rfl, fun n t => ?_, fun n t => ?_, fun t z hz => ?_, ?_⟩
  · exact hj.hasDerivAt_embed hps (fun y => hasDerivAt_extendedSection_iff.2
      ⟨((hd y).differentiable (by simp) t).hasDerivAt, hasDerivAt_const t _,
        hasDerivAt_const t _⟩) n
  · refine hj.hasDerivAt_embed hws (fun y => ?_) n
    have h3 := isSmoothField_orbitDirection (he := e.isFrame) (contMDiff_slice hθ t) hn h0
    have h4 : IsSmoothField ((a t, 0) : Field Y) := ⟨contMDiff_slice ha t, contMDiff_const⟩
    have h5 := orbitAdjoint_add (e := e) hn h0 h4 h3
    have h6 : ((a t, 0) : Field Y) + orbitDirection e.isFrame u 0 (θ t) =
        (fun y k => a t y k - 2 * frameDeriv e.toFun k (θ t) y, 0) := by
      refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
      · simp [orbitDirection]
        ring
      · simp [orbitDirection, spinorSMul]
    have h7 : ⇑(-extendedFunction e (freeOperator hn (pairSection e.isFrame h4)) +
        freeOperator hn (freeOperator hn (p t))) =
          extendedSection (fun y => iteratedDeriv 2 (fun s => θ s y) t, 0) := by
      rw [neg_add_eq_sub, FrameFields.coe_sub, coe_freeOperator_sq_function hu hu0 (hp t),
        coe_extendedFunction
          ((coe_freeOperator hn (w := (0, a t, 0)) rfl).trans (map_neg _ _).symm), ← map_sub]
      refine congrArg extendedSection (Prod.ext (funext fun y => ?_) (sub_zero _))
      refine Eq.trans ?_ (h2 t y).symm
      rw [← h6, h5]
      simp [pairHessian, add_comm]
    rw [h7]
    refine hasDerivAt_extendedSection_iff.2 ⟨?_, hasDerivAt_const t _, hasDerivAt_const t _⟩
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    exact ((contDiff_infty_iff_deriv.1 (hd y)).2.differentiable (by simp) t).hasDerivAt
  · obtain ⟨⟨c, hc⟩, -⟩ := exists_eq_const_of_freeOperator_eq_zero hu hu0 hn hz
    rw [real_inner_comm, inner_eq_integral_add (hp t), hc]
    simp [integral_mul_const, hm, fieldInner]
  · have h3 {l : Filter ℝ} {ψ : Y → ℝ} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ)
        (h : TendsSmoothly e.toFun l θ ψ) : ∃ x, Tendsto (fun t => hT.embed 0 (p t)) l (𝓝 x) := by
      refine ⟨_, hj.tendsto_embed (x := .mk e.isFrame (extendedSection (ψ, 0))
        (contMDiff_extendedSection ⟨hψ, h0⟩)) ?_ 0⟩
      exact tendsSmoothly_extendedSection e.isFrame (fun t => ⟨contMDiff_slice hθ t, h0⟩) ⟨hψ, h0⟩
        h ⟨fun w ε hε => .of_forall fun t y => by simpa using hε,
          fun w ε hε => .of_forall fun t y => by simpa using hε⟩
    obtain ⟨x, hx⟩ := h3 hθ₀ hl₀
    obtain ⟨x', hx'⟩ := h3 hθ₁ hl₁
    obtain ⟨D, hD⟩ := exists_norm_le_of_tendsto (hj.continuous_embed hps 0) hx' hx
    exact ⟨D, fun t => (Completion.norm_coe (p t)).symm.trans_le (by
      rw [← hT.embed_zero]
      exact hD t)⟩

omit [T2Space Y] [ConnectedSpace Y] hu hu0 in
/-- The norms of a function are bounded by those of its section. -/
theorem exists_jetNorm_function_le {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hj : IsJetScale hT) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Y → ℝ) (x : FrameFields e.isFrame SpinorPair),
      ⇑x = extendedSection (f, 0) → jetNorm e.toFun m f ≤ C * ‖hT.embed m x‖ := by
  obtain ⟨C, hC, h⟩ := exists_fieldNorm_triple_le hj m
  refine ⟨2 ^ m * C, by positivity, fun f x hx => ?_⟩
  have h1 := (isSmoothExtended_symm x.contMDiff).1
  have h2 := (h x).1
  rw [hx, LinearEquiv.symm_apply_apply] at h1 h2
  rw [mul_assoc]
  exact ((jetNorm_component_le e.isFrame (h := (fun y _ => f y, 0))
    ⟨contMDiff_pi_space.2 fun _ => h1, contMDiff_const⟩ m).2 0).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))

omit [T2Space Y] [ConnectedSpace Y] hu hu0 in
/-- The right side of the equation for the functions of the Coulomb gauge. -/
private theorem exists_norm_embed_divergence_le
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hj : IsJetScale hT) (m : ℕ) :
    (∀ {x : ℝ → Field Y} (hx : IsSmoothFamily x), Continuous fun t => hT.embed m
      (extendedFunction e (freeOperator hn (pairSection e.isFrame (isSmoothField_slice hx t))))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y),
      ‖hT.embed m (-extendedFunction e (freeOperator hn (pairSection e.isFrame hx)) -
        -extendedFunction e (freeOperator hn (pairSection e.isFrame hy)))‖ ≤
          C * fieldNorm e.toFun (m + 1) (x - y) := by
  set E := SolvableOperator.scaleMap (isScaleBounded_extendedFunction (e := e) hj m)
  set L := SolvableOperator.scaleMap (hT.isScaleBounded_self m)
  have hE (x : FrameFields e.isFrame SpinorPair) :
      hT.embed m (extendedFunction e (freeOperator hn x)) = E (L (hT.embed (m + 1) x)) := by
    rw [SolvableOperator.scaleMap_embed, SolvableOperator.scaleMap_embed]
  obtain ⟨C, hC, h⟩ := exists_norm_embed_pairSection_le hj (m + 1)
  refine ⟨fun {x} hx => ?_, ‖E‖ * (‖L‖ * C), by positivity, fun {x y} hx hy => ?_⟩
  · simp only [hE]
    exact E.continuous.comp (L.continuous.comp (hj.continuous_embed
      (isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hx⟩) (m + 1)))
  · have h1 : pairSection e.isFrame hx - pairSection e.isFrame hy =
        pairSection e.isFrame (isSmoothField_sub hx hy) := FrameFields.ext' (by
      rw [FrameFields.coe_sub]
      exact (map_sub extendedSection (0, x) (0, y)).symm.trans
        (congrArg extendedSection (Prod.ext (sub_self _) rfl)))
    rw [neg_sub_neg, ← neg_sub, ← map_sub, ← map_sub, h1, map_neg, norm_neg, hE, mul_assoc,
      mul_assoc]
    exact E.le_opNorm_of_le (L.le_opNorm_of_le (h _ _))

/-- **The functions of the Coulomb gauge** on the cylinder, for all paths of one-forms with bounded
support, depend continuously on the path. -/
theorem exists_coulombGauge_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ → ℝ → Y → Fin 3 → ℝ,
    (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a n p.1 p.2) →
    (∀ n, ∃ R, ∀ t, R ≤ |t| → a n t = 0) → ∃ θ : ℕ → ℝ → Y → ℝ,
      (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2) ∧
      (∀ n t, ∫ y, θ n t y ∂frameVolume e.toFun = 0) ∧
      (∀ n t y, iteratedDeriv 2 (fun s => θ n s y) t = orbitAdjoint e.isFrame u 0
        (fun y k => a n t y k - 2 * frameDeriv e.toFun k (θ n t) y, 0) y) ∧
      ∀ n n' B, (∀ t, fieldNorm e.toFun (m + 2) (a n' t - a n t, 0) ≤ B) → ∀ t,
        jetNorm e.toFun (m + 1) (θ n' t - θ n t) ≤ C * B ∧
          jetNorm e.toFun m (fun y => deriv (fun s => θ n' s y - θ n s y) t) ≤ C * B := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨μ, hμ, h1⟩ := SemilinearFlow.exists_norm_embed_le_sq hT
  obtain ⟨C₁, hC₁, h1⟩ := h1 m
  obtain ⟨hcont, C₂, hC₂, h2⟩ := exists_norm_embed_divergence_le hj (m + 1)
  obtain ⟨C₃, hC₃, h3⟩ := exists_jetNorm_function_le hj (m + 1)
  obtain ⟨C₄, hC₄, h4⟩ := exists_jetNorm_function_le hj m
  refine ⟨(C₃ + C₄) * (C₁ * C₂), by positivity, fun a ha haR => ?_⟩
  choose R hR using haR
  choose θ p w hθ hm hθ2 hp hw hpd hwd hk D hD using fun n =>
    exists_functionSections hu hu0 hT (ha n) (hR n)
  refine ⟨θ, hθ, hm, hθ2, fun n n' B hB t => ?_⟩
  have hP (n : ℕ) : IsSmoothFamily fun t => ((a n t, 0) : Field Y) := ⟨ha n, contMDiff_const⟩
  have h5 := h1
    (f := fun t =>
      -extendedFunction e (freeOperator hn (pairSection e.isFrame (isSmoothField_slice (hP n') t)))
        - -extendedFunction e (freeOperator hn (pairSection e.isFrame
          (isSmoothField_slice (hP n) t))))
    (v := fun t => p n' t - p n t) (w := fun t => w n' t - w n t) (by
      simp only [map_sub, map_neg]
      exact (hcont (hP n')).neg.sub (hcont (hP n)).neg)
    (fun j t => by
      simp only [map_sub]
      exact (hpd n' j t).sub (hpd n j t))
    (fun j t => by
      simp only [map_sub (hT.embed j) (w n' _)]
      refine ((hwd n' j t).sub (hwd n j t)).congr_deriv ?_
      rw [← map_sub, add_sub_add_comm, map_sub, map_sub])
    (fun t z hz => by rw [inner_sub_right, hk n' t z hz, hk n t z hz, sub_zero])
    (fun z => ⟨‖z‖ * (D n' + D n), fun t => (abs_real_inner_le_norm _ _).trans (by
      have h6 := (norm_sub_le (p n' t) (p n t)).trans (add_le_add (hD n' t) (hD n t))
      exact (mul_le_mul_of_nonneg_left h6 (norm_nonneg z)).trans (le_mul_of_one_le_right
        (mul_nonneg (norm_nonneg z) ((norm_nonneg _).trans h6)) (by linarith [abs_nonneg t])))⟩)
    (δ := 0) (B := C₂ * B) le_rfl (by simpa using hμ.le) (fun t => by
      rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
      refine (h2 _ _).trans (mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hB t)) hC₂)
      rw [Prod.mk_sub_mk, sub_zero]) t
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h5
  have hd (n : ℕ) (y : Y) : DifferentiableAt ℝ (fun s => θ n s y) t :=
    ((hθ n).comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff.differentiable
      (by simp) t
  have hA : 0 ≤ C₁ * (C₂ * B) := (norm_nonneg _).trans h5.1
  constructor
  · refine (h3 _ (p n' t - p n t) ?_).trans ((mul_le_mul_of_nonneg_left h5.1 hC₃).trans ?_)
    · rw [FrameFields.coe_sub, hp, hp, ← map_sub]
      exact congrArg extendedSection (Prod.ext rfl (sub_self _))
    · nlinarith
  · refine (h4 _ (w n' t - w n t) ?_).trans ((mul_le_mul_of_nonneg_left h5.2 hC₄).trans ?_)
    · rw [FrameFields.coe_sub, hw, hw, ← map_sub]
      exact congrArg extendedSection (Prod.ext (funext fun y =>
        (deriv_fun_sub (hd n' y) (hd n y)).symm) (sub_self _))
    · nlinarith

/-- **The Coulomb gauge on a bounded interval** for paths of one-forms that converge in a Sobolev
norm, uniformly on bounded sets of times: the functions converge uniformly. -/
theorem exists_coulombGauge_cauchy (m : ℕ) {T : ℝ} (hT : 0 < T) {a : ℕ → ℝ → Y → Fin 3 → ℝ}
    (ha : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a n p.1 p.2)
    (hac : ∀ t r : ℝ, 0 < r → ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t,
      fieldNorm e.toFun (m + 2) (a p.1.2 p.2 - a p.1.1 p.2, 0) < r) :
    ∃ θ : ℕ → ℝ → Y → ℝ,
      (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2) ∧
      (∀ n t, ∫ y, θ n t y ∂frameVolume e.toFun = 0) ∧
      (∀ n t y, |t| ≤ T → iteratedDeriv 2 (fun s => θ n s y) t = orbitAdjoint e.isFrame u 0
        (fun y k => a n t y k - 2 * frameDeriv e.toFun k (θ n t) y, 0) y) ∧
      ∀ r > 0, ∀ᶠ p : ℕ × ℕ in atTop, ∀ t, jetNorm e.toFun (m + 1) (θ p.2 t - θ p.1 t) < r ∧
        jetNorm e.toFun m (fun y => deriv (fun s => θ p.2 s y - θ p.1 s y) t) < r := by
  obtain ⟨C, hC, h⟩ := exists_coulombGauge_le (e := e) hu hu0 m
  let χ : ContDiffBump (0 : ℝ) := ⟨T, T + 1, hT, by linarith⟩
  obtain ⟨θ, hθ, hm, h2, hle⟩ := h (fun n t => χ t • a n t)
    (fun n => (χ.contDiff.contMDiff.comp contMDiff_fst).smul (ha n)) fun n => ⟨T + 1, fun t ht => by
      rw [χ.zero_of_le_dist (by rwa [Real.dist_0_eq_abs]), zero_smul]⟩
  refine ⟨θ, hθ, hm, fun n t y ht => ?_, fun r hr => ?_⟩
  · rw [h2, χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff]), one_smul]
  · have h3 := eventually_forall_mem_of_prod (isCompact_Icc (a := -(T + 1)) (b := T + 1))
      (P := fun (p : ℕ × ℕ) t => fieldNorm e.toFun (m + 2) (a p.2 t - a p.1 t, 0) < r / (C + 1))
      fun t _ => hac t _ (by positivity)
    filter_upwards [h3] with p hp t
    have h4 := hle p.1 p.2 (r / (C + 1)) (fun t => ?_) t
    · have h5 : C * (r / (C + 1)) < r := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      exact ⟨h4.1.trans_lt h5, h4.2.trans_lt h5⟩
    · rw [← smul_sub]
      have h5 := fieldNorm_smul e.isFrame (m + 2) (x := (a p.2 t - a p.1 t, 0))
        ⟨(contMDiff_slice (ha p.2) t).sub (contMDiff_slice (ha p.1) t), contMDiff_const⟩ (χ t)
      rw [Prod.smul_mk, smul_zero] at h5
      rw [h5, abs_of_nonneg χ.nonneg]
      rcases le_total |t| (T + 1) with ht | ht
      · exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) χ.le_one).trans (hp t (abs_le.1 ht)).le
      · rw [χ.zero_of_le_dist (by rwa [Real.dist_0_eq_abs]), zero_mul]
        positivity

end MonopoleFloer
