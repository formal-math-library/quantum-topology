/-
Decaying variations along a trajectory solve an equation with gauge fixing.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingTrajectories
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.MonopoleFloer.Signs.GaugeFamilies
import Canon.Lemmas.MonopoleFloer.Signs.GaugeSolution
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowSolutions

/-!
# Solutions with gauge fixing

Let `v` be a path of variations along a trajectory between non-degenerate critical points of the
blow-up, which decays modulo gauge, and let the linearised flow equation of `v` vanish far out.  Up
to an infinitesimal gauge transformation which depends on the time, `v` is held by a path on which
the operator that orients the trajectory acts, with any gauge fixing which vanishes far out.

## Main results

* `MonopoleFloer.pathOperator_pair`: the operator on the pairs of variations.
* `MonopoleFloer.exists_pathOperator_eq_of_isDecaying`: the theorem.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Filter Set Manifold MeasureTheory Module UniformSpace
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (IsWeakEigenvector)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- Smooth paths which vanish far out are slow. -/
theorem mem_slowPaths_of_eq_zero {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {w : ExtendedPath Y}
    (h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => (w p.1).1 p.2))
    (h2 : IsSmoothFamily fun t => (w t).2) {R : ℝ} (hR : ∀ t, R ≤ |t| → w t = 0) (δ : ℝ) :
    w ∈ slowPaths Y δ := by
  have h3 : Continuous fun p : ℝ × Y => |(w p.1).1 p.2| + ‖(w p.1).2.1 p.2‖ + ‖(w p.1).2.2 p.2‖ :=
    (h1.continuous.abs.add h2.1.continuous.norm).add h2.2.continuous.norm
  have key (r : ℝ) : ∃ C : ℝ, ∀ t y,
      |(w t).1 y| + ‖(w t).2.1 y‖ + ‖(w t).2.2 y‖ ≤ C * Real.exp (-r * t) := by
    obtain ⟨C, hC, h4⟩ := exists_norm_le_exp_of_eq_zero (R := R) (f := fun t y =>
      |(w t).1 y| + ‖(w t).2.1 y‖ + ‖(w t).2.2 y‖) h3 (abs_nonneg r) fun t ht y => by simp [hR t ht]
    refine ⟨C, fun t y => (le_abs_self _).trans ((h4 t y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC))⟩
    rw [neg_mul, neg_mul, neg_le_neg_iff, ← abs_mul]
    exact le_abs_self _
  exact ⟨h1, h2, ⟨δ + 1, by linarith, (key _).imp fun C hC t _ => hC t⟩,
    fun η _ => (key η).imp fun C hC t _ => hC t⟩

section General

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {γ : ℝ → BlownUp Y} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t))
  (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))
  {v : ℝ → Tangent Y}

omit [T2Space Y] [ConnectedSpace Y] in
include hγ hc hf in
/-- **The operator** on the pairs of a path of variations. -/
theorem pathOperator_pair (hv : IsTangentAlong e γ v) (t : ℝ) :
    pathOperator he u q γ (fun _ => 0) (fun t => (0, (v t).1, fun y =>
      (v t).2.2 y + (v t).2.1 • (γ t).spinor y)) t =
      (gaugeFixing he u (γ t) ((v t).1, fun y => (v t).2.2 y + (v t).2.1 • (γ t).spinor y),
        (linearisedFlow he u q γ v t).1, fun y => (linearisedFlow he u q γ v t).2.2 y +
          (linearisedFlow he u q γ v t).2.1 • (γ t).spinor y) := by
  have hs : IsSmoothFamily fun t =>
      (((v t).1, fun y => (v t).2.2 y + (v t).2.1 • (γ t).spinor y) : Field Y) :=
    ⟨hv.1.1.1, hv.1.1.2.add ((hv.1.2.contMDiff.comp contMDiff_fst).smul hγ.1.2)⟩
  have h1 : gaugeDirection (e := e) he u (γ t) 0 = 0 :=
    Prod.ext (funext fun y => funext fun k => mul_eq_zero_of_right _ (frameDeriv_fun_const ..))
      (Prod.ext rfl (funext fun y => zero_smul ..))
  have h2 := pathOperator_apply (u := u) (q := q) (w := fun t => (0, (v t).1, fun y =>
    (v t).2.2 y + (v t).2.1 • (γ t).spinor y)) he hγ hc hs hf t
  simp only [toTangent_of_isTangent he (hc _) (hv.2 _), h1, add_zero] at h2
  rw [h2]
  exact Prod.ext (funext fun y => by simp) rfl

/-- This instance makes the search short. -/
private local instance normedSections : NormedAddCommGroup (FrameFields he SpinorPair) :=
  inferInstance

/-- This instance makes the search short. -/
private local instance innerSections : InnerProductSpace ℝ (FrameFields he SpinorPair) :=
  inferInstance

omit [T2Space Y] [ConnectedSpace Y] in
/-- Bounded pairs are bounded in square mean. -/
theorem exists_norm_pair_le {z : ℝ → Field Y} {C : ℝ}
    (hC : ∀ t y, ‖(z t).1 y‖ ≤ C ∧ ‖(z t).2 y‖ ≤ C) {p : ℝ → FrameFields he SpinorPair}
    (hp : ∀ t, ⇑(p t) = extendedSection (0, z t)) : ∃ D, ∀ t, ‖p t‖ ≤ D := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  refine ⟨_, fun t => FurtherProofs.InstantonKnot.norm_le_of_forall_norm_le (a := 2 * |C|)
    (by positivity) fun y => ?_⟩
  obtain ⟨h1, h2⟩ := hC t y
  have h3 (k : Fin 3) : (z t).1 y k * (z t).1 y k ≤ |C| ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm _ k).trans (h1.trans (le_abs_self C))) 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (h2.trans (le_abs_self C)) 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hp, ← real_inner_self_eq_norm_sq, inner_extendedSection, real_inner_self_eq_norm_sq,
    Fin.sum_univ_three]
  simp only [Pi.zero_apply]
  nlinarith [h3 0, h3 1, h3 2]

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator (he := he) hn)}
  {K₀ K₁ K₀' K₁' : End ℝ (FrameFields he SpinorPair)}
  {K K' : ℝ → End ℝ (FrameFields he SpinorPair)}

include hu hu0 hq hγ hc hf in
/-- **Solutions with gauge fixing** along a path whose operators converge, with a gap late. -/
theorem IsDecaying.exists_pathOperator_eq {c c' : BlownUp Y} (h₀ : TendsToPoint e atBot γ c)
    (h₁ : TendsToPoint e atTop γ c') (hv : IsDecaying he u γ v)
    (hconv : IsConvergingTerm hT K₀ K₁ K₀' K₁' K K')
    (hK : ∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q 0 (γ t)
      (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator (he := he) hn v))
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator (he := he) hn + K₁') 0 τ x y → x = 0 ∧ y = 0)
    {R : ℝ} (hR : ∀ t, R ≤ |t| → linearisedFlow he u q γ v t = 0) {g : ℝ → Y → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => g p.1 p.2)
    (hgR : ∀ t, R ≤ |t| → g t = 0) :
    ∃ w ∈ weightedPaths Y, ∃ F : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => F p.1 p.2) ∧
      (∀ t y, (w t).1 y = deriv (fun s => F s y) t) ∧
      (∀ t, v t = toTangent e (γ t) (w t).2 + gaugeDirection (e := e) he u (γ t) (F t)) ∧
      pathOperator he u q γ (fun _ => 0) w = fun t => (g t, (linearisedFlow he u q γ v t).1,
        fun y => (linearisedFlow he u q γ v t).2.2 y +
          (linearisedFlow he u q γ v t).2.1 • (γ t).spinor y) := by
  obtain ⟨B, B₀, B₁, hB, hB₀, hB₁, -, -, hQ'⟩ := hconv.exists_isOrderZero
  obtain ⟨C, hC⟩ := hv.exists_bound hu0 hγ h₀ h₁
  set z : ℝ → Field Y := fun t => ((v t).1, fun y => (v t).2.2 y + (v t).2.1 • (γ t).spinor y)
  set E : ℝ → Field Y := fun t => ((linearisedFlow he u q γ v t).1, fun y =>
    (linearisedFlow he u q γ v t).2.2 y + (linearisedFlow he u q γ v t).2.1 • (γ t).spinor y)
  have hpair {v : ℝ → Tangent Y} (h : IsSmoothTangentPath v) : IsSmoothFamily fun t =>
      (((v t).1, fun y => (v t).2.2 y + (v t).2.1 • (γ t).spinor y) : Field Y) :=
    ⟨h.1.1, h.1.2.add ((h.2.contMDiff.comp contMDiff_fst).smul hγ.1.2)⟩
  have hzs : IsSmoothFamily z := hpair hv.1.1
  have hEs : IsSmoothFamily E := hpair (isSmoothTangentPath_linearisedFlow hu hu0 hq hγ hv.1.1)
  -- the right hand side
  have hf₀R (t : ℝ) (ht : R ≤ |t|) : (g t, E t) = (0 : Extended Y) := by
    simp only [E, hR t ht, hgR t ht]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp))
  let f₀ : slowPaths Y 0 := ⟨fun t => (g t, E t), mem_slowPaths_of_eq_zero hg hEs hf₀R 0⟩
  -- the equation of the pair
  have hps := isSmoothFamily_extendedSection_iff (w := fun t => (0, z t)) |>.2
    ⟨contMDiff_const, hzs⟩
  let p (t : ℝ) : FrameFields he SpinorPair := .mk he _ (contMDiff_slice hps t)
  have hp (t : ℝ) : ⇑(p t) = extendedSection (0, z t) := rfl
  obtain ⟨f₁, hf₁, hf₁'⟩ := exists_solvesPath_pathOperator hu hu0 (s := fun _ => 0) hK hps hp
  -- the gauge equation
  have hh := hg.sub (isSmoothFamily_gaugeFixing hn hγ hzs)
  have hhs := isSmoothFamily_extendedSection_iff (w := fun t =>
    (fun y => g t y - gaugeFixing he u (γ t) (z t) y, 0)) |>.2
      ⟨hh, contMDiff_const, contMDiff_const⟩
  let f (t : ℝ) : FrameFields he SpinorPair := .mk he _ (contMDiff_slice hhs t)
  obtain ⟨G, hG0, hG⟩ := exists_norm_le_exp_of_eq_zero hg.continuous le_rfl fun t ht y =>
    congrFun (hgR t ht) y
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs] at hG
  obtain ⟨x, hxc, ⟨A, hA⟩, hxw, hxF⟩ := exists_isWeak_gauge (f := f) (C := C ^ 2 + G + C) hu hu0 hq
    hγ hc hf hK hT hB (fun x => by nlinarith [(hC x.1 x.2).2.2.2.1]) (fun x => by
      obtain ⟨-, -, h1, h2, -⟩ := hC x.1 x.2
      have h3 : 0 ≤ density γ x := sq_nonneg _
      nlinarith [mul_le_mul h1 h2 h3 (h3.trans h2)]) hh (fun x => by
        obtain ⟨-, -, -, -, h1⟩ := hC x.1 x.2
        exact (abs_sub _ _).trans (by nlinarith [hG x.1 x.2])) fun t => rfl
  -- the sum
  have hsum (t : ℝ) : f₁ t + f t = slowSections he 0 f₀ t := FrameFields.ext' (by
    rw [FrameFields.coe_add, hf₁', pathOperator_pair hγ hc hf hv.1]
    refine (map_add extendedSection _ _).symm.trans (congrArg extendedSection ?_)
    exact Prod.ext (funext fun y => add_sub_cancel _ _) (add_zero _))
  have hfun : (fun t => (slowSections he 0 f₀ t : Completion (FrameFields he SpinorPair))) =
      (fun t => (f₁ t : Completion (FrameFields he SpinorPair))) + fun t => (f t : Completion _) :=
    funext fun t => by rw [← hsum, Completion.coe_add]; rfl
  have hW : IsWeak toCompletion (-(toCompletion ∘ₗ freeOperator (he := he) hn)) B
      (fun t => (slowSections he 0 f₀ t : Completion (FrameFields he SpinorPair)))
        ((fun t => (p t : Completion (FrameFields he SpinorPair))) + x) := by
    rw [hfun]
    exact (hB.isWeak hf₁).add hxw
  -- its growth
  obtain ⟨D, hD⟩ := exists_norm_pair_le (fun t y => ⟨(hC t y).1, (hC t y).2.1⟩) hp
  obtain ⟨η, hη, hslow⟩ := exists_slowSections_eq hu hu0 hT B₀
  have hpc := continuous_coe_of_isSmoothFamily hu hu0 (p := p) hps
  have hf₀s := isSmoothFamily_slowSections (he := he) f₀
  have hf₀0 (t : ℝ) (ht : R ≤ |t|) :
      (slowSections he 0 f₀ t : Completion (FrameFields he SpinorPair)) = 0 := by
    have h1 : slowSections he 0 f₀ t = 0 := FrameFields.ext' (by
      rw [coe_slowSections]
      exact (congrArg extendedSection (hf₀R t ht)).trans (map_zero _))
    rw [h1, Completion.coe_zero]
  have hWb := mem_weightedBounded_of_isWeak (A := A + D) hT.toRegularOperator hQ' hgap B.continuous
    hB₁ (continuous_coe_of_isSmoothFamily hu hu0 hf₀s) hf₀0 (hpc.add hxc) (fun t => by
      have h1 := hD t
      have h2 := (norm_nonneg _).trans h1
      rw [← Completion.norm_coe] at h1
      refine (norm_add_le _ _).trans ?_
      nlinarith [hA t, sq_nonneg t]) hW hη
  obtain ⟨w, hw, hsol⟩ := hslow hB hB₀ hB₁ hQ' hgap hη le_rfl f₀ _ hWb hW
  have hwf := (pathOperator_eq_iff hu hu0 (s := fun _ => 0) hK w f₀).2 hsol
  have hws := isSmoothFamily_slowSections (he := he) w
  obtain ⟨F, hF, hF'⟩ := hxF (fun t => slowSections he 0 w t - p t) (hws.sub hps) fun t => by
    rw [Completion.coe_sub, hw]
    exact add_sub_cancel_left _ _
  have hwF (t : ℝ) : w.1 t = (0, z t) + gaugeVariation he u γ F t := by
    refine extendedSection.injective ?_
    rw [map_add, ← hF', FrameFields.coe_sub, ← hp]
    exact (add_sub_cancel _ _).symm
  refine ⟨w, w.2, F, hF, fun t y => ?_, fun t => ?_, hwf⟩
  · rw [hwF]
    exact zero_add _
  · rw [hwF, Prod.snd_add, toTangent_add_gaugeVariation, sub_add_cancel]
    exact (toTangent_of_isTangent he (hc t) (hv.1.2 t)).symm

end General

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' h₀ h₁

/-- **Solutions with gauge fixing**: variations which decay modulo gauge and solve the linearised
flow equation far out are held, up to an infinitesimal gauge transformation which depends on the
time, by a path which the operator along the trajectory carries to the same right hand side, with
any gauge fixing which vanishes far out. -/
theorem exists_pathOperator_eq_of_isDecaying {v : ℝ → Tangent Y} (hv : IsDecaying he u γ v)
    {R : ℝ} (hR : ∀ t, R ≤ |t| → linearisedFlow he u q γ v t = 0) {g : ℝ → Y → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => g p.1 p.2)
    (hgR : ∀ t, R ≤ |t| → g t = 0) :
    ∃ w ∈ weightedPaths Y, ∃ F : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => F p.1 p.2) ∧
      (∀ t y, (w t).1 y = deriv (fun s => F s y) t) ∧
      (∀ t, v t = toTangent e (γ t) (w t).2 + gaugeDirection (e := e) he u (γ t) (F t)) ∧
      pathOperator he u q γ (fun _ => 0) w = fun t => (g t, (linearisedFlow he u q γ v t).1,
        fun y => (linearisedFlow he u q γ v t).2.2 y +
          (linearisedFlow he u q γ v t).2.1 • (γ t).spinor y) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨K, ⟨K', hK⟩, h⟩ :=
    exists_mem_convergingTerms_haveOperators hu hu0 hq hT hγ hc.1 hc'.1 h₀ h₁ 0
  obtain ⟨-, -, B₁, -, -, -, -, h2, h3⟩ := hK.exists_isOrderZero
  exact hv.exists_pathOperator_eq hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1 h₀ h₁ hK (fun t => h t)
    (fun τ x y => eq_zero_of_isWeakEigenvector hu hu0 hq hc' (h ⊤) fun v w => by
      rw [← Completion.inner_coe (K ⊤ v), ← Completion.inner_coe v, ← h2, h3]) hR hg hgR

end MonopoleFloer
