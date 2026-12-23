/-
The signs of trajectories after small exponential weights.
-/
import Canon.Lemmas.MonopoleFloer.Signs.LineSignExists
import Canon.Lemmas.MonopoleFloer.Signs.MovedPoints
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ConvergingSpaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EitherSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectoryBorders

/-!
# Signs of trajectories after small weights

The linearised monopole equations along a trajectory of the blow-up are a Fredholm operator on a
cylinder, and a border of it has a sign with respect to given signs of such operators.  After a
small exponential weight the border is still one, and it has the same sign if the signs of the
operators are carried along.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_isSigned_of_hasLineSign`
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology
open Set Filter Module Manifold MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- A small exponential weight as a multiple of a larger one. -/
private theorem abs_exp_sub_one_le {r δ : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) (h : δ ≤ r) (t : ℝ) :
    |Real.exp (δ * t) - 1| ≤ δ / r * (Real.exp (r * t) + Real.exp (r * -t)) := by
  have h0 : δ / r ≤ 1 := (div_le_one hr).2 h
  have h1 (s : ℝ) : Real.exp (δ * s) - 1 ≤ δ / r * Real.exp (r * s) := by
    have h2 := convexOn_exp.2 (Set.mem_univ (r * s)) (Set.mem_univ 0) (div_nonneg hδ hr.le)
      (sub_nonneg.2 h0) (add_sub_cancel _ _)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h2
    rw [← mul_assoc, div_mul_cancel₀ _ hr.ne'] at h2
    linarith [div_nonneg hδ hr.le]
  have h2 := h1 (-t)
  have h3 := Real.add_one_le_exp (δ * t)
  have h4 := Real.add_one_le_exp (δ * -t)
  have h5 := mul_nonneg (div_nonneg hδ hr.le) (Real.exp_pos (r * t)).le
  have h6 := mul_nonneg (div_nonneg hδ hr.le) (Real.exp_pos (r * -t)).le
  rw [mul_add, abs_le]
  constructor
  · linarith
  · linarith [h1 t]

/-- The square integrable functions `exp (δ t) x` converge as the weight tends to zero. -/
private theorem norm_sub_le_of_exp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {x : ℝ → G}
    {r δ : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) (h : δ ≤ r) {f f₀ g : Lp G 2 (volume : Measure ℝ)}
    (hf : f =ᵐ[volume] fun t => Real.exp (δ * t) • x t) (hf₀ : f₀ =ᵐ[volume] x)
    (hg : g =ᵐ[volume] fun t => Real.exp (r * t) • x t + Real.exp (r * -t) • x t) :
    ‖f - f₀‖ ≤ δ / r * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub f f₀, hf, hf₀, hg] with t h1 h2 h3 h4
  have h5 : Real.exp (δ * t) • x t - x t = (Real.exp (δ * t) - 1) • x t := by
    rw [sub_smul, one_smul]
  rw [h1, Pi.sub_apply, h2, h3, h4, h5, ← add_smul, norm_smul, norm_smul, ← mul_assoc,
    Real.norm_eq_abs, Real.norm_of_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)).le]
  exact mul_le_mul_of_nonneg_right (abs_exp_sub_one_le hδ hr h t) (norm_nonneg _)

/-- Corners on a segment. -/
private theorem corner_lineMap {E F W U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A j : E →L[ℝ] F} {T : W →L[ℝ] F →L[ℝ] F} {c c' : W} {R R' : E × U →L[ℝ] F × V}
    (hR : corner R = A + T c ∘L j) (hR' : corner R' = A + T (c - c') ∘L j) (z : ℝ) :
    corner (AffineMap.lineMap R R' z) = A + T (c - z • c') ∘L j := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : corner (AffineMap.lineMap R R' z) x = (1 - z) • corner R x + z • corner R' x :=
    congrArg (fun S : E × U →L[ℝ] F × V => (S (x, 0)).1) (AffineMap.lineMap_apply_module R R' z)
  rw [h1, hR, hR']
  simp only [map_sub, map_smul, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
  module

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- **Decaying paths** do not change much after a small weight. -/
private theorem eventually_dist_value_lt (u : decayingPaths D.Slice) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ, ∃ h : (u : ExtendedPath D.Slice) ∈ slowPaths D.Slice δ,
      dist ((D.slowSpaces hδ (hasRates_mul δ)).value ⟨u, h⟩) (D.decayingSpaces.value u) < ε := by
  obtain ⟨r, h1, h2, hr⟩ := ((eventually_mem_slowPaths u.2.1).and
    ((eventually_mem_slowPaths u.2.2).and self_mem_nhdsWithin)).exists
  replace hr : 0 < r := hr
  have h3 := isSquareSpace_slowSections (D := D) hr (hasRates_mul r)
  have h4 := (h3.memLp ⟨_, h2⟩).comp_measurePreserving (Measure.measurePreserving_neg volume)
  have h5 := (h3.memLp ⟨_, h1⟩).add h4
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr (div_pos (mul_pos hε hr)
    (by positivity : 0 < ‖h5.toLp‖ + 1)))] with δ hδ' hδ
  have h6 := slowPaths_le (hδ'.2.trans_le (min_le_left _ _)).le h1
  refine ⟨h6, ?_⟩
  rw [dist_eq_norm, ← D.pairs.sliceEquiv.norm_map, map_sub]
  refine (norm_sub_le_of_exp hδ.le hr (hδ'.2.trans_le (min_le_left _ _)).le
    ((isSquareSpace_slowSections hδ (hasRates_mul δ)).coeFn_sliceEquiv_value
      (hasRates_mul δ).contDiff ⟨_, h6⟩)
    ((isSquareSpace_decayingPaths.coeFn_sliceEquiv_value contDiff_const u).trans ?_)
    (h5.coeFn_toLp.trans ?_)).trans_lt ?_
  · exact .of_forall fun t => (congrArg (· • _) Real.exp_zero).trans (one_smul ℝ _)
  · refine .of_forall fun t => congrArg (fun v : FrameFields D.isLocalFrameOn SpinorPair => _ +
      Real.exp (r * -t) • (D.sectionEquiv v : Completion (SmoothSection D.pairs))) ?_
    exact FrameFields.ext' (congrArg (fun t => extendedSection (u.1 t)) (neg_neg t))
  · have h7 := (lt_div_iff₀ (by positivity)).1 (hδ'.2.trans_le (min_le_right _ _))
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr]
    linarith

/-- **Signs are constant along weights.** -/
private theorem carried_eq_of_weight {δ : ℝ} {c : ℝ →ᵇ D.ZeroTerm} {β₀ β₁ : D.ZeroTerm}
    (h₀ : Tendsto c atBot (𝓝 β₀)) (h₁ : Tendsto c atTop (𝓝 β₁)) {p q : ℕ}
    {R R' : D.pairs.cylinder.jets × (Fin p → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin q → ℝ)}
    (hR : corner R = D.pairs.evolution slicePairSymbol c)
    (hR' : corner R' = D.pairs.evolution slicePairSymbol (c - .const ℝ (δ • .id ℝ _)))
    (hi : ∀ z : unitInterval, (AffineMap.lineMap R R' (z : ℝ)).IsInvertible)
    {K : unitInterval → D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    {ς : unitInterval → BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : OrientsMoving K (fun z => D.lines (-1) (by norm_num) (β₁ - ((z : ℝ) * δ) • .id ℝ _)
      (β₀ - ((z : ℝ) * δ) • .id ℝ _)) ς) :
    (ς 0).carried D.pairJets D.pairLp R = (ς 1).carried D.pairJets D.pairLp R' := by
  have h1 := hς.carried (a := D.pairJets) (b := D.pairLp)
  have h2 := h1.eq_of_continuous
    (S := fun z : unitInterval => AffineMap.lineMap R R' (z : ℝ)) ?_ (fun z => ?_) hi 0 1
  · simpa using h2
  · exact AffineMap.lineMap_continuous.comp continuous_subtype_val
  · rw [corner_lineMap hR hR' (z : ℝ)]
    have h3 {l : Filter ℝ} {β : D.ZeroTerm} (h : Tendsto c l (𝓝 β)) :
        Tendsto (c - (z : ℝ) • .const ℝ (δ • .id ℝ _) : ℝ →ᵇ D.ZeroTerm) l
          (𝓝 (β - ((z : ℝ) * δ) • .id ℝ _)) :=
      (h.sub_const _).congr fun t => congrArg (c t - ·) (mul_smul _ _ _)
    exact evolution_mem_carriedClass (h3 h₀) (h3 h₁)

variable {γ : ℝ → BlownUp D.Slice} {x y : D.Point}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, D.TripleTerm)}

/-- The operators along the path after a weight. -/
private theorem cylinderOperator_top_zero
    (h : AreSwitchedTerms hT D.perturbation (fun t => EReal.rec x.1 γ y.1 t) K N k B)
    {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t)) (δ : ℝ) :
    D.cylinderOperator B δ ⊤ 0 =
      D.pairs.evolution slicePairSymbol (c - .const ℝ (δ • .id ℝ _)) := by
  rw [cylinderOperator_eq]
  refine congrArg (D.pairs.evolution slicePairSymbol) (BoundedContinuousFunction.ext fun t => ?_)
  have h1 : diagonal B ⊤ 0 t = B (⊤, t) := by
    rw [diagonal_apply, EReal.coe_add_top, add_zero]
  have h2 : deriv (fun t => δ * t) t = δ := by simp
  have h3 : termCongr D.sectionEquiv (diagonal B ⊤ 0 t) = c t :=
    (congrArg (termCongr D.sectionEquiv) h1).trans ((h.isPointTerm t).eq (hc t))
  have h4 := weightedTerm_apply (U := D.sectionEquiv) (hasRates_mul δ) (diagonal B ⊤ 0) t
  refine h4.trans ?_
  refine (congrArg (· - _) h3).trans ?_
  rw [h2]
  rfl

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ)
  (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
  {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
  (hβ : β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
    (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
  (h : AreSwitchedTerms hT D.perturbation (fun t => EReal.rec x.1 γ y.1 t) K N k B)

include hD hγ h₀ h₁ hβ h

/-- Borders are read by converging operators as the weight tends to zero. -/
private theorem exists_tendsto_reads {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t))
    {R₀ : D.pairs.cylinder.jets × (Fin β.m → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin β.n → ℝ)}
    (hR₀ : D.decayingSpaces.Reads (D.pairs.evolution slicePairSymbol c) β.ψ β.Q β.M R₀) :
    ∃ R : Ioi (0 : ℝ) → D.pairs.cylinder.jets × (Fin β.m → ℝ) →L[ℝ]
      Lp SlicePair 2 D.metric.cylinder.volume × (Fin β.n → ℝ),
      Tendsto R (comap (↑) (𝓝[>] (0 : ℝ))) (𝓝 R₀) ∧
      ∀ᶠ δ : Ioi (0 : ℝ) in comap (↑) (𝓝[>] (0 : ℝ)),
        (D.slowSpaces δ.2 (hasRates_mul δ)).Reads (D.cylinderOperator B δ ⊤ 0) β.ψ β.Q β.M
          (R δ) := by
  refine hR₀.exists_tendsto (realises_decayingSpaces hD hγ h₀ h₁ hc) ?_ ?_ ?_ fun u ε hε => ?_
  · refine eventually_comap.2 ((eventually_realises_cylinderOperator h.haveOperators_zero
      h.haveOperators_one h.isSquareTerm h.adjoint_apply).mono fun δ h1 i hi => ⟨rfl, ?_⟩)
    subst hi
    have h2 := (h1 i.2 ⊤ 0).2
    rw [switchedOperator_top_zero] at h2
    exact h2
  · exact .of_forall fun δ => ⟨fun v w => funext fun i =>
      (isLinearMap_of_mem_evalForms (hβ.2.1 i)).map_add _ _, fun c v => funext fun i =>
        (isLinearMap_of_mem_evalForms (hβ.2.1 i)).map_smul _ _⟩
  · have h1 : Continuous fun c : ℝ →ᵇ D.ZeroTerm => D.pairs.evolution slicePairSymbol c :=
      continuous_const.add (D.pairs.sliceTerm.continuous.clm_comp continuous_const)
    have h2 : Continuous fun δ : ℝ => c - δ • .const ℝ (.id ℝ _) := by fun_prop
    have h3 := h2.tendsto' 0 c ((congrArg (c - ·) (zero_smul ℝ _)).trans (sub_zero c))
    exact ((h1.tendsto c).comp (h3.comp (tendsto_comap.mono_right nhdsWithin_le_nhds))).congr
      fun δ => (cylinderOperator_top_zero h hc δ).symm
  · refine eventually_comap.2 ((eventually_dist_value_lt u hε).mono fun δ h1 i hi => ?_)
    subst hi
    exact h1 i.2

/-- **Small weights do not change the signs of trajectories**, if the signs `ρ` of the operators on
the cylinder are carried along with their limits. -/
theorem eventually_isSigned_of_hasLineSign {ρ : BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)} {s : ℤ} (hs : D.HasLineSign ρ γ β s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {ς : unitInterval →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)},
      (∃ K, OrientsMoving K (fun z => D.lines (-1) (by norm_num) (PointLabel.moved δ z (.inl y))
        (PointLabel.moved δ z (.inl x))) ς) →
      IsMultiple 1 (D.lines (-1) (by norm_num) (D.pointTerm y.1) (D.pointTerm x.1)) ρ (ς 0) →
      IsSigned hδ (D.cylinderOperator B δ ⊤ 0) ((ς 1).carried D.pairJets D.pairLp) β s := by
  obtain ⟨c, hc, R₀, hR₀, rfl⟩ := hs
  obtain ⟨R, hR, hR'⟩ := exists_tendsto_reads hD hγ h₀ h₁ hβ h hc hR₀
  obtain ⟨h2, h3⟩ := tendsto_of_forall_isPointTerm hγ h₀ h₁ hc
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hR₀.isInvertible.eventually_nhds
  have h4 := eventually_comap.1 (hR'.and (hR (Metric.ball_mem_nhds R₀ hr)))
  filter_upwards [h4, eventually_moved_eq hD x, eventually_moved_eq hD y] with
    δ h4 h5 h6 hδ ς ⟨K', hς⟩ hm
  obtain ⟨h7, h8⟩ := h4 ⟨δ, hδ⟩ rfl
  simp only [h5, h6] at hς
  have h9 := carried_eq_of_weight h2 h3 hR₀.toHasVectors.corner_eq
    (h7.toHasVectors.corner_eq.trans (cylinderOperator_top_zero h hc δ))
    (fun z => hb _ ((convex_ball R₀ r).lineMap_mem (Metric.mem_ball_self hr) h8 z.2)) hς
  refine ⟨hβ.2.1, R ⟨δ, hδ⟩, h7, h9.symm.trans ?_⟩
  have h10 := hR₀.toHasVectors.corner_eq ▸ evolution_mem_carriedClass h2 h3
  exact (hm _ (corner_carried_symm_mem h10) (isInvertible_carried hR₀.isInvertible)).trans
    (one_mul _)

end FurtherProofs.MonopoleKnot.SliceDatum
