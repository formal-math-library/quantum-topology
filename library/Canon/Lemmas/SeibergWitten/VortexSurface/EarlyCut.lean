/-
Lines which are complex linear for a while at early times, and real after that, are cut twice.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedTerms

/-!
# Lines which are real after some time

The linearised monopole equations along a flow line are made complex linear for a while, long before
the flow line passes. With further unknowns and equations they are invertible. We cut them where
they become complex linear and where they become real again. So their sign is the product of the
sign of the flow line and of two factors which belong to its early end.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_sign_before_eq`: **the sign** of these equations.
-/

open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {x y : D.Monopole} {B : ℝ →ᵇ D.ZeroTerm}

/-- **The terms along a flow line** converge to those of its ends. -/
theorem HasRegularLines.tendsto_term (hD : D.HasRegularLines) {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
    (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice hz.smooth t)) :
    Tendsto B atBot (𝓝 (D.limitTerm x.2.smooth)) ∧
      Tendsto B atTop (𝓝 (D.limitTerm y.2.smooth)) := by
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  obtain ⟨B', -, h1, h2⟩ := exists_operator_eq_line (hN x) (hN y) hz
  obtain rfl : B' = B := BoundedContinuousFunction.ext fun t => (h1 t).trans (hB t).symm
  exact h2

variable {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  {hG : IsComplexField D.pairs slicePairSymbol (structureOf G)} {r a δ K : ℝ}
  {τ τ₀ : FieldLabel hG → FieldLabel hG →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {C : Set (FieldLabel hG)} {φ₀ : ℝ → D.Slice → ℍ[ℝ]} {φ : D.Slice → ℍ[ℝ]}
  {F F' : FunctionBorder D.Slice}

section Cut

variable (hβ : ∀ s : FieldLabel hG, (D.line (.const ℝ s.term)).IsInvertible)
  (hτ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : FieldLabel hG => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
    C τ₀ τ) (hx : Tendsto B atBot (𝓝 (D.limitTerm x.2.smooth)))
  (hy : Tendsto B atTop (𝓝 (D.limitTerm y.2.smooth)))
  (hφ₀ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖)
  (hφ : ∀ ε > 0, ∀ᶠ t in atBot, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε)
  (hF : F.IsCompact) (hF' : F'.IsCompact) (hm : Even F.m)
  (h : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm x.2.smooth)))).IsInvertible)

include hβ hτ hx hy hφ₀ hφ hF hF' hm

/-- The early end, which is complex linear, is cut off. -/
private theorem sign_transition_eq_mul (s₁ : ℝ) :
    let β : FieldLabel hG := .inr ⟨_, isLinearTerm_deformedTerm hG δ _, h⟩
    let S s := D.vortexLine r a (deformedPath hG δ (fun t => Real.smoothTransition (-s + 1 - t)) B)
      φ₀ (F.append (F'.move (-s))) 0
    let S' := D.vortexLine r a B φ₀ F 0
    let S'' := D.vortexLine r a (deformedPath hG δ (fun t => Real.smoothTransition (1 - t))
      (.const ℝ (D.limitTerm x.2.smooth))) (fun _ => φ) F' 0
    (∀ s, s₁ ≤ s → (S s).IsInvertible ∧ ∀ J, ‖J‖ ≤ K * ‖S s J‖) →
      (S'.IsInvertible ∧ ∀ J, ‖J‖ ≤ 16 * K * ‖S' J‖) ∧ S''.IsInvertible ∧
        ∀ s, s₁ ≤ s → τ (.inl y) β (S s) = τ (.inl y) (.inl x) S' * τ (.inl x) β S'' := by
  intro β
  have hθ (s : ℝ) := continuous_smoothTransition (f := fun t => -s + 1 - t) (by fun_prop)
  have hθ' := continuous_smoothTransition (f := fun t => 1 - t) (by fun_prop)
  have hM (t : ℝ) : LipschitzWith 22 fun s => Real.smoothTransition (-s + 1 - t) := by
    refine LipschitzWith.of_dist_le_mul fun s s' =>
      (Real.smoothTransition.lipschitzWith.dist_le_mul _ _).trans_eq ?_
    simp
  refine sign_vortexLine_early hβ hτ (s := .inl y) (t := .inl x) (u := β)
    (continuous_deformedPath hG hθ hM) ⟨hy, hx⟩
    ⟨(tendsto_deformedPath hG tendsto_const_nhds hθ').1 ?_,
      (tendsto_deformedPath hG tendsto_const_nhds hθ').2 ?_⟩
    (fun s _ => ⟨(tendsto_deformedPath hG hy (hθ s)).1 ?_,
      (tendsto_deformedPath hG hx (hθ s)).2 ?_⟩) hF hF' hm hφ₀ (fun η hη => ?_) hφ
  · exact (eventually_ge_atTop 1).mono fun t ht =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact (eventually_le_atBot 0).mono fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  · exact (eventually_ge_atTop (-s + 1)).mono fun t ht =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact (eventually_le_atBot (-s)).mono fun t ht =>
      Real.smoothTransition.one_of_one_le (by linarith)
  · obtain ⟨T, hT⟩ := eventually_atBot.1 (hx.eventually (Metric.closedBall_mem_nhds _ hη))
    filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop (-(5 * T))] with c h3 h4
    constructor <;> intro t ht
    · have h5 := norm_deformedPath_sub_le hG (δ := δ) (B := B) (B' := B) (hθ c)
        (θ' := 0) ⟨continuous_zero, fun _ => ⟨le_rfl, zero_le_one⟩⟩ (t := t) (t' := t)
        (Real.smoothTransition.zero_of_nonpos (by linarith))
      rw [deformedPath_zero, sub_self, norm_zero] at h5
      exact h5.trans hη.le
    · refine (norm_deformedPath_sub_le hG (hθ c) hθ' ?_).trans ?_
      · exact congrArg Real.smoothTransition (by ring)
      · exact (dist_eq_norm _ _).symm.trans_le (hT (t - c) (by linarith))

end Cut

open FunctionBorder (forall_equation_append) in
/-- **The equations which are real after some time** are cut twice. -/
theorem exists_sign_before_eq (hD : D.HasRegularLines) {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
    (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice hz.smooth t))
    (hφ₀ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖)
    (hτ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : FieldLabel hG => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
      C τ₀ τ) (hφ : ∀ ε > 0, ∀ᶠ t in atBot, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε)
    {E : FunctionBorder D.Slice} (hE : E.IsCompact) (hF : F.IsCompact) (hF' : F'.IsCompact)
    (hEm : Even E.m) (hFm : Even F.m) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    let line θ b := D.vortexLine r a (deformedPath hG δ θ B) φ₀ b 0
    let half θ b := D.vortexLine r a (deformedPath hG δ θ (.const ℝ (D.limitTerm x.2.smooth)))
      (fun _ => φ) b 0
    (∀ s s', s₀ ≤ s → s + s₀ ≤ s' →
      (line (timeSwitch (-s') (-s)) (E.before F F' s s')).IsInvertible ∧
        ∀ J, ‖J‖ ≤ K * ‖line (timeSwitch (-s') (-s)) (E.before F F' s s') J‖) →
    (D.vortexLine r a B φ₀ E 0).IsInvertible ∧
    (half (fun t => Real.smoothTransition (1 - t)) F).IsInvertible ∧
    ∃ h : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm x.2.smooth)))).IsInvertible,
      let β : FieldLabel hG := .inr ⟨_, isLinearTerm_deformedTerm hG δ _, h⟩
      ∀ s s', s₀ ≤ s → s + s₀ ≤ s' →
        τ (.inl y) (.inl x) (line (timeSwitch (-s') (-s)) (E.before F F' s s')) =
          τ (.inl y) (.inl x) (D.vortexLine r a B φ₀ E 0) *
            τ (.inl x) β (half (fun t => Real.smoothTransition (1 - t)) F) *
            τ β (.inl x) (half (fun t => Real.smoothTransition (t + 1)) F') := by
  intro line half H
  obtain ⟨hx, hy⟩ := hD.tendsto_term hz hB
  have h : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm x.2.smooth)))).IsInvertible := by
    refine isInvertible_line_deformedTerm hG x.2.smooth hφ₀ (B := B) (r := r) (a := a) (K := K)
      fun R η hη => ?_
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hx.eventually (Metric.closedBall_mem_nhds _ hη))
    obtain ⟨L, hL⟩ := hE.exists_forall_eq_zero
    obtain ⟨M, hM⟩ := hF.exists_forall_eq_zero
    obtain ⟨N, hN⟩ := hF'.exists_forall_eq_zero
    obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := ((eventually_ge_atTop s₀).and <|
      (eventually_ge_atTop R).and <| (eventually_ge_atTop (-T)).and <|
        (eventually_gt_atTop L).and <| (eventually_gt_atTop (M + R)).and <|
          eventually_gt_atTop (N + R)).exists
    refine ⟨timeSwitch (-(3 * s)) (-s), E.before F F' s (3 * s), -(2 * s),
      continuous_timeSwitch _ _, (hE.append (hF.move _)).append (hF'.move _), fun t ht => ?_,
      (H s (3 * s) (by linarith) (by linarith)).2⟩
    obtain ⟨h7, h8⟩ := abs_le.1 ht
    refine ⟨?_, ?_, ?_⟩
    · rw [timeSwitch, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    · exact (dist_eq_norm _ _).symm.trans_le (hT t (by linarith))
    · have h9 := forall_equation_append (b := E) (c := F.move (-s)) (P := fun f => ∀ y, f t y = 0)
        (hL t (lt_abs.2 (.inr (by linarith)))) (hM (t - -s) (lt_abs.2 (.inr (by linarith))))
      exact forall_equation_append (P := fun f => ∀ y, f t y = 0) h9
        (hN (t - -(3 * s)) (lt_abs.2 (.inl (by linarith))))
  have hβ : ∀ s : FieldLabel hG, (D.line (.const ℝ s.term)).IsInvertible
    | .inl x => isInvertible_line hD (.inl x)
    | .inr β => β.2.2
  have h1 (s : ℝ) (hs : s₀ ≤ s) := sign_timeSwitch_eq_mul (a := a) (r := r) (K := K) hG hβ hτ hx hy
    hφ₀ hφ (hE.append (hF.move (-s))) hF' (hEm.add hFm) h (-s) (s + s₀) (H s · hs)
  have h2 := sign_transition_eq_mul (a := a) (r := r) (K := 16 * K) hβ hτ hx hy hφ₀ hφ hE hF hEm h
    s₀ fun s hs => (h1 s hs).1
  refine ⟨h2.1.1, h2.2.1, h, fun s s' hs hs' => ?_⟩
  exact ((h1 s hs).2.2 s' hs').trans (congrArg (· * _) (h2.2.2 s hs))

end FurtherProofs.MonopoleKnot.SliceDatum
