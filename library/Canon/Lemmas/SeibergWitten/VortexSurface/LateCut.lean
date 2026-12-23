/-
Lines which are complex linear between two times are cut twice.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ComplexVortexLine
import Canon.Lemmas.SeibergWitten.VortexSurface.EarlyCut

/-!
# Lines which are complex linear until some time

The linearised monopole equations along a flow line are made complex linear between two times. With
further unknowns and equations they are invertible. We cut them at the two ends of this interval.
The piece between them is complex linear, so its sign is one. Thus the sign of these equations is
the product of two factors, which belong to the two ends of the flow line.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_sign_after_eq`: **the sign** of these equations.
-/

open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {x y : D.Monopole} {B : ℝ →ᵇ D.ZeroTerm}
  {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  {hG : IsComplexField D.pairs slicePairSymbol (structureOf G)} {v : D.Slice → Fin 3 → ℝ}
  {r a δ K : ℝ}

private theorem continuous_one_and :
    Continuous (1 : ℝ → ℝ) ∧ ∀ t, (1 : ℝ → ℝ) t ∈ Icc (0 : ℝ) 1 :=
  ⟨continuous_one, fun _ => ⟨zero_le_one, le_rfl⟩⟩

/-- Lines which are complex linear until the time `c`. -/
private theorem norm_transition_sub_le {β₀ : D.ZeroTerm} (h₀ : Tendsto B atTop (𝓝 β₀)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ c in atTop,
    (∀ x, -(4 / 5 * c) ≤ x →
      ‖deformedPath hG δ (fun t => Real.smoothTransition (c + 1 - t)) B (x + c) -
        deformedPath hG δ (fun t => Real.smoothTransition (1 - t)) (.const ℝ β₀) x‖ ≤ η) ∧
    ∀ x, x ≤ 4 / 5 * c → ‖deformedPath hG δ (fun t => Real.smoothTransition (c + 1 - t)) B x -
      deformedPath hG δ 1 B x‖ ≤ η := by
  have hθ (s : ℝ) := continuous_smoothTransition (f := fun t => s + 1 - t) (by fun_prop)
  have hθ' := continuous_smoothTransition (f := fun t => 1 - t) (by fun_prop)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h₀.eventually (Metric.closedBall_mem_nhds _ hη))
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (5 * T)] with c h3 h4
  constructor <;> intro t ht
  · refine (norm_deformedPath_sub_le hG (hθ c) hθ' ?_).trans ?_
    · exact congrArg Real.smoothTransition (by ring)
    · exact (dist_eq_norm _ _).symm.trans_le (hT (t + c) (by linarith))
  · refine (norm_deformedPath_sub_le hG (hθ c) continuous_one_and ?_).trans ?_
    · exact Real.smoothTransition.one_of_one_le (by linarith)
    · rw [sub_self, norm_zero]
      exact hη.le

variable {τ : FieldLabel hG → FieldLabel hG →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {φ₀ : ℝ → D.Slice → ℍ[ℝ]} {φ φ' : D.Slice → ℍ[ℝ]} {F F' c : FunctionBorder D.Slice}

section Cut

variable (hβ : ∀ s : FieldLabel hG, (D.line (.const ℝ s.term)).IsInvertible)
  (hτ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : FieldLabel hG => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
    (range .inr) (fun _ _ => complexSigns (fieldJetsI hG) (fieldLpI hG)) τ)
  (hv : D.IsTurnStructure G v) (hx : Tendsto B atBot (𝓝 (D.limitTerm x.2.smooth)))
  (hy : Tendsto B atTop (𝓝 (D.limitTerm y.2.smooth)))
  (hφ₀ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖)
  (hφ : ∀ ε > 0, ∀ᶠ t in atTop, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε)
  (hF : F.IsCompact) (hc : c.IsCompact) (hm : Even F.m)
  (h : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm x.2.smooth)))).IsInvertible)
  (h' : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm y.2.smooth)))).IsInvertible)

include hβ hτ hv hx hy hφ₀ hφ hF hc hm

/-- The late end is cut off, and the rest is complex linear. -/
private theorem sign_transition_eq (s₁ : ℝ) :
    let β : FieldLabel hG := .inr ⟨_, isLinearTerm_deformedTerm hG δ _, h⟩
    let β' : FieldLabel hG := .inr ⟨_, isLinearTerm_deformedTerm hG δ _, h'⟩
    let S s := D.vortexLine r a (deformedPath hG δ (fun t => Real.smoothTransition (s + 1 - t)) B)
      φ₀ ((F.move s).append (c.double (-v))) 0
    let S' := D.vortexLine r a (deformedPath hG δ (fun t => Real.smoothTransition (1 - t))
      (.const ℝ (D.limitTerm y.2.smooth))) (fun _ => φ) F 0
    (∀ s, s₁ ≤ s → (S s).IsInvertible ∧ ∀ J, ‖J‖ ≤ K * ‖S s J‖) →
      S'.IsInvertible ∧ ∀ s, s₁ ≤ s → τ (.inl y) β (S s) = τ (.inl y) β' S' := by
  intro β β' S S' H
  have hθ (s : ℝ) := continuous_smoothTransition (f := fun t => s + 1 - t) (by fun_prop)
  have hθ' := continuous_smoothTransition (f := fun t => 1 - t) (by fun_prop)
  have hM (t : ℝ) : LipschitzWith 22 fun s => Real.smoothTransition (s + 1 - t) := by
    refine LipschitzWith.of_dist_le_mul fun s s' =>
      (Real.smoothTransition.lipschitzWith.dist_le_mul _ _).trans_eq ?_
    simp
  have hb := (tendsto_deformedPath hG (δ := δ) hx continuous_one_and).2 (.of_forall fun _ => rfl)
  have hb' := (tendsto_deformedPath hG (δ := δ) hy continuous_one_and).2 (.of_forall fun _ => rfl)
  obtain ⟨h1, h2, h3⟩ := sign_vortexLine_late hβ hτ (s := .inl y) (t := β') (u := β)
    (continuous_deformedPath hG hθ hM)
    ⟨(tendsto_deformedPath hG (B := .const ℝ _) tendsto_const_nhds hθ').1
      ((eventually_ge_atTop 1).mono fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)),
      (tendsto_deformedPath hG (B := .const ℝ _) tendsto_const_nhds hθ').2
        ((eventually_le_atBot 0).mono fun t ht =>
          Real.smoothTransition.one_of_one_le (by linarith))⟩ ⟨hb', hb⟩
    (fun s _ => ⟨(tendsto_deformedPath hG hy (hθ s)).1
      ((eventually_ge_atTop (s + 1)).mono fun t ht =>
        Real.smoothTransition.zero_of_nonpos (by linarith)),
      (tendsto_deformedPath hG hx (hθ s)).2
      ((eventually_le_atBot s).mono fun t ht =>
        Real.smoothTransition.one_of_one_le (by linarith))⟩) hF
    (hc.double (hv.contMDiff_and_dotProduct_self hG).1.continuous.neg) hm hφ₀
    (fun η hη => norm_transition_sub_le hy hη) hφ H
  refine ⟨h1.1, fun s hs => (h3 s hs).trans ?_⟩
  have h4 := hτ.eq_given (s := β') (t := β) (mem_range_self _) (mem_range_self _)
    (D.vortexLine r a (deformedPath hG δ 1 B) φ₀ (c.double (-v)) 0) ?_ h2
  · rw [complexSigns_vortexLine_double hG hv (fun t => ?_) hφ₀ hc h2, one_mul] at h4
    · exact (congrArg _ h4.symm).trans (mul_one _)
    · rw [deformedPath_apply hG continuous_one (C := 1) (fun t => by simp), Pi.one_apply, one_smul,
        add_sub_cancel]
      exact isLinearTerm_deformedTerm hG δ _
  · rw [vortexLine, borderedLine, corner_borderedBy]
    exact line_mem_lines_of_tendsto hb hb'

end Cut

open FunctionBorder (forall_equation_append) in
/-- Equations which are complex linear for a long time have invertible complex linear limits. -/
private theorem isInvertible_of_after {w : MonopoleFloer.Field D.Slice} (hw : IsSmoothField w)
    {e : ℝ} (he : e * e = 1) (hB : Tendsto (fun t => B (e * t)) atTop (𝓝 (D.limitTerm hw)))
    (hφ₀ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖) (hF : F.IsCompact) (hc : c.IsCompact)
    (hF' : F'.IsCompact) {s₀ : ℝ} (H : ∀ s s', s₀ ≤ s → s₀ ≤ s' → ∀ J,
      ‖J‖ ≤ K * ‖D.vortexLine r a (deformedPath hG δ (timeSwitch (-s') s) B) φ₀
        (F.after c F' s s') 0 J‖) :
    (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm hw)))).IsInvertible := by
  refine isInvertible_line_deformedTerm hG hw hφ₀ (B := B) (r := r) (a := a) (K := K)
    fun R η hη => ?_
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hB.eventually (Metric.closedBall_mem_nhds _ hη))
  obtain ⟨L, hL⟩ := hF.exists_forall_eq_zero
  obtain ⟨M, hM⟩ := hc.exists_forall_eq_zero
  obtain ⟨N, hN⟩ := hF'.exists_forall_eq_zero
  obtain ⟨s, h1, h2, h3, h4, h5, h6, h7⟩ := ((eventually_ge_atTop s₀).and <|
    (eventually_ge_atTop R).and <| (eventually_ge_atTop (T + R)).and <|
      (eventually_gt_atTop (L + R)).and <| (eventually_gt_atTop (M + R)).and <|
        (eventually_gt_atTop (N + R)).and <| eventually_ge_atTop 0).exists
  refine ⟨timeSwitch (-(2 * s)) (2 * s), F.after c F' (2 * s) (2 * s), e * s,
    continuous_timeSwitch _ _, ((hF.move _).append hc).append (hF'.move _), fun t ht => ?_,
    H _ _ (by linarith) (by linarith)⟩
  have h8 : |e| = 1 := by
    rw [← abs_one, abs_eq_abs]
    exact mul_self_eq_one_iff.1 he
  have h9 : |e * t - s| ≤ R := by
    have h10 : e * t - s = e * (t - e * s) := by linear_combination s * he
    rwa [h10, abs_mul, h8, one_mul]
  have h10 : |e * t| = |t| := by rw [abs_mul, h8, one_mul]
  have h11 : s - R ≤ e * t := by linarith [(abs_le.1 h9).1]
  have h12 : s - R ≤ |t| := h11.trans ((le_abs_self _).trans_eq h10)
  have h13 : |t| ≤ s + R := by
    rw [← h10]
    exact abs_le.2 ⟨by linarith, by linarith [(abs_le.1 h9).2]⟩
  obtain ⟨h14, h15⟩ := abs_le.1 h13
  refine ⟨?_, ?_, ?_⟩
  · rw [timeSwitch, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  · have h16 : B (e * (e * t)) = B t := congrArg B (by linear_combination t * he)
    rw [← h16]
    exact (dist_eq_norm _ _).symm.trans_le (hT (e * t) (by linarith))
  · have h16 := forall_equation_append (b := F.move (2 * s)) (c := c) (P := fun f => ∀ y, f t y = 0)
      (hL (t - 2 * s) (lt_abs.2 (.inr (by linarith)))) (hM t (by linarith))
    exact forall_equation_append (P := fun f => ∀ y, f t y = 0) h16
      (hN (t - -(2 * s)) (lt_abs.2 (.inl (by linarith))))

/-- **The equations which are complex linear until some time** are cut twice. -/
theorem exists_sign_after_eq (hv : D.IsTurnStructure G v) (hD : D.HasRegularLines)
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
    (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice hz.smooth t))
    (hφ₀ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖)
    (hτ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : FieldLabel hG => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
      (range .inr) (fun _ _ => complexSigns (fieldJetsI hG) (fieldLpI hG)) τ)
    (hφ : ∀ ε > 0, ∀ᶠ t in atBot, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε)
    (hφ' : ∀ ε > 0, ∀ᶠ t in atTop, ∀ p, |‖φ₀ t p‖ - ‖φ' p‖| ≤ ε)
    (hF : F.IsCompact) (hc : c.IsCompact) (hF' : F'.IsCompact) (hm : Even F.m) {s₀ : ℝ} :
    let line θ b := D.vortexLine r a (deformedPath hG δ θ B) φ₀ b 0
    let half (x : D.Monopole) φ θ b := D.vortexLine r a (deformedPath hG δ θ
      (.const ℝ (D.limitTerm x.2.smooth))) (fun _ => φ) b 0
    (∀ s s', s₀ ≤ s → s₀ ≤ s' →
      (line (timeSwitch (-s') s) (F.after (c.double (-v)) F' s s')).IsInvertible ∧
        ∀ J, ‖J‖ ≤ K * ‖line (timeSwitch (-s') s) (F.after (c.double (-v)) F' s s') J‖) →
    (half y φ' (fun t => Real.smoothTransition (1 - t)) F).IsInvertible ∧
    ∀ h : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm x.2.smooth)))).IsInvertible,
    ∃ h' : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm y.2.smooth)))).IsInvertible,
      let β : FieldLabel hG := .inr ⟨_, isLinearTerm_deformedTerm hG δ _, h⟩
      let β' : FieldLabel hG := .inr ⟨_, isLinearTerm_deformedTerm hG δ _, h'⟩
      ∀ s s', s₀ ≤ s → s₀ ≤ s' →
        τ (.inl y) (.inl x) (line (timeSwitch (-s') s) (F.after (c.double (-v)) F' s s')) =
          τ (.inl y) β' (half y φ' (fun t => Real.smoothTransition (1 - t)) F) *
            τ β (.inl x) (half x φ (fun t => Real.smoothTransition (t + 1)) F') := by
  intro line half H
  obtain ⟨hx, hy⟩ := hD.tendsto_term hz hB
  have hc' : (c.double (-v)).IsCompact :=
    hc.double (hv.contMDiff_and_dotProduct_self hG).1.continuous.neg
  have hβ : ∀ s : FieldLabel hG, (D.line (.const ℝ s.term)).IsInvertible
    | .inl x => isInvertible_line hD (.inl x)
    | .inr β => β.2.2
  have h₀ : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm x.2.smooth)))).IsInvertible :=
    isInvertible_of_after x.2.smooth (e := -1) (by norm_num)
      (hx.comp (tendsto_neg_atTop_atBot.congr fun t => (neg_one_mul t).symm)) hφ₀ hF hc' hF'
      fun s s' hs hs' => (H s s' hs hs').2
  have h₁ : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm y.2.smooth)))).IsInvertible :=
    isInvertible_of_after y.2.smooth (e := 1) (by norm_num)
      (hy.comp (tendsto_id.congr fun t => (one_mul t).symm)) hφ₀ hF hc' hF'
      fun s s' hs hs' => (H s s' hs hs').2
  have h1 (s : ℝ) (hs : s₀ ≤ s) := sign_timeSwitch_eq_mul (a := a) (r := r) (K := K) hG hβ hτ hx hy
    hφ₀ hφ ((hF.move s).append hc') hF' (hm.add (even_two.mul_left _)) h₀ s s₀ (H s · hs)
  have h2 := sign_transition_eq (a := a) (r := r) (K := 16 * K) hβ hτ hv hx hy hφ₀ hφ' hF hc hm h₀
    h₁ s₀ fun s hs => (h1 s hs).1
  exact ⟨h2.1, fun _ => ⟨h₁, fun s s' hs hs' =>
    ((h1 s hs).2.2 s' hs').trans (congrArg (· * _) (h2.2 s hs))⟩⟩

end FurtherProofs.MonopoleKnot.SliceDatum
