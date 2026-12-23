/-
Linearised monopole equations which are complex linear at some times, along a line which is cut.
-/
import Canon.Lemmas.Analysis.SmoothTransitionBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConstantLines
import Canon.Lemmas.SeibergWitten.VortexSurface.CutVortexLines

/-!
# Lines which are complex linear at some times

The linearised monopole equations along a line are made complex linear at the times at which a
function `θ` is one. If this is so for a long time, then the complex linear equations are invertible
in the limit, and the line can be cut there.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_line_deformedTerm`: the complex linear limit
  is invertible.
* `FurtherProofs.MonopoleKnot.SliceDatum.sign_timeSwitch_eq_mul`: the early end is cut off.
-/

open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction Manifold NNReal Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

theorem continuous_smoothTransition {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => Real.smoothTransition (f t)) ∧
      ∀ t, Real.smoothTransition (f t) ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.continuous.comp hf,
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

theorem continuous_timeSwitch (a b : ℝ) :
    Continuous (timeSwitch a b) ∧ ∀ t, timeSwitch a b t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := continuous_smoothTransition (f := fun t => t - a + 1) (by fun_prop)
  obtain ⟨h3, h4⟩ := continuous_smoothTransition (f := fun t => b + 1 - t) (by fun_prop)
  exact ⟨h1.mul h3, fun t => ⟨mul_nonneg (h2 t).1 (h4 t).1, mul_le_one₀ (h2 t).2 (h4 t).1 (h4 t).2⟩⟩

private theorem lipschitzWith_timeSwitch (σ t : ℝ) :
    LipschitzWith 22 fun s => timeSwitch (-s) σ t := by
  refine LipschitzWith.of_dist_le_mul fun s s' => ?_
  have h3 := Real.smoothTransition.lipschitzWith.dist_le_mul (t - -s + 1) (t - -s' + 1)
  have h4 : dist (t - -s + 1) (t - -s' + 1) = dist s s' := by
    simp [Real.dist_eq]
  have h5 := Real.smoothTransition.nonneg (σ + 1 - t)
  have h6 := Real.smoothTransition.le_one (σ + 1 - t)
  rw [h4] at h3
  rw [timeSwitch, timeSwitch, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg h5, ← Real.dist_eq]
  exact (mul_le_of_le_one_right dist_nonneg h6).trans h3

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : IsComplexField D.pairs slicePairSymbol (structureOf G)) {δ : ℝ} {θ θ' : ℝ → ℝ}
  {B B' : ℝ →ᵇ D.ZeroTerm}

private theorem deformedPath_eq (hθ : Continuous θ ∧ ∀ t, θ t ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deformedPath hG δ θ B t = B t + θ t • (deformedTerm hG δ (B t) - B t) :=
  deformedPath_apply hG hθ.1 (C := 1)
    (fun t => abs_le.2 ⟨by linarith [(hθ.2 t).1], (hθ.2 t).2⟩) B t

/-- Terms which are made complex linear by the same amount. -/
theorem norm_deformedPath_sub_le (hθ : Continuous θ ∧ ∀ t, θ t ∈ Icc (0 : ℝ) 1)
    (hθ' : Continuous θ' ∧ ∀ t, θ' t ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (h : θ t = θ' t') :
    ‖deformedPath hG δ θ B t - deformedPath hG δ θ' B' t'‖ ≤ ‖B t - B' t'‖ := by
  rw [deformedPath_eq hG hθ, deformedPath_eq hG hθ', h]
  obtain ⟨h0, h1⟩ := hθ'.2 t'
  generalize θ' t' = κ at h0 h1
  have h2 : B t + κ • (deformedTerm hG δ (B t) - B t) -
      (B' t' + κ • (deformedTerm hG δ (B' t') - B' t')) =
        (1 - κ) • (B t - B' t') + κ • (deformedTerm hG δ (B t) - deformedTerm hG δ (B' t')) := by
    module
  have h3 : ‖deformedTerm hG δ (B t) - deformedTerm hG δ (B' t')‖ ≤ ‖B t - B' t'‖ := by
    simpa [dist_eq_norm] using (lipschitzWith_deformedTerm hG δ).dist_le_mul (B t) (B' t')
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
  linarith [mul_le_mul_of_nonneg_left h3 h0]

theorem tendsto_deformedPath {l : Filter ℝ} {β : D.ZeroTerm} (hB : Tendsto B l (𝓝 β))
    (hθ : Continuous θ ∧ ∀ t, θ t ∈ Icc (0 : ℝ) 1) :
    ((∀ᶠ t in l, θ t = 0) → Tendsto (deformedPath hG δ θ B) l (𝓝 β)) ∧
      ((∀ᶠ t in l, θ t = 1) → Tendsto (deformedPath hG δ θ B) l (𝓝 (deformedTerm hG δ β))) := by
  constructor <;> intro h
  · refine hB.congr' (h.mono fun t ht => ?_)
    rw [deformedPath_eq hG hθ, ht, zero_smul, add_zero]
  · refine (((lipschitzWith_deformedTerm hG δ).continuous.tendsto β).comp hB).congr'
      (h.mono fun t ht => ?_)
    rw [deformedPath_eq hG hθ, ht, one_smul, add_sub_cancel]
    rfl

theorem continuous_deformedPath {θ : ℝ → ℝ → ℝ}
    (hθ : ∀ s, Continuous (θ s) ∧ ∀ t, θ s t ∈ Icc (0 : ℝ) 1) {M : ℝ≥0}
    (hM : ∀ t, LipschitzWith M fun s => θ s t) :
    Continuous fun s => deformedPath hG δ (θ s) B := by
  let N := B.comp _ (lipschitzWith_deformedTerm hG δ) - B
  refine (LipschitzWith.of_dist_le_mul (K := M * ‖N‖₊) fun s s' => ?_).continuous
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
  have h1 := (hM t).dist_le_mul s s'
  have h2 := N.norm_coe_le_norm t
  rw [deformedPath_eq hG (hθ s), deformedPath_eq hG (hθ s'), dist_add_left, dist_eq_norm,
    ← sub_smul, norm_smul, ← dist_eq_norm]
  calc _ ≤ M * dist s s' * ‖N‖ := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by
      push_cast
      ring

theorem deformedPath_zero : deformedPath hG δ 0 B = B := by
  ext1 t
  simp [deformedPath_apply hG (θ := 0) continuous_zero (C := 0) (fun t => by simp)]

/-- **Complex linear limits are invertible** if lines which are complex linear for a long time are
bounded below. -/
theorem isInvertible_line_deformedTerm {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {r a K : ℝ} {φ₀ : ℝ → D.Slice → ℍ[ℝ]} (hφ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖)
    (h : ∀ R η : ℝ, 0 < η → ∃ (θ : ℝ → ℝ) (b : FunctionBorder D.Slice) (c : ℝ),
      (Continuous θ ∧ ∀ t, θ t ∈ Icc (0 : ℝ) 1) ∧ b.IsCompact ∧
      (∀ t, |t - c| ≤ R → θ t = 1 ∧ ‖B t - D.limitTerm hx‖ ≤ η ∧ ∀ j y, b.equation j t y = 0) ∧
        ∀ J, ‖J‖ ≤ K * ‖D.vortexLine r a (deformedPath hG δ θ B) φ₀ b 0 J‖) :
    (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm hx)))).IsInvertible := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_isSymmetric_deformedTerm hG δ
    ((isSymmetric_hessian hx).sub (D.isParallelSymbol_slicePairSymbol.isSymmetric_operator
      inner_slicePairSymbol)) (D.limitTerm_coe hx)
  refine isInvertible_line_of_forall hQ hQ' (K := K) fun R η hη => ?_
  obtain ⟨θ, b, c, hθ, hb, h1, h2⟩ := h R η hη
  refine ⟨deformedPath hG δ θ B, c, fun t ht => ?_, fun J hJ => ?_⟩
  · obtain ⟨h3, h4, -⟩ := h1 t ht
    refine le_trans ?_ h4
    rw [deformedPath_eq hG hθ, h3, one_smul, add_sub_cancel]
    simpa [dist_eq_norm] using (lipschitzWith_deformedTerm hG δ).dist_le_mul (B t) _
  · obtain ⟨U, hU⟩ := exists_forall_isometry D
    have h3 (j : Fin b.n) :
        ⟪D.quaternionLp (borderField r φ₀ (b.equation j)), D.spinc.pairs.jetValue J⟫ = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hJ, coeFn_quaternionLp hU ((hb.2 j).borderField hφ r)] with p h3 h4
      rcases lt_or_ge R |p.1 - c| with hp | hp
      · rw [h3 hp, inner_zero_right, Pi.zero_apply]
      · have h5 : borderField r φ₀ (b.equation j) p.1 p.2 = 0 := by
          simp [borderField, (h1 p.1 hp).2.2 j p.2]
        rw [h4, h5, map_zero, inner_zero_left, Pi.zero_apply]
    have h4 : D.vortexLine r a (deformedPath hG δ θ B) φ₀ b 0 (J, 0) =
        (D.line (deformedPath hG δ θ B) J, 0) := by
      refine Prod.ext (by simp [vortexLine, borderedLine, borderedBy_apply]) (funext fun j => ?_)
      simp [vortexLine, borderedLine, borderedBy_apply, h3]
    have h5 := h2 (J, 0)
    rw [h4, Prod.norm_mk, Prod.norm_mk, norm_zero, norm_zero, max_eq_left (norm_nonneg _),
      max_eq_left (norm_nonneg _)] at h5
    exact (MetricBundle.norm_jetValue_le J).trans h5

/-- Lines which are complex linear after the time `-c`. -/
private theorem norm_timeSwitch_sub_le {β₀ : D.ZeroTerm} (h₀ : Tendsto B atBot (𝓝 β₀)) (σ : ℝ)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ c in atTop,
    (∀ x, -(4 / 5 * c) ≤ x → ‖deformedPath hG δ (timeSwitch (-c) σ) B x -
      deformedPath hG δ (fun t => Real.smoothTransition (σ + 1 - t)) B x‖ ≤ η) ∧
    ∀ x, x ≤ 4 / 5 * c → ‖deformedPath hG δ (timeSwitch (-c) σ) B (x - c) -
      deformedPath hG δ (fun t => Real.smoothTransition (t + 1)) (.const ℝ β₀) x‖ ≤ η := by
  have hθ' := continuous_smoothTransition (f := fun t => σ + 1 - t) (by fun_prop)
  have hθ'' := continuous_smoothTransition (f := fun t => t + 1) (by fun_prop)
  obtain ⟨T, hT⟩ := eventually_atBot.1 (h₀.eventually (Metric.closedBall_mem_nhds _ hη))
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-(5 * σ)),
    eventually_ge_atTop (-(5 * T))] with c h3 h4 h5
  constructor <;> intro t ht
  · refine (norm_deformedPath_sub_le hG (continuous_timeSwitch (-c) σ) hθ' ?_).trans ?_
    · rw [timeSwitch, Real.smoothTransition.one_of_one_le (x := t - -c + 1) (by linarith), one_mul]
    · rw [sub_self, norm_zero]
      exact hη.le
  · refine (norm_deformedPath_sub_le hG (continuous_timeSwitch (-c) σ) hθ'' ?_).trans ?_
    · rw [timeSwitch, Real.smoothTransition.one_of_one_le (x := σ + 1 - (t - c))
        (by linarith), mul_one, sub_neg_eq_add, sub_add_cancel]
    · exact (dist_eq_norm _ _).symm.trans_le (hT (t - c) (by linarith))

variable {τ τ₀ : FieldLabel hG → FieldLabel hG →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {C : Set (FieldLabel hG)} (hβ : ∀ s : FieldLabel hG, (D.line (.const ℝ s.term)).IsInvertible)
  (hτ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : FieldLabel hG => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
    C τ₀ τ) {x y : D.Monopole} (hx : Tendsto B atBot (𝓝 (D.limitTerm x.2.smooth)))
  (hy : Tendsto B atTop (𝓝 (D.limitTerm y.2.smooth))) {r a K : ℝ} {φ₀ : ℝ → D.Slice → ℍ[ℝ]}
  (hφ₀ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖) {φ : D.Slice → ℍ[ℝ]}
  (hφ : ∀ ε > 0, ∀ᶠ t in atBot, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε)
  {F F' : FunctionBorder D.Slice} (hF : F.IsCompact) (hF' : F'.IsCompact) (hm : Even F.m)
  (h : (D.line (.const ℝ (deformedTerm hG δ (D.limitTerm x.2.smooth)))).IsInvertible)

include hβ hτ hx hy hφ₀ hφ hF hF' hm

/-- **The early end is cut off.** -/
theorem sign_timeSwitch_eq_mul (σ s₁ : ℝ) :
    let β : FieldLabel hG := .inr ⟨_, isLinearTerm_deformedTerm hG δ _, h⟩
    let S s := D.vortexLine r a (deformedPath hG δ (timeSwitch (-s) σ) B) φ₀
      (F.append (F'.move (-s))) 0
    let S' := D.vortexLine r a
      (deformedPath hG δ (fun t => Real.smoothTransition (σ + 1 - t)) B) φ₀ F 0
    let S'' := D.vortexLine r a (deformedPath hG δ (fun t => Real.smoothTransition (t + 1))
      (.const ℝ (D.limitTerm x.2.smooth))) (fun _ => φ) F' 0
    (∀ s, s₁ ≤ s → (S s).IsInvertible ∧ ∀ J, ‖J‖ ≤ K * ‖S s J‖) →
      (S'.IsInvertible ∧ ∀ J, ‖J‖ ≤ 16 * K * ‖S' J‖) ∧ S''.IsInvertible ∧
        ∀ s, s₁ ≤ s → τ (.inl y) (.inl x) (S s) = τ (.inl y) β S' * τ β (.inl x) S'' := by
  intro β
  have hθ (s : ℝ) := continuous_timeSwitch (-s) σ
  have hθ' := continuous_smoothTransition (f := fun t => σ + 1 - t) (by fun_prop)
  have hθ'' := continuous_smoothTransition (f := fun t => t + 1) (by fun_prop)
  refine sign_vortexLine_early hβ hτ (s := .inl y) (t := β) (u := .inl x)
    (continuous_deformedPath hG hθ (lipschitzWith_timeSwitch σ))
    ⟨(tendsto_deformedPath hG hy hθ').1 ?_, (tendsto_deformedPath hG hx hθ').2 ?_⟩
    ⟨(tendsto_deformedPath hG tendsto_const_nhds hθ'').2 ?_,
      (tendsto_deformedPath hG tendsto_const_nhds hθ'').1 ?_⟩
    (fun s _ => ⟨(tendsto_deformedPath hG hy (hθ s)).1 ?_,
      (tendsto_deformedPath hG hx (hθ s)).1 ?_⟩) hF hF' hm hφ₀
    (fun η hη => norm_timeSwitch_sub_le hG hx σ hη) hφ
  · exact (eventually_ge_atTop (σ + 1)).mono fun t ht =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact (eventually_le_atBot σ).mono fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  · exact (eventually_ge_atTop 0).mono fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  · exact (eventually_le_atBot (-1)).mono fun t ht =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
  · refine (eventually_ge_atTop (σ + 1)).mono fun t ht => ?_
    rw [timeSwitch, Real.smoothTransition.zero_of_nonpos (x := σ + 1 - t) (by linarith), mul_zero]
  · refine (eventually_le_atBot (-s - 1)).mono fun t ht => ?_
    rw [timeSwitch, Real.smoothTransition.zero_of_nonpos (x := t - -s + 1) (by linarith), zero_mul]

end FurtherProofs.MonopoleKnot.SliceDatum
