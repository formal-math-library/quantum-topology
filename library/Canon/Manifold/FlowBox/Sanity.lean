/-
Examples and properties of flow boxes at saddles.
-/
import Canon.Manifold.FlowBox
import Canon.Export.Manifold.PseudoGradient
import Canon.Export.Manifold.PseudoGradient.Sanity
import Canon.Lemmas.Kirby.ProjectivePlaneFlow
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.SaddleFlow
import Canon.Lemmas.Manifold.SaddleStraightening
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests of flow boxes

* Example: the coordinates `(u, w)` of four-space are a flow box for the flow of the gradient of
  the Morse function `-‖u‖² + ‖w‖²`, which has index two at the origin.
* Example: the affine coordinates of the complex projective plane at `[1 : 0 : 0]` are a flow box
  for the flow `[x : y : z] ↦ [x : e⁻²ᵗ y : e²ᵗ z]`, whose other two fixed points, a source and a
  sink, are centres of none.
* Properties: the centre is fixed, the descending disc flows into the centre and the cocore flows
  out of it; running the flow backwards exchanges the two. A point of the box has coordinates in
  which the flow is a translation, as regular points of a flow have, exactly if it is not the centre.
* Non-examples: the identity flow has no flow box; for the saddle flow neither the coordinates
  in the other order nor those of a flow of another rate are one.
-/

noncomputable section

namespace Manifold.FlowBoxTests

open Set Filter Metric Manifold.SaddleFlow Export.Manifold Export.Manifold.DiagQuadratic
open scoped Manifold ContDiff Topology

/-- Example: the coordinates of four-space are a flow box for the saddle flow. -/
theorem isFlowBox_saddle : IsFlowBox SaddleFlow.flow coord :=
  ⟨coord.injective.injOn, fun p _ => isLocalDiffeomorph_coord p,
    fun u w t _ _ => flow_coord t u w⟩

/-- The saddle flow is that of a pseudo-gradient of a Morse function with a zero of index two at
the centre of its box. -/
theorem exists_pseudoGradient_saddle :
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ) (X : ∀ x, TangentSpace (𝓡 4) x),
      IsPseudoGradient 4 f X ∧ (∀ x, IsMIntegralCurve (fun t => SaddleFlow.flow t x) X) ∧
        morseIndexB (𝓡 4) f (coord 0) = 2 := by
  refine ⟨quad weight, fun x => grad weight x,
    isPseudoGradient_quad fun i => by fin_cases i <;> simp [weight],
    isMIntegralCurve_flow, ?_⟩
  rw [morseIndexB_quad, show {i : Fin 4 | weight i < 0} = {0, 1} from ?_]
  · exact Set.ncard_pair (by decide)
  · ext i; fin_cases i <;> simp [weight]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {φ : ℝ → M → M} {c : ℂ × ℂ → M}

/-- The centre of a flow box is fixed by the flow. -/
theorem flow_centre (h : IsFlowBox φ c) (t : ℝ) : φ t (c 0) = c 0 := by
  simpa [Prod.mk_zero_zero] using h.flow_eq 0 0 t (by simp [Prod.norm_def]) (by simp [Prod.norm_def])

/-- The descending disc flows into the centre. -/
theorem tendsto_descending (h : IsFlowBox φ c) {u : ℂ} (hu : ‖u‖ < 2) :
    Tendsto (fun t => φ t (c (u, 0))) atTop (𝓝 (c 0)) := by
  have hc : ContinuousAt c 0 :=
    (h.isLocalDiffeomorphAt 0 (mem_ball_self two_pos)).contMDiffAt.continuousAt
  have hlim : Tendsto (fun t : ℝ => ((Real.exp (-2 * t) • u, (0 : ℂ)) : ℂ × ℂ)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa [← Prod.mk_zero_zero] using (this.smul_const u).prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))
  refine (hc.tendsto.comp hlim).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hb : ‖Real.exp (-2 * t) • u‖ < 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg u) (Real.exp_le_one_iff.2 (by linarith))).trans_lt hu
  simpa using (h.flow_eq u 0 t (by simp [Prod.norm_def, hu]) (by simpa [Prod.norm_def] using hb)).symm

/-- The cocore flows out of the centre. -/
theorem tendsto_cocore (h : IsFlowBox φ c) {w : ℂ} (hw : ‖w‖ < 2) :
    Tendsto (fun t => φ t (c (0, w))) atBot (𝓝 (c 0)) := by
  have hc : ContinuousAt c 0 :=
    (h.isLocalDiffeomorphAt 0 (mem_ball_self two_pos)).contMDiffAt.continuousAt
  have hlim : Tendsto (fun t : ℝ => (((0 : ℂ), Real.exp (2 * t) • w) : ℂ × ℂ)) atBot (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.exp (2 * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
    simpa [← Prod.mk_zero_zero] using (tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds (this.smul_const w)
  refine (hc.tendsto.comp hlim).congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have hb : ‖Real.exp (2 * t) • w‖ < 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg w) (Real.exp_le_one_iff.2 (by linarith))).trans_lt hw
  simpa using (h.flow_eq 0 w t (by simp [Prod.norm_def, hw]) (by simpa [Prod.norm_def] using hb)).symm

/-- The flow backwards has the box with the two coordinates exchanged. -/
theorem flow_eq_swap (h : IsFlowBox φ c) (u w : ℂ) (t : ℝ)
    (hp : (u, w) ∈ ball (0 : ℂ × ℂ) 2)
    (hq : (Real.exp (-2 * t) • u, Real.exp (2 * t) • w) ∈ ball (0 : ℂ × ℂ) 2) :
    φ (-t) (c (w, u)) = c (Real.exp (2 * t) • w, Real.exp (-2 * t) • u) := by
  have h1 := h.flow_eq w u (-t) (by simpa [Prod.norm_def, and_comm] using hp)
    (by simpa [Prod.norm_def, and_comm] using hq)
  simpa using h1

/-- A multiple of one by a positive number below two, on the first axis, is in the box. -/
theorem axis_mem_box {r : ℝ} (h0 : 0 < r) (h2 : r < 2) :
    (r • (1 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2 :=
  mem_ball_zero_iff.2 (max_lt
    (by rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos h0]; exact h2) (by simp))

/-- A box separates the multiples of one on the first axis. -/
theorem eq_of_apply_axis_eq (h : IsFlowBox φ c) {r r' : ℝ} (h0 : 0 < r) (h2 : r < 2)
    (h0' : 0 < r') (h2' : r' < 2) (he : c (r • (1 : ℂ), 0) = c (r' • (1 : ℂ), 0)) : r = r' := by
  have := congrArg (fun p : ℂ × ℂ => p.1.re)
    (h.injOn (axis_mem_box h0 h2) (axis_mem_box h0' h2') he)
  simpa [Complex.smul_re] using this

/-- A flow box of a flow is none of the reversed flow. -/
theorem not_isFlowBox_reversed (h : IsFlowBox φ c) : ¬IsFlowBox (fun t => φ (-t)) c := by
  intro h'
  have h1 : Real.exp (-2 * -(1 / 4) : ℝ) < 2 := by
    have h2 : Real.exp (-2 * -(1 / 4) : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (-2 * -(1 / 4) : ℝ)]
  have h3 : Real.exp (-2 * (1 / 4) : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have e1 := h.flow_eq 1 0 (-(1 / 4)) (by simp [Prod.norm_def])
    (by simpa only [smul_zero] using axis_mem_box (Real.exp_pos _) h1)
  have e2 := h'.flow_eq 1 0 (1 / 4) (by simp [Prod.norm_def])
    (by simpa only [smul_zero] using axis_mem_box (Real.exp_pos _) (h3.trans one_lt_two))
  rw [smul_zero] at e1 e2
  have he := Real.exp_injective (eq_of_apply_axis_eq h (Real.exp_pos _) h1 (Real.exp_pos _)
    (h3.trans one_lt_two) (e1.symm.trans e2))
  norm_num at he

/-- Non-example: the identity flow has no flow box. -/
theorem not_isFlowBox_id (c : ℂ × ℂ → M) : ¬IsFlowBox (fun _ x => x) c := fun h =>
  not_isFlowBox_reversed h h

/-- Non-example: the saddle flow at half the speed does not have the coordinates as a box. -/
theorem not_isFlowBox_slow : ¬IsFlowBox (fun t => SaddleFlow.flow (t / 2)) coord := by
  intro h
  have h4 : Real.exp (-2 * 1 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have e := h.flow_eq 1 0 1 (by simp [Prod.norm_def])
    (by simpa only [smul_zero] using axis_mem_box (Real.exp_pos _) (h4.trans one_lt_two))
  simp only [flow_coord, smul_zero] at e
  have := congrArg (fun p : ℂ × ℂ => p.1.re) (coord.injective e)
  rw [Complex.smul_re, Complex.smul_re] at this
  simp at this

/-- The point `x` has coordinates in which the flow is a translation along the first axis, as
every regular point of a smooth flow has. -/
def IsStraightAt (φ : ℝ → M → M) (x : M) : Prop :=
  ∃ e : ℂ × ℂ → M, e 0 = x ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ e 0 ∧
    ∀ᶠ p : ℝ × (ℂ × ℂ) in 𝓝 0, φ p.1 (e p.2) = e (p.1 + p.2.1, p.2.2)

/-- The flow in a box is a translation near every point but the centre. -/
theorem isStraightAt_iff (h : IsFlowBox φ c) {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
    IsStraightAt φ (c p) ↔ p ≠ 0 := by
  constructor
  · rintro ⟨e, he, hd, ht⟩ rfl
    obtain ⟨U, hU, hinj⟩ := hd.exists_injOn
    have hc : Continuous fun t : ℝ => ((t : ℂ), (0 : ℂ)) := by fun_prop
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ((t : ℂ), (0 : ℂ)) ∈ U :=
      hc.tendsto 0 (by simpa [Prod.mk_zero_zero] using hU)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, φ t (e 0) = e ((t : ℂ) + 0, 0) :=
      (Continuous.prodMk_left (0 : ℂ × ℂ)).tendsto (0 : ℝ) |>.eventually
        (by simpa [Prod.mk_zero_zero] using ht)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    obtain ⟨k1, k2⟩ := hb (ε / 2) (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos] <;> linarith)
    rw [he, flow_centre h, add_zero, ← he] at k2
    have := congrArg Prod.fst (hinj (mem_of_mem_nhds hU) k1 k2)
    exact (half_pos hε).ne (Complex.ofReal_injective (by simpa using this))
  · intro h0
    obtain ⟨s, hs0, hs1, hs2⟩ := SaddleFlow.exists_straight h0
    refine ⟨c ∘ s, congrArg c hs0, IsLocalDiffeomorphAt.comp _ _ hs1
      (hs0 ▸ h.isLocalDiffeomorphAt p hp), ?_⟩
    have hc : ContinuousAt s 0 := hs1.contMDiffAt.continuousAt
    have hb : ball (0 : ℂ × ℂ) 2 ∈ 𝓝 (s 0) := hs0 ▸ isOpen_ball.mem_nhds hp
    have e1 : Tendsto (fun x : ℝ × (ℂ × ℂ) => s x.2) (𝓝 0) (𝓝 (s 0)) :=
      hc.tendsto.comp (continuous_snd.tendsto (0 : ℝ × (ℂ × ℂ)))
    have e2 : Tendsto (fun x : ℝ × (ℂ × ℂ) => s (x.1 + x.2.1, x.2.2)) (𝓝 0) (𝓝 (s 0)) := by
      refine hc.tendsto.comp ?_
      have : Continuous fun x : ℝ × (ℂ × ℂ) => ((x.1 : ℂ) + x.2.1, x.2.2) := by fun_prop
      simpa [Prod.mk_zero_zero] using this.tendsto (0 : ℝ × (ℂ × ℂ))
    filter_upwards [e1 hb, e2 hb] with x hx hx'
    have := h.flow_eq (s x.2).1 (s x.2).2 x.1 hx (hs2 x.1 x.2 ▸ hx')
    rw [← hs2] at this
    exact this

section Plane

open Kirby Kirby.ProjectivePlane

/-- The point `[1 : u : w]` of the complex projective plane. -/
def planeBox (p : ℂ × ℂ) : ProjectivePlane :=
  chartInv 0 (toR4 p)

/-- The affine point in homogeneous coordinates. -/
theorem planeBox_apply (p : ℂ × ℂ) : planeBox p = ProjectivePlane.mk ⟨vec 0 p, vec_ne_zero 0 p⟩ := by
  simp only [planeBox, chartInv, ContinuousLinearEquiv.symm_apply_apply]

/-- Example: the affine coordinates at `[1 : 0 : 0]` are a flow box for the flow
`[x : y : z] ↦ [x : e⁻²ᵗ y : e²ᵗ z]` of the complex projective plane. -/
theorem isFlowBox_plane : IsFlowBox ProjectivePlane.flow planeBox where
  injOn p _ q _ h := toR4.injective ((chartFun_chartInv 0 _).symm.trans
    ((congrArg (chartFun 0) h).trans (chartFun_chartInv 0 _)))
  isLocalDiffeomorphAt p _ := by
    refine IsLocalDiffeomorphAt.comp _ _ (toR4.toDiffeomorph.isLocalDiffeomorph p) ?_
    exact isLocalDiffeomorphAt_of_symm_contMDiffOn (chart 0).symm
      (contMDiff_chartInv 0).contMDiffOn
      (fun q hq => (contMDiffAt_chartFun hq).contMDiffWithinAt) (mem_univ _)
  flow_eq u w t _ _ := by
    rw [planeBox_apply, planeBox_apply, flow_mk]
    congr 2
    funext i
    fin_cases i <;> simp [flowFactor, vec, Fin.insertNth]

/-- Every flow box of this flow is centred at `[1 : 0 : 0]`: of its two other fixed points nothing
flows into the source `[0 : 1 : 0]`, and nothing flows out of the sink `[0 : 0 : 1]`. -/
theorem centre_of_isFlowBox_plane {c : ℂ × ℂ → ProjectivePlane}
    (h : IsFlowBox ProjectivePlane.flow c) : c 0 = planeBox 0 := by
  obtain ⟨v, hv⟩ := surjective_mk (c 0)
  obtain ⟨i, hi, hu⟩ := exists_unique_ne_zero_of_fixed (v := v) (by rw [hv]; exact flow_centre h 1)
  have h0 : ∀ k, k ≠ i → v.1 k = 0 := fun k hki => not_not.1 fun hk => hki (hu k hk)
  have hp : c 0 ∈ affine i := hv ▸ mk_mem_affine.2 hi
  have hc : ∀ k, k ≠ i → ProjectivePlane.coord i k (c 0) = 0 := fun k hki => by
    rw [← hv, coord_mk, h0 k hki, zero_div]
  have hne : ∀ p : ℂ × ℂ, p ∈ ball (0 : ℂ × ℂ) 2 → p ≠ 0 → c p ≠ c 0 := fun p hp h0 he =>
    h0 (h.injOn hp (mem_ball_self two_pos) he)
  fin_cases i
  · rw [← hv, planeBox_apply]
    refine mk_eq_mk_iff.2 ⟨v.1 0, funext fun k => ?_⟩
    fin_cases k
    · simp [vec]
    · simpa [vec, Fin.insertNth] using (h0 1 (by decide)).symm
    · simpa [vec, Fin.insertNth] using (h0 2 (by decide)).symm
  · refine absurd (eq_of_tendsto_flow ((eventually_ge_atTop 0).mono fun t ht k => ?_) hp hc
      (tendsto_descending h (u := 1) (by simp))) (hne _ (by simp [Prod.norm_def]) (by simp))
    fin_cases k <;> simp [flowFactor, -Complex.ofReal_exp] <;> linarith
  · refine absurd (eq_of_tendsto_flow ((eventually_le_atBot 0).mono fun t ht k => ?_) hp hc
      (tendsto_cocore h (w := 1) (by simp))) (hne _ (by simp [Prod.norm_def]) (by simp))
    fin_cases k <;> simp [flowFactor, -Complex.ofReal_exp] <;> linarith

end Plane

end Manifold.FlowBoxTests

end
