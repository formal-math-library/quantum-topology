/-
Functions near a holomorphic curve are near their values on the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# Functions on normal discs

On a normal disc of a holomorphic curve a function with bounded derivatives is near its value at the
centre. Functions that are constant on normal discs are smooth, and their supports are compact.

## Main results

* `SeibergWitten.VortexSurface.abs_sub_foot_le`: functions on normal discs.
* `SeibergWitten.VortexSurface.contMDiff_spread`: functions that are constant on normal discs.
* `SeibergWitten.VortexSurface.isTestField_spread`: their supports.
-/

open Filter Manifold Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R) {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖)

include hσ hσm hn hn1 hv hv1 hd hC0 hC

/-- **Functions on a normal disc** with bounded derivatives are near their values at the centre. -/
theorem abs_sub_foot_le {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d) (hf : foot p ∈ regularSet e σ)
    {G : ℝ → Y → ℝ} {K : ℝ} (hG : ∀ q : ℝ × Y, ‖σ q.1 q.2‖ ≤ ‖σ p.1 p.2‖ → foot q = foot p →
      (∀ᶠ x in 𝓝 q, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ × Y => G x.1 x.2) x) ∧
        ∀ h, |pathDeriv e G q.1 q.2 h| ≤ K * ‖h‖) :
    |G p.1 p.2 - G (foot p).1 (foot p).2| ≤ K * C * ‖σ p.1 p.2‖ := by
  have hc : Continuous fun q : ℝ × Y => ‖σ q.1 q.2‖ := hσ.continuous.norm
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hc continuous_const
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans ((hG p le_rfl rfl).2 1)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * ‖σ p.1 p.2‖ ≤ ε :=
    ⟨ε / (‖σ p.1 p.2‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (σ p.1 p.2)]⟩
  set D : Set (ℝ × Y) := {q | ‖σ q.1 q.2‖ ≤ ‖σ p.1 p.2‖ ∧ foot q ∈ ({foot p} : Set (ℝ × Y))}
  have hD : IsCompact D := isCompact_disc hσ hσm hn hn1 hv hv1 hd hC0 hC isCompact_singleton
    (singleton_subset_iff.2 hf) hp
  have hGc : ContinuousOn (fun q : ℝ × Y => G q.1 q.2) D := fun q hq =>
    (hG q hq.1 hq.2).1.self_of_nhds.continuousAt.continuousWithinAt
  have hS : IsCompact (D ∩ (fun q : ℝ × Y => |G q.1 q.2 - G p.1 p.2| -
      (K * C + δ) * (‖σ p.1 p.2‖ - ‖σ q.1 q.2‖)) ⁻¹' Iic 0) :=
    hD.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
      ((hGc.sub continuousOn_const).abs.sub (continuousOn_const.mul
        (continuousOn_const.sub hc.continuousOn))) hD.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨q, ⟨hqD, hq⟩, hm⟩ := hS.exists_isMinOn ⟨p, ⟨le_refl ‖σ p.1 p.2‖, rfl⟩, by simp⟩
    hc.continuousOn
  have hq1 : foot q = foot p := hqD.2
  have hq2 : |G q.1 q.2 - G p.1 p.2| ≤ (K * C + δ) * (‖σ p.1 p.2‖ - ‖σ q.1 q.2‖) :=
    sub_nonpos.1 hq
  have h0 : σ q.1 q.2 = 0 := by
    by_contra h0
    have hqd : ‖σ q.1 q.2‖ < d := lt_of_le_of_lt hqD.1 hp
    set X : ℝ × Y → ℍ[ℝ] := fun x => -discField he u v σ R x
    have hX : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ X q :=
      (contMDiffAt_discField hσ hn hv hd hqd (hC q hqd)).neg
    have hGq := hG q hqD.1 hqD.2
    have h1 : ∀ᶠ x : ℝ × Y in 𝓝 q,
        |pathDeriv e G x.1 x.2 (X x)| < (K * C + δ) * ‖σ x.1 x.2‖ := by
      have h2 : ContinuousAt (fun x : ℝ × Y => pathDeriv e G x.1 x.2 (X x)) q := by
        simp only [fun x : ℝ × Y => pathDeriv_eq_sum (e := e) G x.1 x.2 (X x)]
        exact tendsto_finsetSum _ fun k _ => ((innerSL ℝ (unit k)).continuous.continuousAt.comp
          hX.continuousAt).smul (continuousAt_pathDeriv (he := he) hGq.1 (unit k))
      refine h2.abs.eventually_lt (continuousAt_const.mul hc.continuousAt) ?_
      refine (hGq.2 _).trans_lt ?_
      rw [norm_neg, add_mul, mul_assoc]
      have h3 := mul_le_mul_of_nonneg_left (norm_discField_le (hC q hqd) hC0) hK
      have h4 : 0 < δ * ‖σ q.1 q.2‖ := mul_pos hδ (norm_pos_iff.2 h0)
      linarith
    have h2 : ∃ᶠ x : ℝ × Y in 𝓝 q, foot x = foot q ∧ ‖σ x.1 x.2‖ < ‖σ q.1 q.2‖ ∧
        |G x.1 x.2 - G q.1 q.2| ≤ (K * C + δ) * (‖σ q.1 q.2‖ - ‖σ x.1 x.2‖) := by
      refine exists_mem_nhds_of_radial (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (σ := fun p : ℝ × Y => σ p.1 p.2)
        (τ := fun x : ℝ × Y => G x.1 x.2) (F := foot)
          ((contMDiffAt_tangentVector he hX).of_le (by simp)) h0 ?_
      filter_upwards [h1, hGq.1, hU.mem_nhds hqd, (hd.contMDiffOn.continuousOn.continuousAt
        (hU.mem_nhds hqd)).eventually_mem ((isOpen_regularSet (he := he) hσ).mem_nhds (hq1 ▸ hf))]
        with x hx hxG hxd hxr
      obtain ⟨h2, h3⟩ := apply_discField hσ hσm hn1 hv1 hd hC hxd hxr
      refine ⟨hσ.mdifferentiable (by simp) x, hxG.mdifferentiableAt (by simp),
        (hd.contMDiffOn.contMDiffAt (hU.mem_nhds hxd)).mdifferentiableAt (by simp), ?_, ?_, ?_⟩
      · rw [hd.mfderiv_apply x hxd]
        show tangentVector e (foot x) (R x.1 x.2 (-discField he u v σ R x)) = 0
        rw [map_neg, h2, neg_zero, tangentVector_eq_sum]
        simp
      · refine (congrArg (fun w => ⟪σ x.1 x.2, w⟫) (pathDeriv_eq_mfderiv_apply
          (hσ.mdifferentiable (by simp) x) (X x))).symm.trans ?_
        rw [← derivMap_apply, map_neg, inner_neg_right, derivMap_apply, h3]
      · exact (congrArg abs (pathDeriv_eq_mfderiv_apply (hxG.mdifferentiableAt (by simp))
          (X x))).symm.trans_le hx.le
    obtain ⟨x, hx1, hx2, hx3⟩ := h2.exists
    refine (hm ⟨⟨hx2.le.trans hqD.1, hx1.trans hqD.2⟩, ?_⟩ : ‖σ q.1 q.2‖ ≤ ‖σ x.1 x.2‖).not_gt hx2
    show |G x.1 x.2 - G p.1 p.2| - (K * C + δ) * (‖σ p.1 p.2‖ - ‖σ x.1 x.2‖) ≤ 0
    have := abs_sub_le (G x.1 x.2) (G q.1 q.2) (G p.1 p.2)
    linarith
  rw [hd.eq_self q h0] at hq1
  rw [h0, norm_zero, sub_zero, hq1, abs_sub_comm, add_mul] at hq2
  linarith

omit hσ hσm hn hn1 hv hv1 hd hC0 hC in
/-- Cut-offs of the norm are smooth. -/
theorem contDiff_smoothTransition_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℝ} (hd : 0 < d) : ContDiff ℝ ∞ fun w : V => Real.smoothTransition (2 - 3 * ‖w‖ / d) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : V) (by positivity : 0 < d / 3)] with w hw
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 3 * ‖w‖ / d ≤ 1 := by
      rw [div_le_one hd]
      linarith [mem_ball_zero_iff.1 hw]
    linarith
  · exact Real.smoothTransition.contDiffAt.comp w
      (contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_norm ℝ hw)).div_const d))

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] hσm hn hn1 hv hv1 hC0 hC in
/-- The function on normal discs with smooth values at the centres is smooth. -/
theorem contMDiff_spread {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {η : ℝ → Y → W}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => η p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => spread σ d foot η p.1 p.2 := by
  intro p
  have hd0 := hd.pos
  have h1 : 2 * d / 3 < d := by linarith
  rcases lt_or_ge ‖σ p.1 p.2‖ d with hp | hp
  · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => tubeCutoff σ d p.1 p.2 :=
      (contDiff_smoothTransition_norm hd0).comp_contMDiff hσ
    exact (h2 p).smul ((hη (foot p)).comp p (hd.contMDiffOn.contMDiffAt
      ((isOpen_lt hσ.continuous.norm continuous_const).mem_nhds hp)))
  · refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hσ.continuous.norm).mem_nhds
      (h1.trans_le hp : 2 * d / 3 < ‖σ p.1 p.2‖)] with q (hq : 2 * d / 3 < ‖σ q.1 q.2‖)
    rw [spread, tubeCutoff, Real.smoothTransition.zero_of_nonpos, zero_smul]
    rw [sub_nonpos, le_div_iff₀ hd0]
    linarith

/-- **Functions that are constant on normal discs** are smooth with compact support. -/
theorem isTestField_spread {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {η : ℝ → Y → W}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => η p.1 p.2) {K : Set (ℝ × Y)}
    (hK : IsCompact K) (hKr : K ⊆ regularSet e σ) (h0 : ∀ t y, σ t y = 0 → η t y ≠ 0 → (t, y) ∈ K)
    {Ω : Set (ℝ × Y)} (hΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ K → p ∈ Ω) :
    IsTestField Ω (spread σ d foot η) := by
  have hd0 := hd.pos
  have h1 : 2 * d / 3 < d := by linarith
  have hS := isCompact_disc hσ hσm hn hn1 hv hv1 hd hC0 hC hK hKr h1
  have h3 : Function.support (fun p : ℝ × Y => spread σ d foot η p.1 p.2) ⊆
      {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * d / 3 ∧ foot p ∈ K} := fun p hp => by
    have h4 : ‖σ p.1 p.2‖ < 2 * d / 3 := by
      by_contra h
      refine hp ?_
      simp only [spread, tubeCutoff]
      rw [Real.smoothTransition.zero_of_nonpos, zero_smul]
      rw [sub_nonpos, le_div_iff₀ hd0]
      linarith
    refine ⟨h4.le, h0 _ _ (hd.eq_zero p (h4.trans h1)) fun h => hp ?_⟩
    simp only [spread, h, smul_zero]
  have h5 := closure_minimal h3 hS.isClosed
  exact ⟨contMDiff_spread hσ hd hη, hS.of_isClosed_subset isClosed_closure h5, fun p hp =>
    hΩ p ((h5 hp).1.trans_lt h1) (h5 hp).2⟩

end SeibergWitten.VortexSurface
