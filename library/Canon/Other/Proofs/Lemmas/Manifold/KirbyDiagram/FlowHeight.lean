import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBall
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# The height on the ball and the handles of a flow

Read by a Morse function with a gradient-like field, the collar of a stretched ball rises towards
the sphere and the core of the handle of a box descends away from its centre.

## Main results

* `Canon.FlowHandle.IsFlowBall.deriv_height_stretchedBall_pos`;
* `Canon.FlowHandle.IsFlowBox.deriv_height_handle_neg`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.FlowHandle

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {f : M → ℝ} {V : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Along a curve on the orbit of a moving point the height changes at a positive multiple of the
speed. -/
theorem exists_hasDerivAt_height_orbit (hX : IsGradientLike f V) (hφ : IsFlowOf φ V)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : φ 1 x ≠ x) {T : ℝ → ℝ} {T' r : ℝ}
    (hT : HasDerivAt T T' r) :
    ∃ d, 0 < d ∧ HasDerivAt (fun s => f (φ (T s) x)) (d * T') r :=
  ⟨_, hX.2.1 _ (hX.not_isCriticalPoint_flow hφ (fun hc => hx (hX.flow_eq_self hφ hc 1)) (T r)),
    HasDerivAt.comp (h₂ := fun s => f (φ s x)) r
      (hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x (T r)) hT⟩

/-- Along a radial line near the sphere the stretched ball rises. -/
theorem IsFlowBall.deriv_height_stretchedBall_pos {Z : Set SphereThree}
    {B : Set (EuclideanSpace ℝ (Fin 4))} {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M}
    (h : IsFlowBall φ Z B Ψ κ) (hX : IsGradientLike f V) (hφ : IsFlowOf φ V)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {e : SphereThree → ℝ} {q : SphereThree} (hq : q ∉ Z)
    (he : e q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Ioo (√2)⁻¹ 1) :
    0 < deriv (fun s : ℝ => f (stretchedBall φ κ Ψ e (s • (q : EuclideanSpace ℝ (Fin 4))))) r := by
  have hr0 : 0 < r := inv_sqrt_two_pos.trans hr.1
  have hs : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0 hr.2)
  have hev : (fun s : ℝ => f (stretchedBall φ κ Ψ e (s • (q : EuclideanSpace ℝ (Fin 4))))) =ᶠ[𝓝 r]
      fun s => f (φ (handleTime (e q) (-Real.log s)) (κ q)) :=
    (eventually_gt_nhds hr.1).mono fun s hs => congrArg f (stretchedBall_smul hs q)
  rw [hev.deriv_eq]
  have hfix : φ 1 (κ q) ≠ κ q := fun e1 => one_ne_zero <| congrArg Prod.fst <|
    h.injOn_orbit (x₁ := ((1 : ℝ), q)) ⟨mem_univ _, hq⟩ (x₂ := (0, q)) ⟨mem_univ _, hq⟩
      (e1.trans (hφ.map_zero _).symm)
  obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_height_orbit hX hφ hf hfix
    (HasDerivAt.comp (h₂ := handleTime (e q)) r
      (hasDerivAt_handleTime he.1 (.inr hs)).differentiableAt.hasDerivAt
      (Real.hasDerivAt_log hr0.ne').fun_neg)
  simp only [Function.comp_apply] at hD
  rw [hD.deriv]
  refine mul_pos hd ?_
  exact mul_pos_of_neg_of_neg (deriv_handleTime_neg he.1 he.2 (.inr hs))
    (neg_lt_zero.2 (inv_pos.2 hr0))

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- A point of a box outside the cocore moves. -/
theorem IsFlowBox.flow_ne_self {c : E × F → M} (hc : IsFlowBox φ c) {x : E} (hx : x ≠ 0)
    (hx2 : ‖x‖ < 2) : φ 1 (c (x, 0)) ≠ c (x, 0) := by
  intro h
  have hd : ((x, 0) : E × F) ∈ boxDomain := ⟨hx2, by simp⟩
  have hd' : boxFlow 1 ((x, 0) : E × F) ∈ boxDomain := by
    refine ⟨?_, by simp⟩
    show ‖Real.exp (-1) • x‖ < 2
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by norm_num))).trans_lt hx2
  rw [hc.flow_eq _ hd 1 hd'] at h
  have e : Real.exp (-1) • x = (1 : ℝ) • x := by
    simpa using congrArg Prod.fst (hc.injOn hd' hd h)
  linarith [smul_left_injective ℝ hx e, Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]

/-- Away from the centre the core of a handle descends. -/
theorem IsFlowBox.deriv_height_handle_neg {c : E × F → M} (hc : IsFlowBox φ c)
    (hX : IsGradientLike f V) (hφ : IsFlowOf φ V) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    {u : E} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r) :
    deriv (fun s : ℝ => f (handle φ c (s • u, 0))) r < 0 := by
  set x : E := ‖u‖⁻¹ • u with hx
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hx1 : ‖x‖ = 1 := by rw [hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']
  -- the time at which the core passes `x`, and its derivative
  set R : ℝ → ℝ := fun s => (s * ‖u‖) ^ 2
  set T : ℝ → ℝ := fun s =>
    profileTime (R s) 0 + Real.log (√(coreSquare (R s))) - Real.log (s * ‖u‖)
  have hR : HasDerivAt R (2 * r * ‖u‖ ^ 2) r :=
    (((hasDerivAt_id r).mul_const ‖u‖).fun_pow 2).congr_deriv (by simp; ring)
  have hR0 : 0 ≤ R r := sq_nonneg _
  have hF0 := coreSquare_pos hR0
  obtain ⟨P', hP', hP⟩ : ∃ P', P' < 0 ∧ HasDerivAt (fun s => profileTime (R s) 0) P' r := by
    refine ⟨_, ?_, hasDerivAt_profileTime hR (hasDerivAt_const r (0 : ℝ)) hR0⟩
    rw [zero_mul, add_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (deriv_profileTime hR0 le_rfl).1
  have hF : HasDerivAt (fun s => coreSquare (R s)) (deriv coreSquare (R r) * (2 * r * ‖u‖ ^ 2)) r :=
    HasDerivAt.comp (h₂ := coreSquare) r
      (contDiff_coreSquare.differentiable (by simp) _).hasDerivAt hR
  have hT : HasDerivAt T (P' + deriv coreSquare (R r) * (2 * r * ‖u‖ ^ 2) /
      (2 * √(coreSquare (R r))) /
      √(coreSquare (R r)) - 1 * ‖u‖ / (r * ‖u‖)) r :=
    (hP.add ((hF.sqrt hF0.ne').log (Real.sqrt_pos.2 hF0).ne')).sub
      (((hasDerivAt_id r).mul_const ‖u‖).log (mul_pos hr hu0).ne')
  set T' := P' + deriv coreSquare (R r) * (2 * r * ‖u‖ ^ 2) / (2 * √(coreSquare (R r))) /
    √(coreSquare (R r)) - 1 * ‖u‖ / (r * ‖u‖)
  have hT0 : T' < 0 := by
    have h2 : deriv coreSquare (R r) * (2 * r * ‖u‖ ^ 2) / (2 * √(coreSquare (R r))) /
        √(coreSquare (R r)) ≤ r⁻¹ := by
      rw [div_div, mul_assoc (2 : ℝ) (√_), Real.mul_self_sqrt hF0.le,
        div_le_iff₀ (by positivity)]
      calc deriv coreSquare (R r) * (2 * r * ‖u‖ ^ 2)
          = r⁻¹ * (2 * ((r * ‖u‖) ^ 2 * deriv coreSquare (R r))) := by field_simp
        _ ≤ r⁻¹ * (2 * coreSquare (R r)) := by
            gcongr
            exact mul_deriv_coreSquare_le hR0
    have h3 : 1 * ‖u‖ / (r * ‖u‖) = r⁻¹ := by field_simp
    simp only [T', h3]
    linarith
  -- the core is the orbit of `x`, run at that time
  have hdom : ((x, 0) : E × F) ∈ boxDomain := ⟨by rw [hx1]; norm_num, by simp⟩
  have horb : ((x, 0) : E × F) ∈ boxOrbits := by simp [boxOrbits]
  have hev : (fun s : ℝ => f (handle φ c (s • u, 0))) =ᶠ[𝓝 r] fun s => f (φ (T s) (c (x, 0))) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    rw [← hc.boxExtend_of_mem hφ horb hdom, hc.flow_boxExtend hφ horb, handle]
    congr 2
    have hn : ‖s • u‖ = s * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    have hsu : 0 < s * ‖u‖ := mul_pos hs hu0
    have hF0 : 0 < √(coreSquare (R s)) := Real.sqrt_pos.2 (coreSquare_pos (sq_nonneg _))
    refine Prod.ext ?_ (by simp [profile])
    simp only [profile, boxFlow_apply, hn, norm_zero, zero_pow two_ne_zero, T, R, hx, smul_smul]
    congr 1
    rw [neg_sub, Real.exp_sub, Real.exp_add, Real.exp_log hsu, Real.exp_log hF0, Real.exp_neg]
    field_simp
    rw [show R s = s ^ 2 * ‖u‖ ^ 2 from mul_pow _ _ _] at hF0 ⊢
    exact div_self hF0.ne'
  rw [hev.deriv_eq]
  have hxne : x ≠ 0 := norm_pos_iff.1 (hx1 ▸ one_pos)
  obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_height_orbit hX hφ hf
    (hc.flow_ne_self hxne (hx1.trans_lt one_lt_two)) hT
  rw [hD.deriv]
  exact mul_neg_of_pos_of_neg hd hT0

end Canon.FlowHandle

end
