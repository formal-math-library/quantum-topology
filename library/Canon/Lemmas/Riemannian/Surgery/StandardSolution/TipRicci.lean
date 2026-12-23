/-
The Ricci curvature at the tips of flows from nearly standard caps.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCapFlow
import Canon.Lemmas.Riemannian.Surgery.Compactness.CurvatureConvergence
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapLimitEnd
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Ricci

/-!
# The tips of caps stay curved

The Ricci curvature of the standard cap is positive at its tip. Pinched flows from nearly standard
caps with bounded scalar curvature that last for short times end near the cap; on a longer interval
they have a limit with non-negative curvature, so by the strong minimum principle the Ricci
curvature stays positive up to the last time. In both cases the bound is uniform.

* `Riemannian.IsPinchedScaled.exists_pos_mul_le_ricci_tip`: the bound.
-/

open Set Filter Matrix
open scoped ContDiff Topology
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space Form)

open StandardCap (capCoord isMetricOn_capCoord)

/-- A positive Ricci form at the origin persists, uniformly, along a convergent sequence. -/
theorem exists_pos_le_sum_ric_of_tendstoNear {F : ℕ → Space 3 → Form 3} {g : Space 3 → Form 3}
    (hF : ∀ᶠ k in atTop, IsMetricOn (F k) (Metric.ball 0 1)) (hg : IsMetricOn g univ)
    (hlim : TendstoNear atTop F g 0)
    (hpos : ∀ v : Space 3, v ≠ 0 → 0 < ∑ i, ∑ j, v i * v j * Coord.ric g i j 0) :
    ∃ a > 0, ∃ b > 0, ∀ᶠ k in atTop, ∀ v : Space 3,
      a * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, v i * v j * Coord.ric (F k) i j 0 ∧
        F k 0 v v ≤ b * ‖v‖ ^ 2 := by
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : Space 3) 1).exists_isMinOn
    ⟨EuclideanSpace.single 0 1, by simp⟩
    (f := fun v : Space 3 => ∑ i, ∑ j, v i * v j * Coord.ric g i j 0)
    (Continuous.continuousOn (by fun_prop))
  set a : ℝ := ∑ i, ∑ j, v₀ i * v₀ j * Coord.ric g i j 0 with ha
  have ha0 : 0 < a := hpos v₀ fun h => by simp [h] at hv₀
  have hmin' : ∀ v : Space 3, a * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, v i * v j * Coord.ric g i j 0 := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h := hmin (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Space 3) 1 by simp [norm_smul, hn.ne'])
    have e : ∑ i, ∑ j, (‖v‖⁻¹ • v) i * (‖v‖⁻¹ • v) j * Coord.ric g i j 0 =
        (‖v‖ ^ 2)⁻¹ * ∑ i, ∑ j, v i * v j * Coord.ric g i j 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [mem_ofPred_eq] at h
    rw [e, le_inv_mul_iff₀ (by positivity)] at h
    linarith
  refine ⟨a / 2, half_pos ha0, ‖g 0‖ + 1, by positivity, ?_⟩
  have hg1 : IsMetricOn g (Metric.ball 0 1) := ⟨Metric.isOpen_ball,
    hg.contDiffOn.mono (subset_univ _), hg.symm, fun z _ w hw => hg.pos z (mem_univ z) w hw⟩
  have h0 : (0 : Space 3) ∈ Metric.ball (0 : Space 3) 1 := Metric.mem_ball_self one_pos
  have hric : ∀ᶠ k in atTop, ∀ p : Fin 3 × Fin 3,
      |Coord.ric (F k) p.1 p.2 0 - Coord.ric g p.1 p.2 0| ≤ a / 18 :=
    eventually_all.2 fun p => by
      have h := (Coord.tendstoNear_ric hF hg1 h0 hlim p.1 p.2).tendsto_apply
      filter_upwards [Metric.tendsto_nhds.1 h _ (show 0 < a / 18 by positivity)] with k hk
      rw [Real.dist_eq] at hk
      exact hk.le
  have : FiniteDimensional ℝ (Form 3) := ContinuousLinearMap.finiteDimensional
  filter_upwards [hric, hlim.tendsto_apply.norm.eventually (eventually_le_nhds (lt_add_one ‖g 0‖))]
    with k hk hk' v
  refine ⟨?_, (le_abs_self _).trans ((F k 0).le_opNorm₂ v v |>.trans ?_)⟩
  · have hdiff : |∑ i, ∑ j, v i * v j * (Coord.ric (F k) i j 0 - Coord.ric g i j 0)| ≤
        a / 2 * ‖v‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ => a / 18 * ‖v‖ ^ 2)
          fun j _ => ?_)).trans (le_of_eq ?_))
      · rw [abs_mul, abs_mul, mul_comm (a / 18), sq]
        refine mul_le_mul (mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg v)) (hk (i, j))
          (abs_nonneg _) (by positivity) <;>
          exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v _)
      · simp [Finset.sum_const]
        ring
    simp only [mul_sub, Finset.sum_sub_distrib] at hdiff
    linarith [(abs_le.1 hdiff).1, hmin' v]
  · rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right hk' (by positivity)

/-- The Ricci curvature of the standard cap is positive at its tip. -/
theorem sum_ric_capCoord_zero_pos {v : Space 3} (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, v i * v j * Coord.ric (capCoord (E := Space 3)) i j 0 := by
  have h : ∑ i, ∑ j, v i * v j * Coord.ric (capCoord (E := Space 3)) i j 0 =
      4 * StandardCap.rate 0 * ‖v‖ ^ 2 := by
    simp only [StandardCap.ric_capCoord_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    ring
  rw [h]
  exact mul_pos (mul_pos four_pos (StandardCap.rate_pos 0)) (pow_pos (norm_pos_iff.2 hv) 2)

namespace IsPinchedScaled

variable {G : ℕ → ℝ → Space 3 → Form 3} {Q L : ℕ → ℝ} {C T : ℝ}

/-- The bound at a positive limit of the times. -/
theorem exists_pos_mul_le_ricci_tip_of_pos (hp : IsPinchedScaled G Q L C) (hT : 0 < T)
    (hL : Tendsto L atTop (𝓝 T))
    (hflow : ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 (L k)) (Metric.ball 0 r))
    (hinit : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop K)
    (hQ : Tendsto Q atTop atTop) :
    ∃ c > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ k in atTop, ∀ v : Space 3,
      c * G (φ k) (L (φ k)) 0 v v ≤
        ∑ i, ∑ j, v i * v j * Coord.ric (G (φ k) (L (φ k))) i j 0 := by
  obtain ⟨φ, H, hφ, hH, hH0, hnn, -, -, hend⟩ :=
    hp.exists_subseq_lifetimes_of_pos hT hL hflow hinit hQ
  have hTI : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
  -- the strong minimum principle
  have hpsd : ∀ t ∈ Icc 0 T, ∀ y ∈ (univ : Set (Space 3)),
      (Coord.ricMatrix (H t) y).PosSemidef := fun t ht y _ => by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · simpa [Matrix.IsHermitian, Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
        Coord.isSymm_ricMatrix (hH.isMetricOn t) (mem_univ y)
    · rw [star_trivial, Coord.dotProduct_mulVec_eq_sum]
      exact (hH.isMetricOn t).sum_ric_nonneg_of_apply (mem_univ y) (hnn t ht y) (WithLp.toLp 2 x)
  have hpos0 : (Coord.ricMatrix (H 0) 0).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · exact (hpsd 0 (left_mem_Icc.2 hT.le) 0 (mem_univ _)).isHermitian
    · rw [star_trivial, Coord.dotProduct_mulVec_eq_sum, hH0]
      exact sum_ric_capCoord_zero_pos (v := WithLp.toLp 2 x)
        fun h => hx (congrArg WithLp.ofLp h)
  have hposT := Coord.posDef_ricMatrix_of_posDef hH ordConnected_Icc
    (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hT.le) hTI hT.ne) isOpen_univ convex_univ hpsd
    (left_mem_Icc.2 hT.le) hTI hT (mem_univ 0) (mem_univ 0) hpos0
  have hmet : ∀ r : ℝ, ∀ᶠ k in atTop, IsMetricOn (G (φ k) (L (φ k))) (Metric.ball 0 r) := fun r =>
    (hφ.tendsto_atTop.eventually (hflow r)).mono fun k hk => hk.isMetricOn _
  obtain ⟨a, ha, b, hb, hev⟩ := exists_pos_le_sum_ric_of_tendstoNear (hmet 1) (hH.isMetricOn T)
    (tendstoNear_of_exhausting (contDiffOn_univ.1 (hH.isMetricOn T).contDiffOn) hmet hend 0)
    fun v hv => by
      have h := hposT.dotProduct_mulVec_pos (x := (v : Fin 3 → ℝ))
        fun h => hv (WithLp.ofLp_injective 2 h)
      rwa [star_trivial, Coord.dotProduct_mulVec_eq_sum] at h
  refine ⟨a / b, div_pos ha hb, φ, hφ, hev.mono fun k hk v => le_trans ?_ (hk v).1⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  exact (mul_le_mul_of_nonneg_left (hk v).2 ha.le).trans_eq (by ring)

/-- The bound for times that tend to zero. -/
theorem exists_pos_mul_le_ricci_tip_of_zero (hp : IsPinchedScaled G Q L C)
    (hL0 : ∀ k, 0 < L k) (hL : Tendsto L atTop (𝓝 0))
    (hflow : ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 (L k)) (Metric.ball 0 r))
    (hinit : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop K)
    (hQ : Tendsto Q atTop atTop) :
    ∃ c > 0, ∀ᶠ k in atTop, ∀ v : Space 3,
      c * G k (L k) 0 v v ≤ ∑ i, ∑ j, v i * v j * Coord.ric (G k (L k)) i j 0 := by
  have hmet : ∀ r : ℝ, ∀ᶠ k in atTop, IsMetricOn (G k (L k)) (Metric.ball 0 r) := fun r =>
    (hflow r).mono fun k hk => hk.isMetricOn _
  have hcap := isMetricOn_capCoord (E := Space 3)
  obtain ⟨a, ha, b, hb, hev⟩ := exists_pos_le_sum_ric_of_tendstoNear (hmet 1) hcap
    (tendstoNear_of_exhausting (contDiffOn_univ.1 hcap.contDiffOn) hmet
      (fun S hS l => hp.tendstoUniformlyOn_lifetimes_of_zero hL0 hL hflow hinit hQ hS l) 0)
    fun v hv => sum_ric_capCoord_zero_pos hv
  refine ⟨a / b, div_pos ha hb, hev.mono fun k hk v => le_trans ?_ (hk v).1⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  exact (mul_le_mul_of_nonneg_left (hk v).2 ha.le).trans_eq (by ring)

/-- **The tips stay curved**: along pinched flows from nearly standard caps with bounded scalar
curvature on bounded intervals of time, a constant bounds the Ricci curvature at the tip at the
last time below by the metric. -/
theorem exists_pos_mul_le_ricci_tip (hp : IsPinchedScaled G Q L C) {θ : ℝ}
    (hL : ∀ k, 0 < L k ∧ L k ≤ θ)
    (hflow : ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 (L k)) (Metric.ball 0 r))
    (hinit : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop K)
    (hQ : Tendsto Q atTop atTop) :
    ∃ c > 0, ∀ᶠ k in atTop, ∀ v : Space 3, c * G k (L k) 0 v v ≤ ricci (G k (L k)) 0 v v := by
  suffices h : ∃ c > 0, ∀ᶠ k in atTop, ∀ v : Space 3,
      c * G k (L k) 0 v v ≤ ∑ i, ∑ j, v i * v j * Coord.ric (G k (L k)) i j 0 by
    obtain ⟨c, hc, hev⟩ := h
    refine ⟨c, hc, ?_⟩
    filter_upwards [hev, hflow 1] with k hk hkf v
    rw [Coord.ricci_eq_sum_ric (hkf.isMetricOn _) (Metric.mem_ball_self one_pos)]
    exact hk v
  by_contra hnot
  push Not at hnot
  obtain ⟨σ, hσ, hbad⟩ := extraction_forall_of_frequently (P := fun j k => ∃ v : Space 3,
      ∑ i, ∑ l, v i * v l * Coord.ric (G k (L k)) i l 0 < 1 / (j + 1 : ℝ) * G k (L k) 0 v v)
    fun j => (hnot _ (by positivity)).mono fun k hk => hk
  obtain ⟨T, hT, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ j, L (σ j) ∈ Icc 0 θ from fun j => ⟨(hL _).1.le, (hL _).2⟩)
  have hσψ := hσ.comp hψ
  have hp' : IsPinchedScaled (G ∘ σ ∘ ψ) (Q ∘ σ ∘ ψ) (L ∘ σ ∘ ψ) C := fun r =>
    hσψ.tendsto_atTop.eventually (hp r)
  have hflow' : ∀ r : ℝ, ∀ᶠ k in atTop,
      Coord.IsFlowOn ((G ∘ σ ∘ ψ) k) (Icc 0 ((L ∘ σ ∘ ψ) k)) (Metric.ball 0 r) := fun r =>
    hσψ.tendsto_atTop.eventually (hflow r)
  have hinit' : ∀ K, IsCompact K → ∀ l,
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l ((G ∘ σ ∘ ψ) k 0))
        (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop K := fun K hK l u hu =>
    hσψ.tendsto_atTop.eventually (hinit K hK l u hu)
  obtain ⟨c, hc, φ, hφ, hev⟩ : ∃ c > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ k in atTop,
      ∀ v : Space 3, c * G (σ (ψ (φ k))) (L (σ (ψ (φ k)))) 0 v v ≤
        ∑ i, ∑ l, v i * v l * Coord.ric (G (σ (ψ (φ k))) (L (σ (ψ (φ k))))) i l 0 := by
    rcases hT.1.eq_or_lt with h | h
    · obtain ⟨c, hc, hev⟩ := hp'.exists_pos_mul_le_ricci_tip_of_zero (fun k => (hL _).1)
        (h ▸ hlim) hflow' hinit' (hQ.comp hσψ.tendsto_atTop)
      exact ⟨c, hc, id, strictMono_id, hev⟩
    · exact hp'.exists_pos_mul_le_ricci_tip_of_pos h hlim hflow' hinit'
        (hQ.comp hσψ.tendsto_atTop)
  have hsmall : ∀ᶠ k in atTop, (1 : ℝ) / ((ψ (φ k) : ℕ) + 1) < c :=
    (hψ.comp hφ).tendsto_atTop.eventually
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc))
  obtain ⟨k, ⟨hk, hks⟩, hkf⟩ := ((hev.and hsmall).and (((hσψ.comp hφ).tendsto_atTop).eventually
    (hflow 1))).exists
  obtain ⟨v, hv⟩ := hbad (ψ (φ k))
  have h0 : 0 ≤ G (σ (ψ (φ k))) (L (σ (ψ (φ k)))) 0 v v := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact ((hkf.isMetricOn _).pos _ (Metric.mem_ball_self one_pos) v hv0).le
  linarith [hk v, mul_le_mul_of_nonneg_right hks.le h0]

end IsPinchedScaled

end Riemannian
