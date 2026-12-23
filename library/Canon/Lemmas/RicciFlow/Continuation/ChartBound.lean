/-
A Ricci flow with bounded derivatives of the curvature stays bounded in every chart.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBounds
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Canon.Lemmas.Riemannian.Surgery.Compactness.FlowBound
import Canon.Lemmas.Riemannian.Tensor.RicciDeriv
import Canon.Lemmas.RicciFlow.Setting

/-!
# Bounds in charts from bounds of the covariant derivatives of the curvature

If on `[0, T)`, `T` finite, all `|∇ᵏ Rm|` of a Ricci flow are bounded, then the metrics at the
times in `[T/2, T)` form a bounded family: in each chart they are uniformly positive on compact
sets and all their coordinate derivatives are bounded there.

* `Riemannian.Coord.IsFlowOn.exists_bounds_of_derivSq_le`: the bounds in coordinates, from the
  uniform bounds on a closed interval applied to the translates of the flow in time.
* `Riemannian.IsRicciFlowOn.isBoundedFamily_image`: the bounded family.
-/

open scoped Manifold ContDiff Topology
open Bundle Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {U : Set (Space n)} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {T : ℝ}

/-- A flow with the time moved by `d`. -/
theorem IsFlowOn.comp_add {I : Set ℝ} (hG : IsFlowOn G I U) {d : ℝ} {J : Set ℝ}
    (hJ : ∀ r ∈ J, r + d ∈ I) : IsFlowOn (fun r => G (r + d)) J U where
  isMetricOn r := hG.isMetricOn (r + d)
  contDiffOn := hG.contDiffOn.comp (f := fun p : ℝ × Space n => (p.1 + d, p.2))
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
    fun p hp => ⟨hJ p.1 hp.1, hp.2⟩
  hasDerivWithinAt r hr y hy i j := by
    simpa [Function.comp_def] using (hG.hasDerivWithinAt (r + d) (hJ r hr) y hy i j).scomp r
      ((hasDerivAt_id r).add_const d).hasDerivWithinAt hJ

/-- Bounds of all derivatives and positivity in coordinates, up to the final time of a flow with
bounded derivatives of the curvature. -/
theorem IsFlowOn.exists_bounds_of_derivSq_le (hG : IsFlowOn G (Ico 0 T) U) (hT : 0 < T)
    {K : Set (Space n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hD : ∀ k, ∃ C, ∀ t ∈ Ico 0 T, ∀ y ∈ K, derivSq (G t) k y ≤ C) :
    (∀ k : ℕ, ∃ B, ∀ t ∈ Ico (T / 2) T, ∀ y ∈ K, ‖iteratedFDeriv ℝ k (G t) y‖ ≤ B) ∧
      ∃ ε > 0, ∀ t ∈ Ico (T / 2) T, ∀ y ∈ K, ∀ v, ε * ‖v‖ ^ 2 ≤ G t y v v := by
  have hI' : (Ico (0 : ℝ) T).Nontrivial :=
    ⟨0, ⟨le_rfl, hT⟩, T / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  have hRic : ∀ k, ∃ C, ∀ t ∈ Ico 0 T, ∀ y ∈ K,
      compSq (G t) (covIter (G t) k (ricComp (G t))) y ≤ C := fun k => by
    obtain ⟨c, hc, hb⟩ := exists_compSq_covIter_ricComp_le n k
    obtain ⟨C, hC⟩ := hD k
    exact ⟨c * C, fun t ht y hy => (hb G _ U hG ordConnected_Ico hI' t ht y (hKU hy)).trans
      (mul_le_mul_of_nonneg_left (hC t ht y hy) hc)⟩
  -- translates by `d ∈ [0, T/2)` of the flow on `[T/4, T/2]`
  have hJ : ∀ d ∈ Ico (0 : ℝ) (T / 2), ∀ r ∈ Icc (T / 4) (T / 2), r + d ∈ Ico 0 T :=
    fun d hd r hr => ⟨by linarith [hd.1, hr.1], by linarith [hd.2, hr.2]⟩
  have hlo : ∃ c : ℝ, 0 < c ∧ ∀ d : Ico (0 : ℝ) (T / 2), ∀ y ∈ K, ∀ v,
      c * ‖v‖ ^ 2 ≤ G (T / 4 + d) y v v := by
    obtain ⟨c, hc, hcK⟩ := exists_bounds_of_isMetricOn (hG.isMetricOn 0) hK hKU
    obtain ⟨C, hC⟩ := hRic 0
    refine ⟨c / Real.exp (2 * √C * T), by positivity, fun d y hy v => ?_⟩
    have hd : T / 4 + d ∈ Ico 0 T :=
      hJ d d.2 _ (left_mem_Icc.2 (by linarith))
    have h := hG.apply_le_exp_mul (fun r hr => ⟨hr.1, hr.2.trans_lt hd.2⟩) (hKU hy)
      (fun r hr => hC r ⟨hr.1, hr.2.trans_lt hd.2⟩ y hy) (right_mem_Icc.2 hd.1)
      (left_mem_Icc.2 hd.1) v
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _), mul_comm (G _ y v v)]
    refine ((hcK y hy v).1.trans h).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity))) ?_)
    · linarith [hd.2]
    · linarith [hd.1]
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((hG.isMetricOn _).pos y (hKU hy) v hv).le
  have hb : ∀ l, ∃ C, ∀ d : Ico (0 : ℝ) (T / 2), ∀ y ∈ K,
      ‖iteratedFDeriv ℝ l (G (T / 4 + d)) y‖ ≤ C := fun l => by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := T / 4) (b := 3 * T / 4)).prod hK).exists_bound_of_continuousOn
      ((SmoothLimit.contDiffOn_iteratedFDeriv_slice (uniqueDiffOn_Ico 0 T)
        (hG.isMetricOn 0).isOpen hG.contDiffOn l).continuousOn.mono (prod_mono (fun r hr =>
          ⟨by linarith [hr.1], by linarith [hr.2]⟩) hKU))
    exact ⟨C, fun d y hy => hC (T / 4 + d, y)
      ⟨⟨by linarith [d.2.1], by linarith [d.2.2]⟩, hy⟩⟩
  obtain ⟨⟨c, hc, hpos⟩, hder⟩ := IsFlowOn.exists_bound_uniform
    (G := fun (d : Ico (0 : ℝ) (T / 2)) r => G (r + d)) (I := fun _ => Icc (T / 4) (T / 2))
    (b := T / 4) (T := fun _ => T / 2) (t₀ := T / 4)
    (fun d => hG.comp_add (hJ d d.2)) (fun _ => ordConnected_Icc) (fun _ => by linarith)
    (fun _ => le_rfl) (fun _ => subset_rfl) hKU (fun _ => left_mem_Icc.2 (by linarith)) hlo hb
    fun m => (hRic m).imp fun C hC d r hr => hC _ (hJ d d.2 r hr)
  have hmem : ∀ t ∈ Ico (T / 2) T, t - T / 2 ∈ Ico 0 (T / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr : T / 2 ∈ Icc (T / 4) (T / 2) := right_mem_Icc.2 (by linarith)
  refine ⟨fun k => ?_, c, hc, fun t ht y hy v => ?_⟩
  · obtain ⟨C, hC⟩ := hder k
    exact ⟨C, fun t ht y hy => by
      simpa using (hC ⟨_, hmem t ht⟩ y hy).1 (T / 2) hr⟩
  · simpa using hpos ⟨_, hmem t ht⟩ (T / 2) hr y hy v

end Coord

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T : ℝ}

/-- If all `|∇ᵏ Rm|` of a Ricci flow on `[0, T)` are bounded, then its metrics at the times in
`[T/2, T)` form a bounded family. -/
theorem IsRicciFlowOn.isBoundedFamily_image (hg : IsRicciFlowOn g (Ico 0 T)) (hT : 0 < T)
    (hD : ∀ k, ∃ C, ∀ t ∈ Ico 0 T, ∀ x, Global.derivSq (g t) k x ≤ C) :
    IsBoundedFamily (g '' Ico (T / 2) T) := by
  have key : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ K, IsCompact K → K ⊆ e.target →
      (∀ k : ℕ, ∃ B, ∀ t ∈ Ico (T / 2) T, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ k (chartMetric (g t).inner e) y‖ ≤ B) ∧
      ∃ ε > 0, ∀ t ∈ Ico (T / 2) T, ∀ y ∈ K, ∀ v, ε * ‖v‖ ^ 2 ≤ chartMetric (g t).inner e y v v := by
    intro e he K hK hKe
    refine (hg.isFlowOn_chart he).exists_bounds_of_derivSq_le hT hK hKe fun k => ?_
    obtain ⟨C, hC⟩ := hD k
    refine ⟨C, fun t ht y hy => ?_⟩
    have h := hC t ht (e.symm y)
    rwa [Global.derivSq_eq (g t) he (e.map_target (hKe hy)) k, e.right_inv (hKe hy)] at h
  constructor
  · intro e he K hK hKe k
    obtain ⟨B, hB⟩ := (key e he K hK hKe).1 k
    exact ⟨B, forall_mem_image.2 fun t ht y hy => hB t ht y hy⟩
  · intro e he K hK hKe
    obtain ⟨ε, hε, h⟩ := (key e he K hK hKe).2
    exact ⟨ε, hε, forall_mem_image.2 fun t ht y hy v => h t ht y hy v⟩

end Riemannian
