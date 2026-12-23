/-
Every field without zeros lifts to spinors over the lower side, with given values at the bottom.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorDirection
import Canon.Lemmas.Sutured.DiagramOfField.BackwardImage
import Canon.Lemmas.Sutured.DiagramOfField.Reach
import Canon.Lemmas.Sutured.GeneratorSpinc.BottomLift
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Spinors over the lower side

The points of the lower side of a height flow which never leave it forwards are on the boundary,
or are the saddles and their finitely many incoming orbits at every lower level.  So the
directions of a smooth map to `ℝ × ℂ` without zeros miss one direction there, near the south; off that direction spinors are given by a formula, and the flow carries the lower side
into a neighbourhood of those points, keeping the boundary.

## Main results

* `Sutured.IsHeightFlow.eq_saddle_or_mem_descending`: the points that stay below.
* `Sutured.IsHeightFlow.exists_lift_eq_project_bottom`: lifts over the lower side equal to the
  projection of `(1, 0)` on its part of the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  {ι : Type*} [Finite ι] {a : ι → M}

namespace IsHeightFlow

variable (h : IsHeightFlow v g Θ)
  (hsad : ∀ i, v (a i) = 0 ∧ g (a i) < 0 ∧ ∃ k Φ, IsSaddleChart v (a i) k Φ)
  (hz : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → q ∈ range a)

include h

omit [CompactSpace M] [T2Space M] in
/-- The flow keeps the boundary. -/
theorem mem_boundary_flow {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) (t : ℝ) :
    Θ t q ∈ (𝓡∂ 3).boundary M := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff] at hq ⊢
  exact fun hi => hq ((h.mem_interior_iff t q).1 hi)

include hsad hz

omit hsad in
/-- An interior point which stays below the middle level forwards is a saddle or is carried to a
point of one of countably many levels whose orbit tends to a saddle. -/
theorem eq_saddle_or_mem_descending {q : M} (hqi : q ∈ (𝓡∂ 3).interior M)
    (hstay : ∀ k : ℕ, g (Θ k q) ≤ 0) :
    q ∈ range a ∨ ∃ (i : ι) (m : ℕ) (t : ℝ) (x : M), (v x ≠ 0 ∧ g x = g (a i) - 1 / (m + 1) ∧
      Tendsto (fun t => Θ t x) atTop (𝓝 (a i))) ∧ q = Θ t x := by
  have hgc := h.contMDiff_height.continuous
  have hq1 : -1 < g q := (abs_lt.1 (h.abs_lt_one q hqi)).1
  have hqg : g q ≤ 0 := by simpa [h.map_zero] using hstay 0
  by_cases hq0 : v q = 0
  · exact Or.inl (hz q hq0 hq1 hqg)
  have hlt : ∀ t, g (Θ t q) < 0 := fun t => by
    obtain ⟨k, hk⟩ := exists_nat_gt t
    exact (h.strictMono_height hq0 hk).trans_le (hstay k)
  rcases h.neg.exists_time_or_tendsto_atBot (c := 0) (q := q) (neg_ne_zero.2 hq0)
    (neg_nonneg.2 hqg) ((finite_range a).subset fun x hx => hz x (neg_eq_zero.1 hx.1)
      (by linarith [hx.2.2]) (by linarith [hx.2.1])) with ⟨t, ht⟩ | ⟨x, hx0, hxg, hxt⟩
  · exact absurd (neg_eq_zero.1 ht) (hlt (-t)).ne
  · obtain ⟨i, rfl⟩ := hz x (neg_eq_zero.1 hx0) (by linarith [hxg.2]) (by linarith [hxg.1])
    have hto : Tendsto (fun t => Θ t q) atTop (𝓝 (a i)) := by
      simpa [comp_def] using hxt.comp tendsto_neg_atTop_atBot
    have hqa : g q < g (a i) := by
      have h1 : g (Θ 0 q) < g (Θ 1 q) := h.strictMono_height hq0 one_pos
      rw [h.map_zero] at h1
      exact h1.trans_le ((h.monotone_height q).ge_of_tendsto ((hgc.tendsto (a i)).comp hto) 1)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hqa)
    set c := g (a i) - 1 / ((m : ℝ) + 1)
    have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨T, hT0, hT⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (((hgc.tendsto (a i)).comp hto).eventually
        (lt_mem_nhds (show c < g (a i) by simp only [c]; linarith)))).exists
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT0
      (hgc.comp (h.continuous_orbit q)).continuousOn
      (show c ∈ Icc (g (Θ 0 q)) (g (Θ T q)) from
        ⟨by rw [h.map_zero]; simp only [c]; linarith, hT.le⟩)
    refine Or.inr ⟨i, m, -t, Θ t q, ⟨h.field_flow_ne_zero hq0 t, ht, ?_⟩, (h.flow_neg_flow t q).symm⟩
    have h1 := hto.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
    simpa [comp_def, h.map_add] using h1

/-- **Lifts over the lower side.**  A field without zeros which has non-negative first coordinate
on the boundary points of the lower side has a lift there equal to the projection of `(1, 0)` at
those points. -/
theorem exists_lift_eq_project_bottom {n : M → ℝ × ℂ} (hn : ContinuousOn n {q | g q ≤ 0})
    (h0 : ∀ q, g q ≤ 0 → n q ≠ 0)
    (hpos : ∀ q ∈ (𝓡∂ 3).boundary M, g q ≤ 0 → 0 ≤ (n q).1) :
    ∃ s : M → ℂ × ℂ, ContinuousOn s {q | g q ≤ 0} ∧
      (∀ q, g q ≤ 0 → IsSpinor (n q) (s q) ∧ s q ≠ 0) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, g q ≤ 0 → s q = project (n q) (1, 0) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hgc := h.contMDiff_height.continuous
  set K := {q | g q ≤ 0}
  set B := (𝓡∂ 3).boundary M ∩ K
  have hKc : IsClosed K := isClosed_le hgc continuous_const
  have hK : IsCompact K := hKc.isCompact
  have hBc : IsClosed B := (Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)).inter hKc
  have hdown : ∀ q ∈ K, ∀ t : ℝ, t ≤ 0 → Θ t q ∈ K := fun q hq t ht => by
    have h1 := h.monotone_height q ht
    simp only [h.map_zero] at h1
    exact h1.trans hq
  have hdownB : ∀ q ∈ B, ∀ t : ℝ, t ≤ 0 → Θ t q ∈ B := fun q hq t ht =>
    ⟨h.mem_boundary_flow hq.1 t, hdown q hq.2 t ht⟩
  -- a smooth map near the field
  obtain ⟨N, hN⟩ := ContinuousMap.exists_restrict_eq hKc
    ⟨K.domRestrict n, continuousOn_iff_continuous_domRestrict.1 hn⟩
  have hNn : ∀ q ∈ K, N q = n q := fun q hq => congrArg (fun F => F ⟨q, hq⟩) hN
  obtain ⟨ε₁, hε₁, hε₁n⟩ :=
    hK.exists_forall_le' hn.norm fun q hq => norm_pos_iff.2 (h0 q hq)
  obtain ⟨m, hm, -⟩ := Continuous.exists_contMDiff_approx (𝓡∂ 3) ⊤ N.continuous
    (continuous_const (y := ε₁ / 3)) fun _ => by positivity
  have hclose : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q, ‖((1 - τ) • N q + τ • m q) - N q‖ < ε₁ / 3 :=
    fun τ hτ q => by
      have h1 : ((1 - τ) • N q + τ • m q) - N q = τ • (m q - N q) := by module
      rw [h1, norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt
        ((dist_eq_norm _ _).symm.trans_lt (hm q))
  have hseg0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, (1 - τ) • N q + τ • m q ≠ 0 := fun τ hτ q hq e => by
    have h1 := hclose τ hτ q
    rw [e, zero_sub, norm_neg, hNn q hq] at h1
    linarith [hε₁n q hq]
  have hcone : ∀ x e : ℝ × ℂ, 0 ≤ x.1 → ε₁ ≤ ‖x‖ → ‖e - x‖ < ε₁ / 3 → -e.1 < ‖e.2‖ := by
    intro x e hx hxn he
    have h1 := (norm_fst_le _).trans_lt he
    have h2 : ‖e.2 - x.2‖ < ε₁ / 3 := (norm_snd_le (e - x)).trans_lt he
    rw [norm_sub_rev] at h2
    have h3 := (norm_sub_norm_le x.2 e.2).trans_lt h2
    rw [Prod.fst_sub, Real.norm_eq_abs, abs_lt] at h1
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hx, le_max_iff] at hxn
    rcases hxn with h4 | h4 <;> linarith [norm_nonneg e.2, h1.1]
  have hsegB : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ B, -((1 - τ) • N q + τ • m q).1 <
      ‖((1 - τ) • N q + τ • m q).2‖ := fun τ hτ q hq => by
    have h1 := hclose τ hτ q
    rw [hNn q hq.2] at h1 ⊢
    exact hcone _ _ (hpos q hq.1 hq.2) (hε₁n q hq.2) h1
  have hm0 : ∀ q ∈ K, m q ≠ 0 := fun q hq e =>
    hseg0 1 (right_mem_Icc.2 zero_le_one) q hq (by simp [e])
  have hmB : ∀ q ∈ B, -(m q).1 < ‖(m q).2‖ := fun q hq => by
    simpa using hsegB 1 (right_mem_Icc.2 zero_le_one) q hq
  have hmc : Continuous m := m.contMDiff.continuous
  -- a missed direction near the south
  choose k Φ hΦ using fun i => (hsad i).2.2
  set P : Set M := range a ∪ ⋃ j : ι × ℕ, {q | v q ≠ 0 ∧ g q = g (a j.1) - 1 / ((j.2 : ℝ) + 1) ∧
    Tendsto (fun t => Θ t q) atTop (𝓝 (a j.1))}
  have hPc : P.Countable := (finite_range a).countable.union <| countable_iUnion fun j =>
    ((hΦ j.1).finite_descending_level h (hsad j.1).1 _).1.countable
  have hPi : ∀ x ∈ P, x ∈ (𝓡∂ 3).interior M := by
    rintro x (⟨i, rfl⟩ | hx)
    · exact (hΦ i).subset_interior (hΦ i).mem
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact ((hΦ j.1).finite_descending_level h (hsad j.1).1 (g x)).2 x hj.2.2
  set S : Set (ℝ × ℂ) := ⋃ x ∈ P, range fun p : ℝ × ℝ => p.1 • m (Θ p.2 x)
  have hS : dimH S ≤ 2 := by
    rw [dimH_bUnion hPc]
    refine iSup₂_le fun x hx => ?_
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun t => Θ t x := fun t =>
      (h.contMDiffAt_flow (hPi x hx)).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
    have h2 : ContDiff ℝ ∞ fun t => m (Θ t x) :=
      contMDiff_iff_contDiff.1 (m.contMDiff.comp h1)
    exact ((contDiff_fst.smul (h2.comp contDiff_snd)).of_le (by simp)).dimH_range_le.trans
      (by simp)
  obtain ⟨u, hun, huS⟩ : ∃ u : ℝ × ℂ, 3 * ‖u.2‖ < -u.1 ∧ u ∉ S := by
    have hd : Dense Sᶜ := by
      refine dense_compl_of_dimH_lt_finrank (hS.trans_lt ?_)
      simp [Module.finrank_prod, Complex.finrank_real_complex]
      norm_num
    obtain ⟨u, hu, huS⟩ := hd.inter_open_nonempty {v : ℝ × ℂ | 3 * ‖v.2‖ < -v.1}
      (isOpen_lt (by fun_prop) (by fun_prop)) ⟨(-1, 0), by norm_num⟩
    exact ⟨u, hu, huS⟩
  have hu0 : u ≠ 0 := fun e => by simp [e] at hun
  have hw : 3 * ‖(-u).2‖ < (-u).1 := by simpa using hun
  have hw' : -(-u).1 < ‖(-u).2‖ := by linarith [norm_nonneg (-u).2]
  set σ := project (-u) (1, 0)
  -- the lower side goes down to where the direction is missed
  have hzero : ∀ q ∈ K, project (m q) σ = 0 → ∃ c : ℝ, 0 < c ∧ m q = c • u := fun q hq e =>
    exists_pos_smul_of_project_eq_zero hu0 (hm0 q hq) (isSpinor_project _ _)
      (project_north_ne_zero hw') e
  have hWB : ∀ q ∈ B, project (m q) σ ≠ 0 := fun q hq e => by
    obtain ⟨c, hc, hcu⟩ := hzero q hq.2 e
    have h1 := hmB q hq
    rw [hcu, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc.le, smul_eq_mul]
      at h1
    nlinarith [mul_lt_mul_of_pos_left hun hc, mul_nonneg hc.le (norm_nonneg u.2)]
  have hWcore : ∀ q ∈ K, (∀ j : ℕ, g (Θ j q) ≤ 0) → project (m q) σ ≠ 0 := by
    intro q hq hstay e
    by_cases hqi : q ∈ (𝓡∂ 3).interior M
    swap
    · exact hWB q ⟨by rwa [← ModelWithCorners.compl_interior], hq⟩ e
    obtain ⟨c, hc, hcu⟩ := hzero q hq e
    have hu : u = c⁻¹ • m q := by rw [hcu, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rcases h.eq_saddle_or_mem_descending hz hqi hstay with hqa | ⟨i, j, t, x, hx, hqx⟩
    · exact huS (mem_biUnion (Or.inl hqa) ⟨(c⁻¹, 0), by simp [h.map_zero, hu]⟩)
    · exact huS (mem_biUnion (Or.inr (mem_iUnion.2 ⟨(i, j), hx⟩)) ⟨(c⁻¹, t), by
        simp [hu, hqx]⟩)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Θ (-j) '' K ⊆ {q | project (m q) σ ≠ 0} :=
    h.exists_image_neg_subset hK hdown fun q hq hstay =>
      (isOpen_ne_fun ((continuous_project σ).comp hmc) continuous_const).mem_nhds
        (hWcore q hq hstay)
  -- back along the flow and the segment
  obtain ⟨L, hL, hLe⟩ := exists_log_project hw
  set α : ℝ → ℝ := fun t => min (2 * t) 1
  set β : ℝ → ℝ := fun t => max (2 * t - 1) 0
  set f : ℝ × M → ℝ × ℂ := fun p =>
    (1 - α p.1) • N p.2 + α p.1 • m (Θ (-(β p.1 * j)) p.2)
  have hfc : Continuous f := by
    have h1 : Continuous fun p : ℝ × M => Θ (-(β p.1 * j)) p.2 :=
      h.continuous_flow.comp (f := fun p : ℝ × M => (-(β p.1 * j), p.2)) (by fun_prop)
    have hα : Continuous fun p : ℝ × M => α p.1 := by simp only [α]; fun_prop
    exact ((continuous_const.sub hα).smul (N.continuous.comp continuous_snd)).add
      (hα.smul (hmc.comp h1))
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q,
      (∃ τ ∈ Icc (0 : ℝ) 1, f (t, q) = (1 - τ) • N q + τ • m q) ∨
        ∃ s ≤ (0 : ℝ), f (t, q) = m (Θ s q) := fun t ht q => by
    rcases le_total (2 * t) 1 with h2 | h2
    · refine Or.inl ⟨2 * t, ⟨by linarith [ht.1], h2⟩, ?_⟩
      simp [f, α, β, min_eq_left h2, max_eq_right (sub_nonpos.2 h2), h.map_zero]
    · refine Or.inr ⟨-(β t * j), neg_nonpos.2 (mul_nonneg (le_max_right _ _) j.cast_nonneg), ?_⟩
      simp [f, α, min_eq_right h2]
  have hf1 : ∀ q, f (1, q) = m (Θ (-(j : ℝ)) q) := fun q => by norm_num [f, α, β]
  obtain ⟨s, hs, hsp, hsB⟩ := exists_lift_eq_project hK hBc inter_subset_right hfc.continuousOn
    (fun p hp => by
      rcases hf p.1 hp.1 p.2 with ⟨τ, hτ, e⟩ | ⟨t, ht, e⟩ <;> rw [show f p = _ from e]
      exacts [hseg0 τ hτ _ hp.2, hm0 _ (hdown _ hp.2 t ht)])
    (fun p hp => by
      rcases hf p.1 hp.1 p.2 with ⟨τ, hτ, e⟩ | ⟨t, ht, e⟩ <;> rw [show f p = _ from e]
      exacts [hsegB τ hτ _ hp.2, hmB _ (hdownB _ hp.2 t ht)])
    (s₁ := fun q => project (f (1, q)) σ)
    ((continuous_project σ).comp (hfc.comp (Continuous.prodMk_right 1))).continuousOn
    (fun q hq => ⟨isSpinor_project _ _, by rw [hf1]; exact hj ⟨q, hq, rfl⟩⟩)
    (l := fun q => L (f (1, q)))
    (hL.comp (hfc.comp (Continuous.prodMk_right 1)).continuousOn fun q hq => by
      rw [mem_ofPred_eq, hf1]; exact hmB _ (hdownB q hq _ (by simp)))
    fun q hq => hLe _ (by rw [hf1]; exact hmB _ (hdownB q hq _ (by simp)))
  have hf0 : ∀ q ∈ K, f (0, q) = n q := fun q hq => by simp [f, α, β, hNn q hq]
  exact ⟨s, hs, fun q hq => hf0 q hq ▸ hsp q hq, fun q hq hqg => hf0 q hqg ▸ hsB q ⟨hq, hqg⟩⟩

end IsHeightFlow

end Sutured
