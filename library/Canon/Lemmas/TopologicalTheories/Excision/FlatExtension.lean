/-
Functions of the solutions of a total differential equation extend by zero.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Flat extensions

Let `σ` be a solution of the equation `dσ = Φ(σ)` on an open set `U`, for a smooth function `Φ`,
which stays in a compact set near each point of the boundary of `U`.  A smooth function `G` that
vanishes at the limits of `σ` there gives a smooth function: `G(σ)` on `U` and `0` off `U`.

## Main result

* `FarTopology.Excision.contDiffOn_indicator`
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace FarTopology.Excision

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous function which vanishes off an open set, with a derivative on the open set that
tends to `0` at a point of the complement, has the derivative `0` at this point. -/
theorem hasFDerivAt_zero_of_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}
    (hU : IsOpen U) {f : E → F} {f' : E → E →L[ℝ] F} {x : E} (hx : x ∉ U)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (h0 : ∀ y ∉ U, f y = 0)
    (hd : ∀ᶠ y in 𝓝[U] x, HasFDerivAt f (f' y) y) (hf' : Tendsto f' (𝓝[U] x) (𝓝 0)) :
    HasFDerivAt f (0 : E →L[ℝ] F) x := by
  refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun C hC => ?_)
  have h1 : ∀ᶠ y in 𝓝[U] x, ‖f' y‖ ≤ C := by
    filter_upwards [hf'.eventually (Metric.ball_mem_nhds 0 hC)] with y hy
    exact (mem_ball_zero_iff.1 hy).le
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.and (eventually_nhdsWithin_iff.1 (hd.and h1)))
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  simp only [h0 x hx, sub_zero, zero_apply]
  let γ (s : ℝ) : E := y + s • (x - y)
  have hγ : Continuous γ := by fun_prop
  have hγb {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ Metric.ball x r :=
    (convex_ball x r).add_smul_sub_mem hy (Metric.mem_ball_self hr) hs
  -- the first point of the segment off `U`
  have hS : IsCompact (Icc 0 1 ∩ γ ⁻¹' Uᶜ) :=
    isCompact_Icc.inter_right (hU.isClosed_compl.preimage hγ)
  obtain ⟨t, ⟨ht, htU⟩, hmin⟩ := hS.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hx⟩
  have h2 : ∀ s ∈ Ico 0 t, γ s ∈ U := fun s hs => by_contra fun h3 =>
    hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans ht.2⟩, h3⟩)
  have h3 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := f ∘ γ)
    (f' := fun s => f' (γ s) (x - y)) (C := C * ‖x - y‖) (a := 0) (b := t)
    (fun s hs => ((h _ (hγb ⟨hs.1, hs.2.trans ht.2⟩)).1.comp hγ.continuousAt).continuousWithinAt)
    (fun s hs => ?_) (fun s hs => ?_) t ⟨ht.1, le_rfl⟩
  · have h4 : ‖f y‖ ≤ C * ‖x - y‖ * (t - 0) := by simpa [h0 _ htU, γ] using h3
    rw [norm_sub_rev] at h4
    exact h4.trans (mul_le_of_le_one_right (by positivity) (by linarith [ht.2]))
  · have h4 : HasDerivAt γ (x - y) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (x - y)).const_add y
    exact (((h _ (hγb ⟨hs.1, hs.2.le.trans ht.2⟩)).2 (h2 s hs)).1.comp_hasDerivAt s
      h4).hasDerivWithinAt
  · exact ((f' (γ s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((h _ (hγb ⟨hs.1, hs.2.le.trans ht.2⟩)).2 (h2 s hs)).2 (norm_nonneg _))

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] {Ω Z : Set N} (hΩ : IsOpen Ω)
  {D U : Set E} (hD : IsOpen D) (hU : IsOpen U) {σ : E → N} {Φ : N → E →L[ℝ] N}
  (hK : ∀ z ∈ D \ U, ∃ K ⊆ Ω, IsCompact K ∧ ∀ᶠ y in 𝓝[U] z, σ y ∈ K)
  (hZ : ∀ z ∈ D \ U, ∀ n, MapClusterPt n (𝓝[U] z) σ → n ∈ Z)

omit [NormedSpace ℝ E] [NormedSpace ℝ N] in
include hK hZ in
/-- A function which vanishes at the limits of a map tends to `0` along the map. -/
theorem tendsto_zero_of_clusterPt {F : Type*} [NormedAddCommGroup F] {G : N → F}
    (hG : ContinuousOn G Ω) (h0 : ∀ n ∈ Ω ∩ Z, G n = 0) {z : E} (hz : z ∈ D \ U) :
    Tendsto (fun y => G (σ y)) (𝓝[U] z) (𝓝 0) := by
  obtain ⟨K, hKΩ, hKc, hKσ⟩ := hK z hz
  refine Metric.tendsto_nhds.2 fun ε hε => by_contra fun h => ?_
  have h1 : IsCompact (K ∩ {n | ε ≤ ‖G n‖}) := by
    have h2 := (hG.mono hKΩ).norm.preimage_isClosed_of_isClosed hKc.isClosed (isClosed_Ici (a := ε))
    exact hKc.of_isClosed_subset h2 inter_subset_left
  have h2 : ∃ᶠ y in 𝓝[U] z, σ y ∈ K ∩ {n | ε ≤ ‖G n‖} := by
    refine ((not_eventually.1 h).and_eventually hKσ).mono fun y hy => ⟨hy.2, ?_⟩
    simpa using hy.1
  obtain ⟨n, hn, hc⟩ := h1.exists_mapClusterPt_of_frequently h2
  have h3 := h0 n ⟨hKΩ hn.1, hZ z hz n hc⟩
  have h4 : ε ≤ ‖G n‖ := hn.2
  rw [h3, norm_zero] at h4
  linarith

include hΩ hD hU hK hZ in
/-- **Flat extension.**  A smooth function of a solution of a total differential equation on an open
set, which vanishes at the limits of the solution at the boundary, extends by `0` to a smooth
function. -/
theorem contDiffOn_indicator (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hσ : ∀ z ∈ U, σ z ∈ Ω ∧ HasFDerivAt σ (Φ (σ z)) z) (hZc : Ω ∩ Z ⊆ closure (interior Z))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : N → F} (hG : ContDiffOn ℝ ∞ G Ω) (h0 : ∀ n ∈ Ω ∩ Z, G n = 0) :
    ContDiffOn ℝ ∞ (U.indicator fun z => G (σ z)) D := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing F with
  | zero =>
    refine contDiffOn_zero.2 fun z hz => ContinuousAt.continuousWithinAt ?_
    by_cases hzU : z ∈ U
    · exact ((hG.continuousOn.continuousAt (hΩ.mem_nhds (hσ z hzU).1)).comp
        (hσ z hzU).2.continuousAt).congr (by
          filter_upwards [hU.mem_nhds hzU] with y hy using (indicator_of_mem hy _).symm)
    · rw [ContinuousAt, indicator_of_notMem hzU, ← nhdsWithin_univ z, ← union_compl_self U,
        nhdsWithin_union, tendsto_sup]
      refine ⟨(tendsto_zero_of_clusterPt hK hZ hG.continuousOn h0 ⟨hz, hzU⟩).congr' ?_,
        tendsto_const_nhds.congr' ?_⟩ <;> filter_upwards [self_mem_nhdsWithin] with y hy
      · exact (indicator_of_mem hy fun z => G (σ z)).symm
      · exact (indicator_of_notMem hy fun z => G (σ z)).symm
  | succ n ih =>
    have hc : ContinuousOn (U.indicator fun z => G (σ z)) D := (ih hG h0).continuousOn
    let G' (m : N) : E →L[ℝ] F := (fderiv ℝ G m).comp (Φ m)
    have hG' : ContDiffOn ℝ ∞ G' Ω := (hG.fderiv_of_isOpen hΩ (m := ∞) le_rfl).clm_comp hΦ
    have h0' : ∀ m ∈ Ω ∩ Z, G' m = 0 := fun m hm => by
      have h1 : fderiv ℝ G m = 0 := by_contra fun h1 => by
        obtain ⟨k, hk, hkZ⟩ := mem_closure_iff_nhds.1 (hZc hm) _ (inter_mem (hΩ.mem_nhds hm.1)
          (((hG.fderiv_of_isOpen hΩ (m := ∞) le_rfl).continuousOn.continuousAt
            (hΩ.mem_nhds hm.1)).eventually_ne h1))
        refine hk.2 ?_
        have h2 : G =ᶠ[𝓝 k] fun _ => 0 := by
          filter_upwards [hΩ.mem_nhds hk.1, isOpen_interior.mem_nhds hkZ] with y hy hy'
          exact h0 y ⟨hy, interior_subset hy'⟩
        rw [h2.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
      simp only [G', h1, ContinuousLinearMap.zero_comp]
    have hd : ∀ z ∈ U, HasFDerivAt (U.indicator fun z => G (σ z)) (G' (σ z)) z := fun z hz =>
      (((hG.contDiffAt (hΩ.mem_nhds (hσ z hz).1)).differentiableAt (by simp)).hasFDerivAt.comp z
        (hσ z hz).2).congr_of_eventuallyEq (by
          filter_upwards [hU.mem_nhds hz] with y hy using indicator_of_mem hy _)
    have hd' : ∀ z ∈ D, HasFDerivAt (U.indicator fun z => G (σ z))
        (U.indicator (fun z => G' (σ z)) z) z := fun z hz => by
      by_cases hzU : z ∈ U
      · rw [indicator_of_mem hzU]
        exact hd z hzU
      · rw [indicator_of_notMem hzU]
        exact hasFDerivAt_zero_of_tendsto hU hzU (by
            filter_upwards [hD.mem_nhds hz] with y hy using hc.continuousAt (hD.mem_nhds hy))
          (fun y hy => indicator_of_notMem hy _) (eventually_nhdsWithin_of_forall hd)
          (tendsto_zero_of_clusterPt hK hZ hG'.continuousOn h0' ⟨hz, hzU⟩)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hD]
    exact ⟨fun z hz => (hd' z hz).differentiableAt.differentiableWithinAt, by simp,
      (ih hG' h0').congr fun z hz => (hd' z hz).fderiv⟩

end FarTopology.Excision
