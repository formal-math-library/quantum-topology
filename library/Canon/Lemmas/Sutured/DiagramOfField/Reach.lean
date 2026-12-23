/-
The regions left by the ascending circles of a height flow reach the boundary.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Sutured.DiagramOfField.Circle
import Canon.Lemmas.Sutured.DiagramOfField.LevelSurface
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Regions of the middle level

Cut the middle level of a height flow along the circles of the points that come from the saddles
below it.  A region that did not reach the boundary would be carried down to a component of a
lower level inside the manifold, and that component further down to a part of the bottom which is
open and closed in the boundary.  So when every boundary component with a bottom point has a
point of intermediate height, every region reaches the boundary.

## Main results

* `Sutured.IsSaddleChart.finite_descending_level`: two orbits tend to a saddle.
* `Sutured.IsHeightFlow.closure_component_inter_boundary_nonempty`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Every neighbourhood of a point contains one whose interior points form a preconnected
set. -/
theorem exists_nhds_isPreconnected_interior_subset (p : M) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, V ⊆ N ∧ IsPreconnected (V ∩ (𝓡∂ 3).interior M) := by
  set φ := extChartAt (𝓡∂ 3) p
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) p)
    (nhdsWithin_le_nhds ((continuousAt_extChartAt_symm p).preimage_mem_nhds
      (by rwa [extChartAt_to_inv]))))
  set O := Metric.ball (φ p) ε ∩ interior (range (𝓡∂ 3))
  have hO : O ⊆ φ.target := fun z hz => (hb ⟨hz.1, interior_subset hz.2⟩).1
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) ε, Filter.inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), ?_, ?_⟩
  · rintro q ⟨hq, hqb⟩
    have h1 : φ.symm (φ q) ∈ N := (hb ⟨hqb, mem_range_self _⟩).2
    rwa [φ.left_inv hq] at h1
  · have hint : ∀ q ∈ φ.source, q ∈ (𝓡∂ 3).interior M ↔ φ q ∈ interior (range (𝓡∂ 3)) :=
      fun q hq => Brouwer.isInteriorPoint_iff_of_mem_source (𝓡∂ 3)
        (chartAt (EuclideanHalfSpace 3) p) (by rwa [← extChartAt_source (𝓡∂ 3)])
    have he : φ.source ∩ φ ⁻¹' Metric.ball (φ p) ε ∩ (𝓡∂ 3).interior M = φ.symm '' O := by
      ext q
      constructor
      · rintro ⟨⟨hq, hqb⟩, hqi⟩
        exact ⟨φ q, ⟨hqb, (hint q hq).1 hqi⟩, φ.left_inv hq⟩
      · rintro ⟨z, hz, rfl⟩
        have hs := φ.map_target (hO hz)
        have hr : φ (φ.symm z) = z := φ.right_inv (hO hz)
        exact ⟨⟨hs, by rw [mem_preimage, hr]; exact hz.1⟩, (hint _ hs).2 (by rw [hr]; exact hz.2)⟩
    rw [he]
    exact ((convex_ball _ _).inter (𝓡∂ 3).convex_range.interior).isPreconnected.image _
      ((continuousOn_extChartAt_symm p).mono hO)

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
/-- The points of one level whose orbits tend to a saddle are finitely many, and interior. -/
theorem IsSaddleChart.finite_descending_level {p : M} {k : Fin 3}
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hΦ : IsSaddleChart v p k Φ)
    (h : IsHeightFlow v g Θ) (hp : v p = 0) (c : ℝ) :
    {q | v q ≠ 0 ∧ g q = c ∧ Tendsto (fun t => Θ t q) atTop (𝓝 p)}.Finite ∧
      ∀ q, Tendsto (fun t => Θ t q) atTop (𝓝 p) → q ∈ (𝓡∂ 3).interior M := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Φ.open_target 0 hΦ.zero_mem_target
  set r := ε / 2
  have hr : 0 < r := half_pos hε
  have htgt : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ r → x ∈ Φ.target := fun x hx =>
    hball (mem_ball_zero_iff.2 (hx.trans_lt (half_lt_self hε)))
  refine ⟨?_, fun q hq => ?_⟩
  swap
  · obtain ⟨t, ht⟩ := (hq.eventually (Φ.open_source.mem_nhds hΦ.mem)).exists
    exact (h.mem_interior_iff t q).1 (hΦ.subset_interior ht)
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k r
  refine ((toFinite ({Φ.symm e, Φ.symm (-e)} : Set M)).image
    fun x => Θ (levelTime g Θ c x) x).subset ?_
  rintro q ⟨hq0, hqc, hqt⟩
  have hev : ∀ᶠ t in atTop, Θ t q ∈ Φ.source ∧ ‖Φ (Θ t q)‖ < r :=
    (hqt.eventually (Φ.open_source.mem_nhds hΦ.mem)).and
      ((hΦ.apply_eq_zero ▸ (Φ.continuousAt hΦ.mem).tendsto.comp hqt :
        Tendsto (fun t => Φ (Θ t q)) atTop (𝓝 0)).norm.eventually
          (eventually_lt_nhds (by simpa using hr)))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  set x := Φ (Θ T q)
  -- the orbit arrives along the contracting axis
  have hax : ∀ i, i ≠ k → x i = 0 := by
    intro i hi
    refine abs_nonpos_iff.1 (le_of_tendsto_of_tendsto (b := atTop) tendsto_const_nhds
      (show Tendsto (fun b : ℝ => Real.exp (T - b) * r) atTop (𝓝 0) by
        simpa [sub_eq_add_neg] using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_atTop_add_const_right atTop (-T) tendsto_id))).mul_const r)) ?_)
    filter_upwards [eventually_ge_atTop T] with b hb
    have h1 := hΦ.apply_flow h hb fun u hu => (hT u hu.1).1
    have h2 : |Φ (Θ b q) i| ≤ r := ((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le _ _)).trans (hT b hb).2.le
    rw [h1, saddleFlow_apply, saddleSign, if_neg hi, one_mul, abs_mul, Real.abs_exp] at h2
    rw [show T - b = -(b - T) by ring, Real.exp_neg, ← div_eq_inv_mul,
      le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h2
  have hxT : x ≠ 0 := fun h0 => by
    have h1 := Φ.left_inv (hT T le_rfl).1
    rw [show Φ (Θ T q) = 0 from h0, hΦ.symm_zero] at h1
    exact h.field_flow_ne_zero hq0 T (h1 ▸ hp)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hxT
  have hxr : ‖x‖ < r := (hT T le_rfl).2
  set δ := Real.log (‖x‖ / r)
  have he : Real.exp (-δ) = r / ‖x‖ := by
    rw [Real.exp_neg, Real.exp_log (div_pos hx0 hr), inv_div]
  have hδ : δ ≤ 0 := Real.log_nonpos (div_pos hx0 hr).le ((div_le_one hr).2 hxr.le)
  have hflow : Θ (δ + T) q = Φ.symm (Real.exp (-δ) • x) := by
    rw [h.map_add, ← saddleFlow_eq_smul_of_axis hax]
    conv_lhs => rw [← Φ.left_inv (hT T le_rfl).1]
    refine hΦ.flow_symm h fun s hs => htgt _ ?_
    rw [uIcc_of_ge hδ] at hs
    rw [saddleFlow_eq_smul_of_axis hax, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    calc Real.exp (-s) * ‖x‖ ≤ Real.exp (-δ) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hs.1)) hx0.le
      _ = r := by rw [he, div_mul_cancel₀ _ hx0.ne']
  have hxk : ‖x‖ = |x k| := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single k (fun i _ hi => by simp [hax i hi])
      (by simp)]
    simp [Real.sqrt_sq_eq_abs]
  have hmem : Θ (δ + T) q ∈ ({Φ.symm e, Φ.symm (-e)} : Set M) := by
    rw [hflow, he]
    rcases abs_choice (x k) with h1 | h1
    · refine Or.inl (congrArg Φ.symm (PiLp.ext fun i => ?_))
      rcases eq_or_ne i k with rfl | hi
      · have : x i = ‖x‖ := by rw [hxk, h1]
        simp [e, this, div_mul_cancel₀ _ hx0.ne']
      · simp [e, hax i hi, hi]
    · refine Or.inr (mem_singleton_iff.2 (congrArg Φ.symm (PiLp.ext fun i => ?_)))
      rcases eq_or_ne i k with rfl | hi
      · have : x i = -‖x‖ := by rw [hxk, h1, neg_neg]
        simp [e, this, div_mul_cancel₀ _ hx0.ne']
      · simp [e, hax i hi, hi]
  refine ⟨_, hmem, ?_⟩
  have h2 : levelTime g Θ c (Θ (δ + T) q) = -(δ + T) := h.levelTime_eq
    (h.field_flow_ne_zero hq0 _) (by rw [h.flow_neg_flow]; exact hqc)
  dsimp only
  rw [h2, h.flow_neg_flow]

/-- A ball of the plane less finitely many points is preconnected. -/
theorem isPreconnected_ball_sdiff {u : ℂ} {r : ℝ} (hr : 0 < r) {F : Set ℂ} (hF : F.Finite) :
    IsPreconnected (ball u r \ F) := by
  set β := OpenPartialHomeomorph.univBall u r
  have hsrc : β.source = univ := OpenPartialHomeomorph.univBall_source u r
  have htgt : β.target = ball u r := OpenPartialHomeomorph.univBall_target u hr
  have hinj : Injective β := fun a b hab => β.injOn (by simp [hsrc]) (by simp [hsrc]) hab
  have himg : ball u r \ F = β '' (β ⁻¹' F)ᶜ := by
    ext z
    constructor
    · rintro ⟨hz, hzF⟩
      exact ⟨β.symm z, by rwa [mem_compl_iff, mem_preimage, β.right_inv (htgt.symm ▸ hz)],
        β.right_inv (htgt.symm ▸ hz)⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨htgt ▸ β.map_source (by simp [hsrc]), hw⟩
  rw [himg]
  exact ((hF.preimage hinj.injOn).countable.isPathConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])).isConnected.isPreconnected.image _
      (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn

namespace IsHeightFlow

/-- **The regions reach the boundary**: the zeros up to the middle level are the saddles, below
it, and every boundary component with a bottom point has a point of intermediate height. -/
theorem closure_component_inter_boundary_nonempty {d : ℕ} {a : Fin d → M}
    (h : IsHeightFlow v g Θ) (hle : ∀ q, -1 ≤ g q)
    (hsad : ∀ i, v (a i) = 0 ∧ g (a i) ∈ Ioo (-1 : ℝ) 0 ∧ ∃ k Φ, IsSaddleChart v (a i) k Φ)
    (hz : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → q ∈ range a)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M, g x = -1 →
      ∃ y ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x, |g y| < 1)
    {p : M} (hp : p ∈ {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧
      ∀ i, ¬ Tendsto (fun t => Θ t q) atBot (𝓝 (a i))}) :
    (closure (connectedComponentIn {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧
      ∀ i, ¬ Tendsto (fun t => Θ t q) atBot (𝓝 (a i))} p) ∩ (𝓡∂ 3).boundary M).Nonempty := by
  set N := {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧
    ∀ i, ¬ Tendsto (fun t => Θ t q) atBot (𝓝 (a i))}
  set U := connectedComponentIn N p
  by_contra hcon
  have hgc := h.contMDiff_height.continuous
  have hint_of : ∀ q, q ∉ (𝓡∂ 3).boundary M → q ∈ (𝓡∂ 3).interior M := fun q hq => by
    rw [← ModelWithCorners.compl_boundary]; exact hq
  have hnot : ∀ q ∈ (𝓡∂ 3).interior M, q ∉ (𝓡∂ 3).boundary M := fun q hq => by
    rw [← ModelWithCorners.compl_boundary] at hq; exact hq
  have hUN : U ⊆ N := connectedComponentIn_subset _ _
  -- the closure of the region stays inside and adds only points of the circles
  have hclU : ∀ q ∈ closure U, q ∈ (𝓡∂ 3).interior M ∧ g q = 0 := fun q hq =>
    ⟨hint_of q fun hb => hcon ⟨q, hq, hb⟩,
      closure_minimal (fun x hx => (hUN hx).2.1) (isClosed_eq hgc continuous_const) hq⟩
  have hrel : closure U ∩ N ⊆ U := by
    have hc : IsPreconnected (closure U ∩ N) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_inter subset_closure hUN)
        inter_subset_left
    exact hc.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hp), hp⟩
      inter_subset_right
  obtain ⟨α, hα, hαa⟩ : ∃ α : ℝ, α ∈ Ioo (-1 : ℝ) 0 ∧ ∀ i, α < g (a i) :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0))
      (eventually_all.2 fun i => nhdsWithin_le_nhds (eventually_lt_nhds (hsad i).2.1.1))).exists
  obtain ⟨ℓ, hℓ1, hℓ2⟩ : ∃ ℓ, -1 < ℓ ∧ ℓ < α := exists_between hα.1
  have hzα : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → α < g q ∧ g q < 0 := fun q h0 h1 h2 => by
    obtain ⟨i, rfl⟩ := hz q h0 h1 h2; exact ⟨hαa i, (hsad i).2.1.2⟩
  have hne0 : ∀ q, g q = 0 → v q ≠ 0 := fun q hq h0 => by
    have := hzα q h0 (by linarith) hq.le; linarith [hα.2]
  have hneℓ : ∀ q, g q = ℓ → v q ≠ 0 := fun q hq h0 => by
    have := hzα q h0 (by linarith) (by linarith [hα.2]); linarith
  have hfin : ∀ lo hi, -1 < lo → hi ≤ 0 → {q | v q = 0 ∧ g q ∈ Icc lo hi}.Finite :=
    fun lo hi hlo hhi => (finite_range a).subset fun q hq =>
      hz q hq.1 (hlo.trans_le hq.2.1) (hq.2.2.trans hhi)
  -- points of the region flow down to the level `ℓ`
  have hdown : ∀ q ∈ N, ∃ t, g (Θ t q) = ℓ := fun q hq => by
    rcases h.exists_time_or_tendsto_atBot (c := ℓ) (hne0 q hq.2.1)
      (by rw [hq.2.1]; linarith [hα.2]) (hfin ℓ (g q) hℓ1 hq.2.1.le) with h1 | ⟨x, hx0, hxg, hxt⟩
    · exact h1
    · obtain ⟨i, rfl⟩ := hz x hx0 (hℓ1.trans_le hxg.1) (hq.2.1 ▸ hxg.2)
      exact absurd hxt (hq.2.2 i)
  have hslab : ∀ q, -1 < g q → g q ≤ ℓ → ∃ t, g (Θ t q) = ℓ := fun q h1 h2 =>
    h.exists_time_of_slab (lo := g q) (hi := ℓ) (fun x hx h0 => by
      have := hzα x h0 (h1.trans_le hx.1) (by linarith [hx.2, hα.2]); linarith [hx.2])
      ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩
  set π : M → M := fun q => Θ (levelTime g Θ ℓ q) q
  have hπ : ∀ q ∈ N, g (π q) = ℓ := fun q hq => apply_levelTime (hdown q hq)
  set F := {q | v q ≠ 0 ∧ g q = ℓ ∧ ∃ i, Tendsto (fun t => Θ t q) atTop (𝓝 (a i))}
  have hF : F.Finite := by
    refine (finite_iUnion fun i => ?_).subset (fun q hq => mem_iUnion.2 (hq.2.2.imp fun i hi =>
      (⟨hq.1, hq.2.1, hi⟩ : q ∈ {q | v q ≠ 0 ∧ g q = ℓ ∧
        Tendsto (fun t => Θ t q) atTop (𝓝 (a i))})))
    obtain ⟨k, Φ, hΦ⟩ := (hsad i).2.2
    exact (hΦ.finite_descending_level h (hsad i).1 ℓ).1
  -- a point of level `ℓ` outside `F` flows up to the middle level, outside the circles
  have hup : ∀ y, g y = ℓ → y ∉ F → ∃ t, g (Θ t y) = 0 := by
    intro y hy hyF
    rcases h.neg.exists_time_or_tendsto_atBot (c := 0) (q := y)
      (neg_ne_zero.2 (hneℓ y hy)) (by rw [hy]; linarith [hα.2])
      ((hfin ℓ 0 hℓ1 le_rfl).subset fun x hx => ⟨neg_eq_zero.1 hx.1,
        ⟨by have := hx.2.2; rw [hy] at this; linarith, by linarith [hx.2.1]⟩⟩) with
      ⟨t, ht⟩ | ⟨x, hx0, hxg, hxt⟩
    · exact ⟨-t, neg_eq_zero.1 ht⟩
    · obtain ⟨i, rfl⟩ := hz x (neg_eq_zero.1 hx0)
        (by have := hxg.2; rw [hy] at this; linarith) (by linarith [hxg.1])
      refine absurd ⟨hneℓ y hy, hy, i, ?_⟩ hyF
      simpa [comp_def] using hxt.comp tendsto_neg_atTop_atBot
  set ψ : M → M := fun y => Θ (levelTime g Θ 0 y) y
  have hψcircle : ∀ y, g y = ℓ → y ∉ F → ∀ i, ¬ Tendsto (fun t => Θ t (ψ y)) atBot (𝓝 (a i)) := by
    intro y hy _ i hi
    have h1 := (h.monotone_height (ψ y)).le_of_tendsto
      ((hgc.tendsto (a i)).comp hi) (-levelTime g Θ 0 y)
    rw [h.flow_neg_flow, hy] at h1
    linarith [hαa i]
  have hπψ : ∀ y, g y = ℓ → y ∉ F → π (ψ y) = y := fun y hy hyF => by
    have h1 : levelTime g Θ ℓ (ψ y) = -levelTime g Θ 0 y :=
      h.levelTime_eq (h.field_flow_ne_zero (hneℓ y hy) _) (by rw [h.flow_neg_flow]; exact hy)
    simp only [π, h1]
    exact h.flow_neg_flow _ _
  have hψπ : ∀ q ∈ N, ψ (π q) = q := fun q hq => by
    have h1 : levelTime g Θ 0 (π q) = -levelTime g Θ ℓ q :=
      h.levelTime_eq (h.field_flow_ne_zero (hne0 q hq.2.1) _)
        (by rw [h.flow_neg_flow]; exact hq.2.1)
    simp only [ψ, h1]
    exact h.flow_neg_flow _ _
  have hnF : ∀ q ∈ N, π q ∉ F := by
    rintro q hq ⟨-, -, i, hi⟩
    have h1 := (h.monotone_height (π q)).ge_of_tendsto
      ((hgc.tendsto (a i)).comp hi) (-levelTime g Θ ℓ q)
    rw [h.flow_neg_flow, hq.2.1] at h1
    linarith [(hsad i).2.1.2]
  set C := closure (π '' U)
  have hCg : ∀ y ∈ C, g y = ℓ := fun y hy =>
    closure_minimal (by rintro _ ⟨q, hq, rfl⟩; exact hπ q (hUN hq))
      (isClosed_eq hgc continuous_const) hy
  have hCcases : ∀ y ∈ C, y ∈ F ∨ y ∈ π '' U := by
    intro y hy
    refine or_iff_not_imp_left.2 fun hyF => ?_
    have h0 := hup y (hCg y hy) hyF
    have hcl : ψ y ∈ closure U := by
      refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
        (h.continuousAt_flow_levelTime (hneℓ y (hCg y hy)) h0).continuousWithinAt hy)
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      show ψ (π q) ∈ U
      rw [hψπ q (hUN hq)]
      exact hq
    exact ⟨ψ y, hrel ⟨hcl, (hclU _ hcl).1, (hclU _ hcl).2, hψcircle y (hCg y hy) hyF⟩,
      hπψ y (hCg y hy) hyF⟩
  have hCint : ∀ y ∈ C, y ∈ (𝓡∂ 3).interior M := by
    intro y hy
    rcases hCcases y hy with hF' | ⟨q, hq, rfl⟩
    · obtain ⟨i, hi⟩ := hF'.2.2
      obtain ⟨k, Φ, hΦ⟩ := (hsad i).2.2
      exact (hΦ.finite_descending_level h (hsad i).1 ℓ).2 y hi
    · exact (h.mem_interior_iff _ _).2 (hUN hq).1
  -- `C` is open in the level
  have hCopen : ∀ y ∈ C, ∃ O ∈ 𝓝 y, ∀ x ∈ O, g x = ℓ → x ∈ C := by
    intro y hy
    obtain ⟨Φ, hyΦ, hΦi, -, -, hΦg⟩ := exists_levelChart h.contMDiff_height (hCint y hy)
      (fun h0 => by
        have := h.mfderiv_pos y (hneℓ y (hCg y hy))
        rw [h0] at this
        exact lt_irrefl (0 : ℝ) this)
    set u := (Φ y).2
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (Φ.open_target.preimage (Continuous.prodMk_right ℓ)) u (by
        show (ℓ, u) ∈ Φ.target
        rw [← hCg y hy, ← hΦg y hyΦ]
        exact Φ.map_source hyΦ)
    set j : ℂ → M := fun z => Φ.symm (ℓ, z)
    have hjg : ∀ z ∈ ball u r, g (j z) = ℓ := fun z hz => by
      rw [← hΦg _ (Φ.map_target (hball hz)), Φ.right_inv (hball hz)]
    have hjc : ContinuousOn j (ball u r) :=
      Φ.continuousOn_symm.comp (Continuous.prodMk_right ℓ).continuousOn fun z hz => hball hz
    set G := ball u r ∩ j ⁻¹' F
    have hG : G.Finite := by
      refine Set.Finite.of_finite_image (hF.subset (image_subset_iff.2 inter_subset_right)) ?_
      intro z₁ h₁ z₂ h₂ he
      have := congrArg Φ he
      rw [Φ.right_inv (hball h₁.1), Φ.right_inv (hball h₂.1)] at this
      exact (Prod.ext_iff.1 this).2
    refine ⟨Φ.source ∩ (fun x => (Φ x).2) ⁻¹' ball u r,
      inter_mem (Φ.open_source.mem_nhds hyΦ)
        ((continuous_snd.continuousAt.comp (Φ.continuousAt hyΦ)).preimage_mem_nhds
          (ball_mem_nhds u hr)), ?_⟩
    have hjx : ∀ x ∈ Φ.source, g x = ℓ → j (Φ x).2 = x := fun x hx hxg => by
      simp only [j]
      rw [show (ℓ, (Φ x).2) = Φ x from Prod.ext ((hΦg x hx).trans hxg).symm rfl, Φ.left_inv hx]
    -- the punctured plane near `y` comes from the region
    have hD : j '' (ball u r \ G) ⊆ π '' U := by
      obtain ⟨y', hy', hy'U⟩ := mem_closure_iff_nhds.1 hy _
        (inter_mem (Φ.open_source.mem_nhds hyΦ)
          ((continuous_snd.continuousAt.comp (Φ.continuousAt hyΦ)).preimage_mem_nhds
            (ball_mem_nhds u hr)))
      obtain ⟨q', hq', rfl⟩ := hy'U
      have hDmem : ∀ z ∈ ball u r \ G, g (j z) = ℓ ∧ j z ∉ F := fun z hz =>
        ⟨hjg z hz.1, fun hzF => hz.2 ⟨hz.1, hzF⟩⟩
      have hψD : ψ '' (j '' (ball u r \ G)) ⊆ U := by
        refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_ |>.trans_eq
          (connectedComponentIn_eq hq').symm
        · refine ((isPreconnected_ball_sdiff hr hG).image _ (hjc.mono sdiff_subset)).image _ ?_
          rintro _ ⟨z, hz, rfl⟩
          exact (h.continuousAt_flow_levelTime (hneℓ _ (hDmem z hz).1)
            (hup _ (hDmem z hz).1 (hDmem z hz).2)).continuousWithinAt
        · refine ⟨π q', ⟨(Φ (π q')).2, ⟨hy'.2, fun hzG => ?_⟩, hjx _ hy'.1 (hπ q' (hUN hq'))⟩,
            hψπ q' (hUN hq')⟩
          have := hzG.2
          rw [mem_preimage, hjx _ hy'.1 (hπ q' (hUN hq'))] at this
          exact hnF q' (hUN hq') this
        · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨(h.mem_interior_iff _ _).2 (hΦi (Φ.map_target (hball hz.1))),
            apply_levelTime (hup _ (hDmem z hz).1 (hDmem z hz).2),
            hψcircle _ (hDmem z hz).1 (hDmem z hz).2⟩
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨ψ (j z), hψD ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hπψ _ (hDmem z hz).1 (hDmem z hz).2⟩
    rintro x ⟨hxs, hxb⟩ hxg
    have hz : (Φ x).2 ∈ closure (ball u r \ G) :=
      closure_mono (show ball u r ∩ (univ \ G) ⊆ ball u r \ G from fun z hz => ⟨hz.1, hz.2.2⟩)
        (Dense.open_subset_closure_inter (dense_univ.sdiff_finite hG) isOpen_ball hxb)
    have := ContinuousWithinAt.mem_closure_image ((hjc _ hxb).mono sdiff_subset) hz
    rw [hjx x hxs hxg] at this
    exact closure_mono hD this
  -- the points that flow up to `C`
  set K := {y : M | -1 < g y ∧ g y < ℓ}
  have hKo : IsOpen K := (isOpen_lt continuous_const hgc).inter (isOpen_lt hgc continuous_const)
  have hKt : ∀ y ∈ K, ∃ t, g (Θ t y) = ℓ := fun y hy => hslab y hy.1 hy.2.le
  have hKv : ∀ y ∈ K, v y ≠ 0 := fun y hy h0 => by
    have := hzα y h0 hy.1 (by linarith [hy.2, hα.2]); linarith [hy.2]
  have hKπ : ∀ y ∈ K, g (π y) = ℓ := fun y hy => apply_levelTime (hKt y hy)
  have hπc : ∀ y ∈ K, ContinuousAt π y := fun y hy =>
    h.continuousAt_flow_levelTime (hKv y hy) (hKt y hy)
  set W := K ∩ π ⁻¹' C
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨O, hO, hOC⟩ := hCopen (π y) hy.2
    filter_upwards [hKo.mem_nhds hy.1, (hπc y hy.1).preimage_mem_nhds hO] with x hxK hxO
    exact ⟨hxK, hOC _ hxO (hKπ x hxK)⟩
  have hW₂o : IsOpen (K ∩ π ⁻¹' Cᶜ) := isOpen_iff_mem_nhds.2 fun y hy =>
    inter_mem (hKo.mem_nhds hy.1)
      ((hπc y hy.1).preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hy.2))
  have hWint : W ⊆ (𝓡∂ 3).interior M := fun y hy =>
    (h.mem_interior_iff (levelTime g Θ ℓ y) y).1 (hCint _ hy.2)
  have hWdown : ∀ y ∈ W, ∀ s : ℝ, 0 < s → Θ (-s) y ∈ W := fun y hy s hs => by
    have hlt : g (Θ (-s) y) < g (Θ 0 y) := h.strictMono_height (hKv y hy.1) (neg_lt_zero.2 hs)
    rw [h.map_zero] at hlt
    have hlo : -1 < g (Θ (-s) y) :=
      (abs_lt.1 (h.abs_lt_one_of_ne (h.field_flow_ne_zero (hKv y hy.1) _))).1
    refine ⟨⟨hlo, hlt.trans hy.1.2⟩, ?_⟩
    show Θ (levelTime g Θ ℓ (Θ (-s) y)) (Θ (-s) y) ∈ C
    rw [h.levelTime_flow (hKv y hy.1) (hKt y hy.1), ← h.map_add, sub_add_cancel]
    exact hy.2
  -- its closure has bottom points
  have hWne : W.Nonempty := by
    obtain ⟨hy₀, hy₀C⟩ : g (π p) = ℓ ∧ π p ∈ C :=
      ⟨hπ p hp, subset_closure ⟨p, mem_connectedComponentIn hp, rfl⟩⟩
    have hv₀ := hneℓ _ hy₀
    refine ⟨Θ (-1) (π p), ⟨(abs_lt.1 (h.abs_lt_one_of_ne (h.field_flow_ne_zero hv₀ _))).1, ?_⟩, ?_⟩
    · have : g (Θ (-1) (π p)) < g (Θ 0 (π p)) := h.strictMono_height hv₀ (by norm_num)
      rwa [h.map_zero, hy₀] at this
    · show Θ (levelTime g Θ ℓ (Θ (-1) (π p))) (Θ (-1) (π p)) ∈ C
      rw [h.levelTime_eq (h.field_flow_ne_zero hv₀ _) (t := 1)
        (by rw [h.flow_flow_neg]; exact hy₀), h.flow_flow_neg]
      exact hy₀C
  set P := closure W ∩ {x | g x = -1}
  have hPne : P.Nonempty := by
    obtain ⟨x, hx, hmin⟩ := isClosed_closure.isCompact.exists_isMinOn
      (hWne.mono subset_closure) hgc.continuousOn
    refine ⟨x, hx, (hle x).antisymm' ?_⟩
    by_contra hgt
    obtain ⟨w, hw⟩ := hWne
    have hxK : x ∈ K := ⟨not_le.1 hgt, (hmin (subset_closure hw)).trans_lt hw.1.2⟩
    have h1 : g (Θ (-1) x) < g (Θ 0 x) := h.strictMono_height (hKv x hxK) (by norm_num)
    rw [h.map_zero] at h1
    have h2 : Θ (-1) x ∈ closure W := closure_mono
      (by rintro _ ⟨y, hy, rfl⟩; exact hWdown y hy 1 one_pos)
      (ContinuousWithinAt.mem_closure_image (h.continuous_time (-1)).continuousWithinAt hx)
    exact absurd (hmin h2) (not_le.2 h1)
  have hPb : P ⊆ (𝓡∂ 3).boundary M := fun x hx => by_contra fun hb => by
    have h1 := h.abs_lt_one x (hint_of x hb)
    rw [show g x = -1 from hx.2] at h1
    norm_num at h1
  have hbdy : ∀ x ∈ closure W, x ∈ (𝓡∂ 3).boundary M → g x < ℓ → g x = -1 := by
    intro x hx hb hxℓ
    by_contra hne
    have hxK : x ∈ K := ⟨(hle x).lt_of_ne' hne, hxℓ⟩
    have h1 : π x ∈ C := closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hy.2) isClosed_closure
      (ContinuousWithinAt.mem_closure_image (hπc x hxK).continuousWithinAt hx)
    exact hnot x ((h.mem_interior_iff _ _).1 (hCint _ h1)) hb
  have hPopen : ∀ x ∈ P, ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ (𝓡∂ 3).boundary M ⊆ P := by
    intro x hx
    obtain ⟨V, hV, hVsub, hVc⟩ := exists_nhds_isPreconnected_interior_subset x
      (hgc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show g x < ℓ by rw [hx.2]; exact hℓ1)))
    obtain ⟨O, hOV, hOo, hxO⟩ := mem_nhds_iff.1 hV
    refine ⟨O, hOo, hxO, fun z hz => ?_⟩
    obtain ⟨y, hyO, hyW⟩ := mem_closure_iff_nhds.1 hx.1 O (hOo.mem_nhds hxO)
    have hsub : V ∩ (𝓡∂ 3).interior M ⊆ W := hVc.subset_left_of_subset_union hWo hW₂o
      (disjoint_left.2 fun w h1 h2 => h2.2 h1.2)
      (fun w hw => by
        have hwK : w ∈ K := ⟨(abs_lt.1 (h.abs_lt_one w hw.2)).1, hVsub hw.1⟩
        exact (em (π w ∈ C)).imp (fun hC => ⟨hwK, hC⟩) fun hC => ⟨hwK, hC⟩)
      ⟨y, ⟨hOV hyO, hWint hyW⟩, hyW⟩
    have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hzW : z ∈ closure W := closure_mono ((inter_subset_inter_left _ hOV).trans hsub)
      (((𝓡∂ 3).dense_interior).open_subset_closure_inter hOo hz.1)
    exact ⟨hzW, hbdy z hzW hz.2 (hVsub (hOV hz.1))⟩
  -- a boundary component made of bottom points
  obtain ⟨x, hx⟩ := hPne
  choose O hOo hxO hOP using hPopen
  set G := ⋃ (y : M) (hy : y ∈ P), O y hy
  have hcomp : connectedComponentIn ((𝓡∂ 3).boundary M) x ⊆ P := by
    by_contra hnsub
    obtain ⟨z, hz, hzP⟩ := not_subset.1 hnsub
    obtain ⟨w, hw, hwG, hwP⟩ := isPreconnected_connectedComponentIn G Pᶜ
      (isOpen_iUnion fun y => isOpen_iUnion fun hy => hOo y hy)
      ((isClosed_closure.inter (isClosed_eq hgc continuous_const)).isOpen_compl)
      (fun y _ => (em (y ∈ P)).imp (fun hy => mem_iUnion₂.2 ⟨y, hy, hxO y hy⟩) id)
      ⟨x, mem_connectedComponentIn (hPb hx), mem_iUnion₂.2 ⟨x, hx, hxO x hx⟩⟩ ⟨z, hz, hzP⟩
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 hwG
    exact hwP (hOP y hy ⟨hwy, connectedComponentIn_subset _ _ hw⟩)
  obtain ⟨y, hy, hy1⟩ := hbd x (hPb hx) hx.2
  rw [show g y = -1 from (hcomp hy).2] at hy1
  norm_num at hy1

end IsHeightFlow

end Sutured
