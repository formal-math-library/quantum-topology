/-
Charts in which trajectories of a flow are rays.
-/
import Canon.Lemmas.Knot.SeifertOpens
import Canon.Lemmas.Links2.Proofs.Intersection.PairSum
import Canon.Lemmas.Manifold3.HandlebodyField
import Canon.Lemmas.Manifold3.Proofs.RayChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SaddleChart

/-!
# Ray charts in the collar of a middle surface

The trajectories that start at a saddle of index one, and every one that starts at the source, lie
in a chart in which the field of the flow is linear and they are rays.

## Main results

* `Manifold3.IsRayChart.isCompact`: the trajectories in a ray chart are a compact set.
* `Manifold3.IsRayChart.restr`: ray charts may be restricted to neighbourhoods of it.
* `Manifold3.exists_isRayChart_saddle`, `Manifold3.exists_isRayChart_source`: the ray charts.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

section RayChart

variable {S V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  {k : S × ℝ → V} {w : ∀ y : V, TangentSpace (𝓡 3) y} {K : Set S} {c : V} {n : ℕ}
  {e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))} (h : IsRayChart k w K c n e)

include h

/-- The trajectories in a ray chart and their zero are a compact set. -/
theorem IsRayChart.isCompact [TopologicalSpace S] (hk : Continuous k) (hK : IsCompact K) :
    IsCompact (insert c (k '' (K ×ˢ Iic 1))) := by
  -- the points of the rays are the multiples of their ends
  have hray : ∀ p ∈ K, ∀ s : ℝ, 0 < s → s ≤ 1 →
      k (p, Real.log s + 1) ∈ e.source ∧ e (k (p, Real.log s + 1)) = s • e (k (p, 1)) :=
    fun p hp s h0 h1 => by
      have hs : Real.log s + 1 ≤ 1 := by linarith [Real.log_nonpos h0.le h1]
      rw [h.apply_end p hp _ hs, h.apply_end p hp _ le_rfl, Real.exp_add, Real.exp_log h0, mul_smul]
      exact ⟨h.end_mem_source p hp _ hs, rfl⟩
  have hsub : (fun x : ℝ × S => x.1 • e (k (x.2, 1))) '' Icc 0 1 ×ˢ K ⊆ e.target := by
    rintro _ ⟨⟨s, p⟩, ⟨⟨h0, h1⟩, hp⟩, rfl⟩
    rcases h0.eq_or_lt with rfl | h0
    · simpa [h.apply_center] using e.map_source h.mem_source
    · show s • e (k (p, 1)) ∈ e.target
      exact (hray p hp s h0 h1).2 ▸ e.map_source (hray p hp s h0 h1).1
  have hF : ContinuousOn (fun x : ℝ × S => x.1 • e (k (x.2, 1))) (Icc 0 1 ×ˢ K) :=
    continuousOn_fst.smul (e.continuousOn.comp
      (hk.comp (continuous_snd.prodMk continuous_const)).continuousOn
      fun x hx => h.end_mem_source _ hx.2 _ le_rfl)
  convert (((isCompact_Icc.prod hK).image_of_continuousOn hF).image_of_continuousOn
    (e.continuousOn_symm.mono hsub)).insert c using 1
  refine Subset.antisymm (insert_subset_insert ?_) (insert_subset (mem_insert _ _) ?_)
  · rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
    have h1 := hray p hp (Real.exp (t - 1)) (Real.exp_pos _)
      (Real.exp_le_one_iff.2 (sub_nonpos.2 ht))
    rw [Real.log_exp, sub_add_cancel] at h1
    refine ⟨_, ⟨(Real.exp (t - 1), p), ⟨⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (sub_nonpos.2 ht)⟩, hp⟩, rfl⟩, ?_⟩
    show e.symm (Real.exp (t - 1) • e (k (p, 1))) = _
    rw [← h1.2, e.left_inv h1.1]
  · rintro _ ⟨_, ⟨⟨s, p⟩, ⟨⟨h0, h1⟩, hp⟩, rfl⟩, rfl⟩
    rcases h0.eq_or_lt with rfl | h0
    · left
      simp [← h.apply_center, e.left_inv h.mem_source]
    · right
      have h2 := hray p hp s h0 h1
      refine ⟨(p, Real.log s + 1), ⟨hp, ?_⟩, ?_⟩
      · show Real.log s + 1 ≤ 1
        linarith [Real.log_nonpos h0.le h1]
      · show _ = e.symm (s • e (k (p, 1)))
        rw [← h2.2, e.left_inv h2.1]

/-- A ray chart may be restricted to a neighbourhood of its trajectories, and read in an open set,
with other names `f` of the trajectories. -/
theorem IsRayChart.restr {S' : Type} {f : S' → S} {K' : Set S'} (hf : MapsTo f K' K)
    {U : TopologicalSpace.Opens V} {k' : S' × ℝ → U} (hk : ∀ p t, (k' (p, t) : V) = k (f p, t))
    (hc : c ∈ U) {W : Set V} (hW : IsOpen W) (hKW : insert c (k '' (K ×ˢ Iic 1)) ⊆ W) :
    IsRayChart k' (fun y => w y) K' ⟨c, hc⟩ n ((e.restr W).subtypeRestr ⟨⟨c, hc⟩⟩) := by
  have hsrc (y : U) : y ∈ ((e.restr W).subtypeRestr ⟨⟨c, hc⟩⟩).source ↔ (y : V) ∈ e.source ∩ W := by
    rw [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage, e.restr_source' _ hW]
  have happ (y : U) : (e.restr W).subtypeRestr ⟨⟨c, hc⟩⟩ y = e y := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Manifold.subtypeRestr_mem_maximalAtlas
      (restr_mem_maximalAtlas _ h.mem_maximalAtlas hW) _
  · exact (hsrc _).2 ⟨h.mem_source, hKW (mem_insert _ _)⟩
  · rw [happ, h.apply_center]
  · intro y hy
    have h1 := Published2.Links.Intersection.mfderiv_comp_opens_val (IA := 𝓡 3) (IN := 𝓡 3) e U y
    rw [happ, ← h.apply_field y ((hsrc y).1 hy).1]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L (w y)) h1
  · intro p hp t ht
    rw [hsrc, hk]
    exact ⟨h.end_mem_source _ (hf hp) t ht, hKW (.inr ⟨(f p, t), ⟨hf hp, ht⟩, rfl⟩)⟩
  · intro p hp
    rw [happ, hk, h.saddle_end _ (hf hp)]
  · intro p hp t ht
    rw [happ, happ, hk, hk, h.apply_end _ (hf hp) t ht]
  · intro p hp y hy t hyt
    rw [happ, happ, hk] at hyt
    exact Subtype.ext ((h.eq_end _ (hf hp) y ((hsrc y).1 hy).1 t hyt).trans (hk _ _).symm)

end RayChart

section MiddleSurface

open Canon FloerTheory.NegativeDefinite

variable {M : Canon.ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)
  {q : M.carrier} {i : ℕ} {χ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} {r : ℝ}

/-- Trajectories that start in a linear chart, all before one time, have a ray chart. -/
theorem exists_isRayChart (hc : IsLinearChart H.field q i χ) (hr0 : 0 < r)
    (hr : coordBox r ⊆ χ.target) {K : Set m.surface.carrier} {s : ℝ}
    (hK : ∀ p ∈ K, m.collar (p, s) ∈ χ.source ∧ χ (m.collar (p, s)) ∈ openBox r ∧
      ∀ l, morseSign i l = -1 → χ (m.collar (p, s)) l = 0) :
    ∃ e, IsRayChart m.collar (fun y => H.field y) K q i e := by
  obtain ⟨e, he, h⟩ := exists_isLinearChart_ray hc H.isFlow H.contMDiff_field hr0 hr
    (K := (fun p => m.collar (p, 0)) '' K) (s := s) zero_le_one (by
      rintro _ ⟨p, hp, rfl⟩
      simpa only [m.flow_collar, add_zero] using hK p hp)
  have h' (p) (hp : p ∈ K) := h _ ⟨p, hp, rfl⟩
  simp only [m.flow_collar, add_zero] at h'
  refine ⟨e, he.mem_atlas, he.mem_source, he.map_center, fun y hy => ?_,
    fun p hp t ht => ((h' p hp).2.1 t ht).1, fun p hp => ?_,
    fun p hp t ht => ((h' p hp).2.1 t ht).2, fun p hp => (h' p hp).2.2⟩
  · ext l
    exact he.differential_apply y hy l
  · ext l
    show morseSign i l * e (m.collar (p, 0)) l = e (m.collar (p, 0)) l
    rcases morseSign_eq_or i l with hl | hl
    · rw [(h' p hp).1 l hl, mul_zero]
    · rw [hl, one_mul]

/-- The trajectories out of a saddle of index one have a ray chart. -/
theorem exists_isRayChart_saddle (hq : q ∈ H.zeros 1) :
    ∃ e, IsRayChart m.collar (fun y => H.field y) (m.comingFrom q) q 1 e := by
  obtain ⟨χ, hc, r, hr0, hr⟩ := H.exists_chart_box hq
  -- the times of a ring about the saddle
  have hd := m.saddleRing_subset_chartDomain hq hc hr0 hr
  have hcont : ContinuousOn (fun y => (m.coords (χ.symm y)).2) (saddleRing r) := fun y hy =>
    (continuous_snd.continuousAt.comp ((m.contMDiffAt_coords (hd hy).2).continuousAt.comp
      (χ.continuousAt_symm (hd hy).1))).continuousWithinAt
  obtain ⟨s, hs⟩ := (isCompact_saddleRing hr0).bddBelow_image hcont
  refine exists_isRayChart m hc hr0 hr (s := s) fun p hp => ?_
  obtain ⟨y, hy, rfl⟩ :=
    (SeibergWitten.HeegaardPlug.image_chartFoot_saddleRing hq hc hr0 hr).ge hp
  have hy0 : ∀ l, morseSign 1 l = -1 → y l = 0 := fun l hl => by
    obtain rfl : l = 0 := Fin.ext (Nat.lt_one_iff.1 (morseSign_eq_neg_one_iff.1 hl))
    exact hy.1
  have hys : s ≤ (m.coords (χ.symm y)).2 := hs ⟨y, hy, rfl⟩
  have hyb : y ∈ openBox r := fun l => abs_lt_of_sq_lt_sq (by
    have h : y 1 ^ 2 + y 2 ^ 2 = (r / 2) ^ 2 := hy.2
    have h0 : ∀ l : Fin 3, y l ^ 2 ≤ y 1 ^ 2 + y 2 ^ 2 := by
      simp [Fin.forall_fin_succ, hy.1, sq_nonneg, add_nonneg]
    nlinarith [h0 l, sq_pos_of_pos hr0]) hr0.le
  have h1 : m.collar (m.chartFoot χ y, s) =
      H.flow (s - (m.coords (χ.symm y)).2) (χ.symm y) := by
    have h := m.flow_collar (m.coords (χ.symm y)).1 (m.coords (χ.symm y)).2
      (s - (m.coords (χ.symm y)).2)
    rw [Prod.mk.eta, m.collar_coords (hd hy).2, sub_add_cancel] at h
    exact h.symm
  have h2 := smul_mem_openBox hyb (sub_nonpos.2 hys)
  rw [h1, hc.flow_symm H.isFlow H.contMDiff_field hr (openBox_subset hyb)
    (by rw [linFlow_eq_smul hy0]; exact openBox_subset h2), linFlow_eq_smul hy0,
    χ.right_inv (hr (openBox_subset h2))]
  exact ⟨χ.map_target (hr (openBox_subset h2)), h2, fun l hl => by simp [hy0 l hl]⟩

/-- A trajectory out of the source has a ray chart. -/
theorem exists_isRayChart_source (hq : q ∈ H.zeros 0) {z : m.surface.carrier}
    (hz : z ∈ m.comingFrom q) : ∃ e, IsRayChart m.collar (fun y => H.field y) {z} q 0 e := by
  obtain ⟨χ, hc, r, hr0, hr⟩ := H.exists_chart_box hq
  have hz' : Tendsto (fun t => H.flow t (m.collar (z, 0))) atBot (𝓝 q) := by
    simpa only [m.flow_collar, add_zero] using
      (show Tendsto (fun t => m.collar (z, t)) atBot (𝓝 q) from hz)
  obtain ⟨s, h1, h2, h3⟩ := (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field (half_pos hr0)
    fun y hy => hr fun l => (hy l).trans (half_le_self hr0.le)).1 hz'
  rw [m.flow_collar, add_zero] at h1 h2
  simp only [m.flow_collar, add_zero] at h3
  refine exists_isRayChart m hc hr0 hr (s := s) ?_
  rintro _ rfl
  exact ⟨h1, fun l => (h2 l).trans_lt (half_lt_self hr0), h3⟩

end MiddleSurface

end Manifold3
