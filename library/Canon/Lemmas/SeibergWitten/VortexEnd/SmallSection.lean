/-
Where the section of a surface is small.
-/
import Canon.Lemmas.Analysis.MonicRoots.Basic
import Canon.Lemmas.SeibergWitten.VortexEnd.LimitSection
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtRest
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentZeros

/-!
# Where the section of a surface is small

A surface up to the zeros of a field is given by a section, off a set where nothing moves. At all
times the section is small only near the surface, the zeros of the field, and the multiple cores.

## Main results

* `SeibergWitten.VortexEnd.IsSheetedEnd.exists_tendsto_zero`: zeros that tend to a multiple core.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_near`.
-/

open Complex Filter Manifold SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SeibergWitten.ZeroLine Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e}

/-- Near a multiple core the section has a zero at each large time, and these zeros tend to the
core. -/
theorem IsSheetedEnd.exists_tendsto_zero {ν : ι → ℝ} {ς : ℝ} {m : ι → ℕ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} (h : IsSheetedEnd T ν ς a σ) {i : ι}
    (hi : m i ≠ 0) (t : ℝ) :
    ∃ z : ℝ → ℂ, Tendsto z atTop (𝓝 0) ∧ ∀ᶠ s in atTop, σ (ς * s) (T i (t, z s)) = 0 := by
  obtain ⟨c, d, S, hS⟩ := h
  obtain ⟨hc, -, h1⟩ := hS i
  have h2 : Tendsto (fun s => MonicRoots.eval (fun j => c i j (s, t)) 0) atTop (𝓝 0) := by
    have h3 (j : Fin (m i)) : Tendsto (fun s => c i j (s, t)) atTop (𝓝 0) := by
      obtain ⟨δ, hδ, h⟩ := hc j
      exact (h.tendsto hδ).comp (tendsto_comap_iff.2 tendsto_id)
    have h4 := (tendsto_const_nhds (x := (0 : ℂ) ^ m i)).add (tendsto_finsetSum Finset.univ
      fun j _ => (h3 j).mul_const ((0 : ℂ) ^ (j : ℕ)))
    simpa [hi, MonicRoots.eval] using h4
  have : NeZero (m i) := ⟨hi⟩
  choose U hU using fun s => MonicRoots.exists_isRoots fun j => c i j (s, t)
  choose b hb using fun s => Finite.exists_min fun b => ‖U s b‖
  have h3 : Tendsto (fun s => U s (b s)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have h4 := h2.norm.eventually_lt_const (u := η ^ m i) (by simpa using pow_pos hη (m i))
    filter_upwards [h4] with s hs
    obtain ⟨b', hb'⟩ := (hU s).exists_norm_sub_lt hη.le hs
    simpa using (hb s b').trans_lt (by simpa using hb')
  have h4 := h3.norm.eventually_lt_const (u := (T i).radius / 2) (by simpa using (T i).radius_pos)
  refine ⟨_, h3, ?_⟩
  filter_upwards [h4, eventually_gt_atTop S, eventually_endPolynomial_eq_zero_iff (T i) hc]
    with s hs hsS hs0
  rw [h1 s (t, U s (b s)) hsS hs, (hs0 (t, U s (b s)) (hs.trans (half_lt_self
    (T i).radius_pos))).2 ((hU s).eval_apply _), mul_zero, ← norm_eq_zero, norm_orbitSpinor,
    norm_zero]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
  {μ : ℝ → Y → ℝ} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

variable (T N k V Z) in
/-- The surface at the time `t`, the zeros of the field, and the multiple cores. -/
private def slice (t : ℝ) : Set Y :=
  {y | (t, y) ∈ N.surface V Z ∨ y ∈ N.domain ∧ N.field y = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = y}

variable (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)

include h

/-- The zeros of the section are in the slices. -/
private theorem mem_slice_of_eq_zero {t : ℝ} {y : Y} (hy : y ∉ V) (h0 : σ₀ t y = 0) :
    y ∈ slice T N k V Z t := by
  obtain h1 | ⟨i, s, hk, h1⟩ :=
    (h.isMovingSectionAt (t, y) hy).eventually_eq_zero_iff.self_of_nhds.1 h0
  exacts [.inl (.inl ⟨h1, hy⟩), .inr (.inr ⟨i, s, hk, h1.symm⟩)]

/-- The closed lines are in the slices. -/
private theorem mem_slice_of_mem_closure {j : J} {s : ℝ} (hs : (s, 0) ∈ closure (N.chart j).region)
    (hl : 0 ≤ (N.chart j).length s) (t : ℝ) : (N.chart j).toFun (s, 0) ∈ slice T N k V Z t := by
  have hs' := (N.chart j).closure_subset hs
  rcases hl.eq_or_lt with hl | hl
  · refine .inr (.inl ⟨.inr (mem_iUnion.2 ⟨j, _, hs, rfl⟩), ?_⟩)
    rw [(N.chart j).isFlatLine.field_apply _ hs']
    simp [acrossField, ← hl]
  by_cases hr : (s, 0) ∈ (N.chart j).region
  · exact .inl (.inr ⟨j, s, hr, hl, rfl⟩)
  have hV : (N.chart j).toFun (s, 0) ∉ V := fun hV => by
    rcases N.carrier_subset (interior_subset (h.subset_interior hV)) with h1 | h1
    · exact N.notMem_core_of_mem_source hs' hl (interior_subset h1)
    · obtain ⟨i, p, hp, hps⟩ := mem_iUnion.1 h1
      have hp' := (N.chart i).closure_subset (subset_closure hp)
      obtain rfl : i = j := by_contra fun hij =>
        disjoint_left.1 (N.disjoint hij) ⟨p, hp', hps⟩ ⟨_, hs', rfl⟩
      exact hr ((N.chart i).isFlatLine.injOn hp' hs' hps ▸ hp)
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  exact mem_slice_of_eq_zero h hV (h.toIsContinued.eq_zero_of_mem_closure
    (fun t y => hc.trans_le (hμ t y)) h.dotProduct_self hs hl hV t)

variable [T2Space Y] [CompactSpace Y] [Finite ι]

/-- Near the zeros of the limits of the section there are points of the slices at all large
times. -/
private theorem eventually_exists_mem_slice {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {s : Y → ℍ[ℝ]}
    (hs : ∀ y, Tendsto (fun t => σ₀ (ς * t) y) atTop (𝓝 (s y))) {y : Y} (hy : y ∉ V)
    (h0 : s y = 0) {O : Set Y} (hO : O ∈ 𝓝 y) :
    ∀ᶠ t in atTop, ∃ z ∈ O, z ∈ slice T N k V Z (ς * t) := by
  by_cases hyT : ∀ i, y ∉ (T i).image (T i).radius
  · have hς' : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = ς := by
      rcases hς with rfl | rfl
      exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
    filter_upwards [h.eventually_exists_mem hς' hs h.isClosed hy hyT h0 hO] with t ⟨z, hz, h1, h2⟩
      using ⟨z, hz, .inl (.inl ⟨h2, h1.1⟩)⟩
  push Not at hyT
  obtain ⟨i, ⟨t, z⟩, hp, rfl⟩ := hyT
  obtain ⟨n, b, hb⟩ : ∃ (n : ι → ℕ) (b : (i : ι) → Fin (n i) → ℂ → ℂ), IsSheetedEnd T ν ς b σ₀ := by
    rcases hς with rfl | rfl
    exacts [⟨_, _, h.isSheetedEnd_right⟩, ⟨_, _, h.isSheetedEnd_left⟩]
  have hp2 : ‖z‖ < (T i).radius / 2 := by
    by_contra! h1
    obtain ⟨c, S, hc, h2⟩ := h.exists_le_norm i _ hp
    refine hc.not_ge (ge_of_tendsto (by simpa [h0] using (hs (T i (t, z))).norm)
      ((eventually_gt_atTop S).mono fun r hr => h2 (ς * r) (t, z) (hr.trans_le ?_) h1 le_rfl))
    rcases hς with rfl | rfl <;> simpa using le_abs_self r
  obtain rfl : z = 0 := by_contra fun hz => hb.ne_zero (p := (t, z)) hp2 hz (hs _) h0
  have hn : n i ≠ 0 := fun hn => by
    obtain ⟨d, hd⟩ := hb.exists_tendsto
    have h1 := tendsto_nhds_unique (hs _) (hd i (t, 0) hp2)
    rw [h0, hn, pow_zero, mul_one, eq_comm, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero] at h1
    exact exp_ne_zero _ h1
  obtain ⟨z, hz, h1⟩ := hb.exists_tendsto_zero hn t
  have h2 := ((T i).contMDiffAt (p := (t, 0)) (by simpa using (T i).radius_pos)).continuousAt
  filter_upwards [(h2.tendsto.comp (tendsto_const_nhds.prodMk_nhds hz)).eventually hO, h1,
    hz.norm.eventually_lt_const (u := (T i).radius) (by simpa using (T i).radius_pos)]
    with r hr h1 hzr
  exact ⟨_, hr, mem_slice_of_eq_zero h (fun hV => disjoint_left.1 (h.disjoint_domain i) (.inl hV)
    ⟨(t, z r), hzr, rfl⟩) h1⟩

/-- **The section of a surface is small** only near the surface, the zeros of the field, and the
multiple cores. -/
theorem StillSet.HasSurface.exists_near [Finite J] {n : ℕ} {κ : Y → EuclideanSpace ℝ (Fin n)}
    (hκ : Continuous κ) {η : ℝ} (hη : 0 < η) : ∃ c > 0, ∀ t y, (y ∉ interior N.carrier ∧
      ‖σ₀ t y‖ < c ∨ ∃ j, ∃ p ∈ closure (N.chart j).region, (N.chart j).toFun p = y ∧
        0 < (N.chart j).length p.1 ∧ ‖p.2‖ < c) →
      ∃ q : ℝ × Y, dist (t, κ y) (q.1, κ q.2) ≤ η ∧ (q ∈ N.surface V Z ∨
        q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = q.2) := by
  by_contra! H
  choose t y h1 h2 using fun n : ℕ => H (1 / (n + 1)) Nat.one_div_pos_of_nat
  set l := hyperfilter ℕ
  have hl : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨x, hx⟩ : ∃ x, Tendsto y l (𝓝 x) := ⟨_, (l.map y).le_nhds_lim⟩
  -- near the limit there are no points of the slices
  have hO : {z | dist (κ z) (κ x) < η / 2} ∈ 𝓝 x :=
    hκ.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hη))
  have hxO : x ∈ {z | dist (κ z) (κ x) < η / 2} := mem_of_mem_nhds hO
  have h3 : ∀ᶠ n in l, ∀ s, dist (t n) s ≤ η → ∀ z ∈ {z | dist (κ z) (κ x) < η / 2},
      z ∉ slice T N k V Z s := by
    filter_upwards [hx.eventually hO] with n hn s hs z hz hzs
    obtain ⟨a1, a2, a3⟩ := h2 n (s, z) (max_le hs ((dist_triangle_right _ _ (κ x)).trans
      ((add_lt_add hn hz).trans_eq (add_halves η)).le))
    rcases hzs with hz | ⟨hz, hz'⟩ | ⟨i, r, hk, hr⟩
    exacts [a1 hz, a2 hz hz', a3 i r hk hr]
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall h1) with h4 | h4
  · -- off the still set
    have hxV : x ∉ V := fun hV => isOpen_interior.isClosed_compl.mem_of_tendsto hx
      (h4.mono fun n hn => hn.1) (h.subset_interior hV)
    have h5 : Tendsto (fun n => σ₀ (t n) (y n)) l (𝓝 0) :=
      squeeze_zero_norm' (h4.mono fun n hn => hn.2.le) hl
    have h6 {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (ht : Tendsto (fun n => ς * t n) l atTop) : False := by
      have hςς (r : ℝ) : ς * (ς * r) = r := by
        rcases hς with rfl | rfl <;> ring
      obtain ⟨s, hs', hs⟩ := h.isSteady.exists_hasEnd_mul (he := he) hς
      have h7 : Tendsto (fun n => σ₀ (t n) (y n)) l (𝓝 (s x)) :=
        TendstoUniformly.tendsto_comp (F := fun n => σ₀ (t n)) (fun u hu =>
          (ht.eventually (hs.tendstoUniformly u hu)).mono fun n hn => by simpa only [hςς] using hn)
            hs'.continuous.continuousAt hx
      obtain ⟨n, hn, z, hz, hzs⟩ := (h3.and (ht.eventually (eventually_exists_mem_slice h hς
        hs.tendsto hxV (tendsto_nhds_unique h7 h5) hO))).exists
      exact hn _ (by simpa [hςς] using hη.le) z hz hzs
    obtain ⟨r, hr⟩ : ∃ r : EReal, Tendsto (fun n => (t n : EReal)) l (𝓝 r) :=
      ⟨_, (l.map fun n => (t n : EReal)).le_nhds_lim⟩
    induction r with
    | bot => exact h6 (.inr rfl) (by simpa using EReal.tendsto_coe_nhds_bot_iff.1 hr)
    | top => exact h6 (.inl rfl) (by simpa using EReal.tendsto_coe_nhds_top_iff.1 hr)
    | coe r =>
      have h7 := EReal.tendsto_coe.1 hr
      have h8 : Tendsto (fun n => σ₀ (t n) (y n)) l (𝓝 (σ₀ r x)) :=
        (h.isSteady.contMDiff.continuous.tendsto (r, x)).comp (h7.prodMk_nhds hx)
      obtain ⟨n, hn, hnr⟩ := (h3.and (h7.eventually (Metric.closedBall_mem_nhds r hη))).exists
      exact hn r hnr x hxO (mem_slice_of_eq_zero h hxV (tendsto_nhds_unique h8 h5))
  · -- in the flat coordinates
    obtain ⟨j, h5⟩ := Ultrafilter.eventually_exists_iff.1 h4
    obtain ⟨p, hp⟩ := h5.choice
    obtain ⟨⟨s, z⟩, hs, hps : Tendsto p l (𝓝 (s, z))⟩ :=
      (N.chart j).isCompact_closure.ultrafilter_le_nhds (l.map p)
        (le_principal_iff.2 (hp.mono fun n hn => hn.1))
    have hZ := (N.chart j).isFlatLine
    obtain rfl : z = 0 := tendsto_nhds_unique hps.snd_nhds
      (squeeze_zero_norm' (hp.mono fun n hn => hn.2.2.2.le) hl)
    have h6 : 0 ≤ (N.chart j).length s := ge_of_tendsto
      ((hZ.contDiff.continuous.tendsto s).comp hps.fst_nhds) (hp.mono fun n hn => hn.2.2.1.le)
    have h7 : (N.chart j).toFun (s, 0) = x := tendsto_nhds_unique
      (((hZ.isFlatRegion.contMDiffOn.continuousOn.continuousAt (hZ.isFlatRegion.isOpen.mem_nhds
        ((N.chart j).closure_subset hs))).tendsto.comp hps).congr' (hp.mono fun n hn => hn.2.1)) hx
    obtain ⟨n, hn⟩ := h3.exists
    exact hn (t n) (by simpa using hη.le) x hxO (h7 ▸ mem_slice_of_mem_closure h hs h6 _)

end SeibergWitten.VortexEnd
