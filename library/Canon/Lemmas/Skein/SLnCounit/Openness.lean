/-
Drawings close to a reading of a web are drawings of webs.
-/
import Canon.Lemmas.Skein.SLnCounit.Drawing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Openness of readings of webs

Shaped drawings which are sufficiently close to a reading of a web, with velocities and framings,
are drawings of webs, and they form a convex set.  Closeness persists when the reading moves
continuously.

## Main results

* `Skein.SLnCounit.Reading.IsWeb.exists_pos_forall_isGood`: openness.
* `Skein.SLnCounit.Drawing.IsShaped.lineMap`, `Skein.SLnCounit.Reading.Near.lineMap`: convexity.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

/-! ### Auxiliary estimates -/

/-- Points near the values of a continuous map at an open condition satisfy it. -/
theorem eventually_dist_lt_mem {X F : Type*} [TopologicalSpace X] [PseudoMetricSpace F]
    {K : Set X} {f : X → F} {x₀ : X} (hf : ContinuousWithinAt f K x₀) {O : Set F} (hO : IsOpen O)
    (h : f x₀ ∈ O) :
    ∀ᶠ p : ℝ × X in 𝓝 (0, x₀), p.2 ∈ K → ∀ a, dist a (f p.2) < p.1 → a ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ h
  have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ K → f x ∈ Metric.ball (f x₀) (ε / 2) :=
    eventually_nhdsWithin_iff.1 (hf (Metric.ball_mem_nhds _ (half_pos hε)))
  rw [nhds_prod_eq]
  filter_upwards [(eventually_lt_nhds (half_pos hε)).prod_mk h1] with p hp hK a ha
  refine hball (Metric.mem_ball.2 ((dist_triangle a (f p.2) (f x₀)).trans_lt ?_))
  linarith [hp.1, Metric.mem_ball.1 (hp.2 hK)]

/-- A pair of maps, continuous within sets at two points, avoids the diagonal near two points
with different values, also after small changes. -/
theorem eventually_dist_lt_ne {F : Type*} [PseudoMetricSpace F] [T2Space F] {K : Set ℝ}
    {f g : ℝ → F} (hf : ContinuousOn f K) (hg : ContinuousOn g K) {s t : ℝ} (hs : s ∈ K)
    (ht : t ∈ K) (h : f s ≠ g t) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, s, t), p.2.1 ∈ K → p.2.2 ∈ K → ∀ a b, dist a (f p.2.1) < p.1 →
      dist b (g p.2.2) < p.1 → a ≠ b := by
  have hc : ContinuousWithinAt (fun q : ℝ × ℝ => (f q.1, g q.2)) (K ×ˢ K) (s, t) :=
    ((hf.comp continuousOn_fst fun q hq => hq.1).prodMk
      (hg.comp continuousOn_snd fun q hq => hq.2)) (s, t) ⟨hs, ht⟩
  filter_upwards [eventually_dist_lt_mem hc (O := {q | q.1 ≠ q.2})
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl h] with p hp hp1 hp2 a b ha hb
  exact hp ⟨hp1, hp2⟩ (a, b) (by rw [Prod.dist_eq]; exact max_lt ha hb)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chord of a curve with velocity near `v` is close to the multiple of `v`. -/
theorem norm_sub_sub_smul_le {f : ℝ → F} (hf : Differentiable ℝ f) {v : F} {c : ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J) (hb : ∀ s ∈ J, ‖deriv f s - v‖ ≤ c) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    ‖f t - f s - (t - s) • v‖ ≤ c * |t - s| := by
  have hd : ∀ x ∈ J, HasDerivWithinAt (fun x => f x - x • v) (deriv f x - v) J x := fun x _ =>
    (((hf x).hasDerivAt.sub ((hasDerivAt_id' x).smul_const v)).congr_deriv
      (by rw [one_smul])).hasDerivWithinAt
  have := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs ht
  rw [Real.norm_eq_abs] at this
  convert this using 2
  rw [sub_smul]
  abel

/-- A curve with velocity near a nonzero vector is injective. -/
theorem eq_of_norm_deriv_sub_le {f : ℝ → F} (hf : Differentiable ℝ f) {v : F} {c : ℝ}
    (hc : c < ‖v‖) {J : Set ℝ} (hJ : Convex ℝ J) (hb : ∀ s ∈ J, ‖deriv f s - v‖ ≤ c) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (h : f s = f t) : s = t := by
  have := norm_sub_sub_smul_le hf hJ hb hs ht
  rw [h, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at this
  by_contra hne
  have hpos : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  nlinarith [mul_lt_mul_of_pos_left hc hpos]

/-- **Two directions in general position along a third.**  If `w` is no combination of `v`, with
positive coefficient, and `f`, and `v, f` and `w, f` are independent, then the combinations
`b • w - a • v - r • f`, `a, b ≥ 0`, are bounded below by the size of their coefficients. -/
theorem exists_pos_forall_le_norm_combination {v f w : F} (hv : LinearIndependent ℝ ![v, f])
    (hw : LinearIndependent ℝ ![w, f]) (hgen : ∀ a r : ℝ, 0 < a → w ≠ a • v + r • f) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b r : ℝ, 0 ≤ a → 0 ≤ b →
      c * (a + b + |r|) ≤ ‖b • w - a • v - r • f‖ := by
  set S : Set (ℝ × ℝ × ℝ) :=
    {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.1 + q.2.1 + |q.2.2| = 1} with hS
  have hSc : IsCompact S := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))) ?_ ?_
    · exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage
        (continuous_fst.comp continuous_snd)).inter (isClosed_eq (by fun_prop) continuous_const))
    · rintro ⟨a, b, r⟩ ⟨ha, hb, he⟩
      exact ⟨ha, hb, abs_le.1 (by linarith [ha.1, hb.1])⟩
  have hne : ∀ q ∈ S, q.2.1 • w - q.1 • v - q.2.2 • f ≠ 0 := by
    rintro ⟨a, b, r⟩ ⟨ha, hb, he⟩ h0
    dsimp only at ha hb he h0
    rcases eq_or_lt_of_le hb.1 with hb0 | hb0
    · have h2 : (-a) • v + (-r) • f = 0 := by
        rw [← h0, ← hb0]
        simp [sub_eq_add_neg]
      obtain ⟨ha0, hr0⟩ := LinearIndependent.pair_iff.1 hv _ _ h2
      simp [← hb0, neg_eq_zero.1 ha0, neg_eq_zero.1 hr0] at he
    · rcases eq_or_lt_of_le ha.1 with ha0 | ha0
      · have h2 : b • w + (-r) • f = 0 := by
          rw [← h0, ← ha0]
          simp [sub_eq_add_neg]
        exact hb0.ne' (LinearIndependent.pair_iff.1 hw _ _ h2).1
      · refine hgen (a / b) (r / b) (div_pos ha0 hb0) ?_
        have h2 : b • w = a • v + r • f := by rw [← sub_eq_zero, ← h0]; abel
        rw [← inv_smul_smul₀ hb0.ne' w, h2, smul_add, smul_smul, smul_smul, div_eq_inv_mul,
          div_eq_inv_mul]
  have hSne : S.Nonempty := ⟨(1, 0, 0), by simp [hS]⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hSc.exists_isMinOn hSne
    (f := fun q : ℝ × ℝ × ℝ => ‖q.2.1 • w - q.1 • v - q.2.2 • f‖) (by fun_prop)
  refine ⟨_, norm_pos_iff.2 (hne q₀ hq₀), fun a b r ha hb => ?_⟩
  rcases (add_nonneg (add_nonneg ha hb) (abs_nonneg r)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  set N := a + b + |r|
  have hmem : (a / N, b / N, r / N) ∈ S := by
    refine ⟨⟨div_nonneg ha h0.le, (div_le_one h0).2 (by simp only [N]; linarith [abs_nonneg r])⟩,
      ⟨div_nonneg hb h0.le, (div_le_one h0).2 (by simp only [N]; linarith [abs_nonneg r])⟩, ?_⟩
    simp only [abs_div, abs_of_pos h0, ← add_div]
    exact div_self h0.ne'
  have h := mul_le_mul_of_nonneg_left (hmin hmem) h0.le
  rw [mul_comm] at h
  refine h.trans (le_of_eq ?_)
  dsimp only
  rw [← norm_smul_of_nonneg h0.le]
  congr 1
  simp only [smul_sub, smul_smul, mul_div_cancel₀ _ h0.ne']

/-- Near vectors in general position the general position persists. -/
theorem exists_pos_forall_ne_combination {v f w : F} (hv : LinearIndependent ℝ ![v, f])
    (hw : LinearIndependent ℝ ![w, f]) (hgen : ∀ a r : ℝ, 0 < a → w ≠ a • v + r • f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v' f' w' : F, dist v' v < ε → dist f' f < ε → dist w' w < ε →
      ∀ a r : ℝ, 0 < a → w' ≠ a • v' + r • f' := by
  obtain ⟨c, hc, hle⟩ := exists_pos_forall_le_norm_combination hv hw hgen
  refine ⟨c, hc, fun v' f' w' hv' hf' hw' a r ha h => ?_⟩
  rw [dist_eq_norm] at hv' hf' hw'
  have h1 := hle a 1 r ha.le zero_le_one
  have h2 : (1 : ℝ) • w - a • v - r • f = (w - w') + a • (v' - v) + r • (f' - f) := by
    rw [one_smul, h, smul_sub, smul_sub]
    abel
  rw [h2] at h1
  have h3 := norm_add₃_le (a := w - w') (b := a • (v' - v)) (c := r • (f' - f))
  rw [norm_smul, norm_smul, norm_sub_rev w, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]
    at h3
  nlinarith [mul_lt_mul_of_pos_left hv' ha, mul_le_mul_of_nonneg_left hf'.le (abs_nonneg r)]

/-! ### Periodicity -/

/-- A bound for periodic maps on one period holds everywhere. -/
theorem dist_lt_of_periodic {F : Type*} [PseudoMetricSpace F] {f g : ℝ → F}
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) {m : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, dist (f s) (g s) < m) (s : ℝ) : dist (f s) (g s) < m := by
  have ef := hf.int_mul ⌊s⌋ (Int.fract s)
  have eg := hg.int_mul ⌊s⌋ (Int.fract s)
  rw [mul_one, Int.fract_add_floor] at ef eg
  rw [ef, eg]
  exact h _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

variable {n : ℕ} {N : Net n} {γ : Reading N} {D : Drawing N} {m : ℝ}

/-- A shaped drawing near a reading is near on the whole of a loop. -/
theorem Reading.Near.loop_dist (hn : γ.Near m D) (hγ : γ.IsPlaced) (hD : D.IsShaped) (i : Fin N.loops)
    (s : ℝ) :
    dist (D.loop i s) (γ.loop i s) < m ∧ dist (deriv (D.loop i) s) (γ.loopVel i s) < m :=
  ⟨dist_lt_of_periodic (hD.placed.loop_periodic i) (hγ.loop_periodic i)
      (fun t ht => (hn.1 i t ht).1) s,
    dist_lt_of_periodic (hD.placed.loopVel_periodic i) (hγ.loopVel_periodic i)
      (fun t ht => (hn.1 i t ht).2.1) s⟩

/-- The end of an edge has its parameter in `[0, 1]`. -/
theorem endTime_mem_unit (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

/-- A parameter of an edge is the end plus its distance, inwards. -/
theorem sub_endTime_eq {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s - endTime b = (cond b (-1) 1 : ℝ) * |s - endTime b| := by
  cases b
  · simp [endTime, abs_of_nonneg hs.1]
  · simp [endTime, abs_of_nonpos (sub_nonpos.2 hs.2)]

/-! ### The local statements -/

namespace Reading.IsWeb

variable (hγ : γ.IsWeb)
include hγ

/-- The edges of a reading of a web are continuous. -/
theorem edge_continuousOn (j : Fin N.edges) : ContinuousOn (γ.edge j) (Icc 0 1) := fun s hs =>
  (hγ.edge_hasDeriv j s hs).continuousWithinAt

/-- The loops of a reading of a web are continuous. -/
theorem loop_continuousOn (i : Fin N.loops) (K : Set ℝ) : ContinuousOn (γ.loop i) K := fun s _ =>
  (hγ.loop_hasDeriv i s).continuousAt.continuousWithinAt

/-- Local injectivity of a loop of a nearby drawing, up to the period. -/
theorem eventually_loop_injective (i : Fin N.loops) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : s = t ∨ |s - t| = 1) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, s, t), ∀ D : Drawing N, D.IsShaped → γ.Near p.1 D →
      D.loop i p.2.1 = D.loop i p.2.2 → p.2.1 = p.2.2 ∨ |p.2.1 - p.2.2| = 1 := by
  obtain ⟨k, hk, hk1⟩ : ∃ k : ℤ, t = s + k ∧ |(k : ℝ)| ≤ 1 := by
    rcases h with rfl | h
    · exact ⟨0, by simp⟩
    · rcases (abs_eq zero_le_one).1 h with h | h
      · exact ⟨-1, by push_cast; linarith, by simp⟩
      · exact ⟨1, by push_cast; linarith, by simp⟩
  set v := γ.loopVel i s with hvdef
  have hv : 0 < ‖v‖ := norm_pos_iff.2 ((hγ.loop_independent i s hs).ne_zero 0)
  have hvel : ∀ᶠ u in 𝓝 s, dist (γ.loopVel i u) v < ‖v‖ / 3 :=
    Metric.tendsto_nhds.1 (hγ.loop_continuous i).continuousAt _ (by positivity)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hvel
  have hev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, s, t), dist p.1 0 < ‖v‖ / 3 ∧ dist p.2.1 s < η ∧
      dist p.2.2 t < η := by
    refine Metric.eventually_nhds_iff.2 ⟨min (‖v‖ / 3) η, lt_min (by positivity) hη, fun p hp => ?_⟩
    simp only [Prod.dist_eq, max_lt_iff, lt_min_iff] at hp
    exact ⟨hp.1.1, hp.2.2.1, hp.2.2.2⟩
  filter_upwards [hev] with ⟨μ, a, b⟩ ⟨hμ, ha, hb⟩ D hD hn he
  dsimp only at *
  rw [dist_zero_right, Real.norm_eq_abs] at hμ
  have hb' : dist (b - k) s < η := by
    rw [Real.dist_eq] at hb ⊢
    rwa [show b - k - s = b - t by rw [hk]; ring]
  have hper : D.loop i (b - k) = D.loop i b := by
    have e := Function.Periodic.sub_int_mul_eq (hD.placed.loop_periodic i) k (x := b)
    rwa [mul_one] at e
  have hD' : ∀ u ∈ Metric.ball s η, ‖deriv (D.loop i) u - v‖ ≤ 2 * ‖v‖ / 3 := fun u hu => by
    rw [← dist_eq_norm]
    linarith [dist_triangle (deriv (D.loop i) u) (γ.loopVel i u) v, le_abs_self μ,
      (hn.loop_dist hγ.toIsPlaced hD i u).2, hball (Metric.mem_ball.1 hu)]
  have key : a = b - k := eq_of_norm_deriv_sub_le ((hD.loop_contDiff i).differentiable (by simp))
    (by linarith : 2 * ‖v‖ / 3 < ‖v‖) (convex_ball s η) hD' (Metric.mem_ball.2 ha)
    (Metric.mem_ball.2 hb') (he.trans hper.symm)
  rcases eq_or_ne k 0 with rfl | hk0
  · left; simpa using key
  · right
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    rw [key, show b - k - b = -(k : ℝ) by ring, abs_neg]
    linarith

/-- Local injectivity of an edge of a nearby drawing. -/
theorem eventually_edge_injective (j : Fin N.edges) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, s, s), p.2.1 ∈ Icc (0 : ℝ) 1 → p.2.2 ∈ Icc (0 : ℝ) 1 →
      ∀ D : Drawing N, D.IsShaped → γ.Near p.1 D →
        D.edge j p.2.1 = D.edge j p.2.2 → p.2.1 = p.2.2 := by
  set v := γ.edgeVel j s with hvdef
  have hv : 0 < ‖v‖ := norm_pos_iff.2 ((hγ.edge_independent j s hs).ne_zero 0)
  have hvel : ∀ᶠ u in 𝓝 s, u ∈ Icc (0 : ℝ) 1 → dist (γ.edgeVel j u) v < ‖v‖ / 3 :=
    eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (hγ.edge_continuous j s hs) _
      (by positivity))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hvel
  have hev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, s, s), dist p.1 0 < ‖v‖ / 3 ∧ dist p.2.1 s < η ∧
      dist p.2.2 s < η := by
    refine Metric.eventually_nhds_iff.2 ⟨min (‖v‖ / 3) η, lt_min (by positivity) hη, fun p hp => ?_⟩
    simp only [Prod.dist_eq, max_lt_iff, lt_min_iff] at hp
    exact ⟨hp.1.1, hp.2.2.1, hp.2.2.2⟩
  filter_upwards [hev] with ⟨μ, a, b⟩ ⟨hμ, ha, hb⟩ ha' hb' D hD hn he
  dsimp only at *
  rw [dist_zero_right, Real.norm_eq_abs] at hμ
  refine eq_of_norm_deriv_sub_le ((hD.edge_contDiff j).differentiable (by simp))
    (by linarith : 2 * ‖v‖ / 3 < ‖v‖) ((convex_ball s η).inter (convex_Icc 0 1)) (fun u hu => ?_)
    ⟨Metric.mem_ball.2 ha, ha'⟩ ⟨Metric.mem_ball.2 hb, hb'⟩ he
  rw [← dist_eq_norm]
  linarith [dist_triangle (deriv (D.edge j) u) (γ.edgeVel j u) v, le_abs_self μ,
    (hn.2 j u hu.2).2.1, hball (Metric.mem_ball.1 hu.1) hu.2]

/-- The edges of a nearby drawing at a vertex meet only there. -/
theorem eventually_edge_vertex {x y : Fin N.edges × Bool} {v : Fin N.vertices}
    (hx : N.attach x = .inr v) (hy : N.attach y = .inr v) (hxy : x ≠ y) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, endTime x.2, endTime y.2), p.2.1 ∈ Icc (0 : ℝ) 1 →
      p.2.2 ∈ Icc (0 : ℝ) 1 → ∀ D : Drawing N, D.IsShaped → γ.Near p.1 D →
        D.edge x.1 p.2.1 = D.edge y.1 p.2.2 → p.2.1 = endTime x.2 ∧ p.2.2 = endTime y.2 := by
  have hside : x.2 = y.2 := (N.side_eq x v hx).trans (N.side_eq y v hy).symm
  have hfr : γ.frame x = γ.frame y := (hγ.joined x y v hx hy).2
  have hiw : LinearIndependent ℝ ![γ.vel y, γ.frame x] := by
    rw [hfr]; exact hγ.edge_independent _ _ (endTime_mem_unit _)
  obtain ⟨c, hc, hle⟩ := exists_pos_forall_le_norm_combination
    (v := γ.vel x) (f := γ.frame x) (w := γ.vel y)
    (hγ.edge_independent _ _ (endTime_mem_unit _)) hiw (hγ.generic x y v hx hy hxy)
  have hvel : ∀ z : Fin N.edges × Bool, ∀ᶠ u in 𝓝 (endTime z.2), u ∈ Icc (0 : ℝ) 1 →
      dist (γ.edgeVel z.1 u) (γ.vel z) < c / 4 := fun z =>
    eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1
      (hγ.edge_continuous z.1 (endTime z.2) (endTime_mem_unit _)) _ (by positivity))
  obtain ⟨η₁, hη₁, hb₁⟩ := Metric.eventually_nhds_iff.1 (hvel x)
  obtain ⟨η₂, hη₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (hvel y)
  have hev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, endTime x.2, endTime y.2), dist p.1 0 < c / 4 ∧
      dist p.2.1 (endTime x.2) < η₁ ∧ dist p.2.2 (endTime y.2) < η₂ := by
    refine Metric.eventually_nhds_iff.2 ⟨min (c / 4) (min η₁ η₂),
      lt_min (by positivity) (lt_min hη₁ hη₂), fun p hp => ?_⟩
    simp only [Prod.dist_eq, max_lt_iff, lt_min_iff] at hp
    exact ⟨hp.1.1, hp.2.1.2.1, hp.2.2.2.2⟩
  filter_upwards [hev] with ⟨μ, a, b⟩ ⟨hμ, ha, hb⟩ ha' hb' D hD hn he
  dsimp only at *
  rw [dist_zero_right, Real.norm_eq_abs] at hμ
  have est : ∀ (z : Fin N.edges × Bool) (η u : ℝ), 0 < η →
      (∀ ⦃w⦄, dist w (endTime z.2) < η → w ∈ Icc (0 : ℝ) 1 →
        dist (γ.edgeVel z.1 w) (γ.vel z) < c / 4) →
      dist u (endTime z.2) < η → u ∈ Icc (0 : ℝ) 1 →
      ‖D.edge z.1 u - D.reading.pos z - (u - endTime z.2) • γ.vel z‖ ≤
        c / 2 * |u - endTime z.2| := by
    intro z η u hη hbz hu hu'
    refine norm_sub_sub_smul_le ((hD.edge_contDiff z.1).differentiable (by simp))
      ((convex_ball (endTime z.2) η).inter (convex_Icc 0 1)) (fun w hw => ?_)
      ⟨Metric.mem_ball_self hη, endTime_mem_unit _⟩ ⟨Metric.mem_ball.2 hu, hu'⟩
    rw [← dist_eq_norm]
    linarith [dist_triangle (deriv (D.edge z.1) w) (γ.edgeVel z.1 w) (γ.vel z), le_abs_self μ,
      (hn.2 z.1 w hw.2).2.1, hbz (Metric.mem_ball.1 hw.1) hw.2]
  have e₁ := est x η₁ a hη₁ hb₁ ha ha'
  have e₂ := est y η₂ b hη₂ hb₂ hb hb'
  rw [he, (hD.placed.joined x y v hx hy).1] at e₁
  set σ : ℝ := cond x.2 (-1) 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; cases x.2 <;> simp
  have hA : a - endTime x.2 = σ * |a - endTime x.2| := sub_endTime_eq ha'
  have hB : b - endTime y.2 = σ * |b - endTime y.2| := by rw [hσ, hside]; exact sub_endTime_eq hb'
  have h1 := hle |a - endTime x.2| |b - endTime y.2| 0 (abs_nonneg _) (abs_nonneg _)
  have h2 : ‖(b - endTime y.2) • γ.vel y - (a - endTime x.2) • γ.vel x‖ =
      ‖|b - endTime y.2| • γ.vel y - |a - endTime x.2| • γ.vel x‖ := by
    conv_lhs => rw [hA, hB, ← smul_smul, ← smul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, hσ1,
      one_mul]
  have h3 := norm_sub_le
    (D.edge y.1 b - D.reading.pos y - (a - endTime x.2) • γ.vel x)
    (D.edge y.1 b - D.reading.pos y - (b - endTime y.2) • γ.vel y)
  rw [show D.edge y.1 b - D.reading.pos y - (a - endTime x.2) • γ.vel x -
      (D.edge y.1 b - D.reading.pos y - (b - endTime y.2) • γ.vel y) =
      (b - endTime y.2) • γ.vel y - (a - endTime x.2) • γ.vel x by abel, h2] at h3
  simp only [zero_smul, sub_zero, abs_zero, add_zero] at h1
  have hA0 : |a - endTime x.2| = 0 ∧ |b - endTime y.2| = 0 := by
    constructor <;> nlinarith [abs_nonneg (a - endTime x.2), abs_nonneg (b - endTime y.2)]
  exact ⟨sub_eq_zero.1 (abs_eq_zero.1 hA0.1), sub_eq_zero.1 (abs_eq_zero.1 hA0.2)⟩

/-! ### Openness -/

/-- **Openness.**  Shaped drawings sufficiently close to a reading of a web are drawings of
webs. -/
theorem exists_pos_forall_isGood :
    ∃ m > (0 : ℝ), ∀ D : Drawing N, γ.Near m D → D.IsShaped → D.IsGood := by
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hcube : IsOpen openCube :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).inter
        (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
  have hLI : IsOpen {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | LinearIndependent ℝ ![q.1, q.2]} :=
    (isOpen_setOfPred_linearIndependent (ι := Fin 2) (𝕜 := ℝ) (E := ℝ × ℝ × ℝ)).preimage
      (f := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => ![q.1, q.2]) (continuous_pi fun k => by
        fin_cases k
        exacts [continuous_fst, continuous_snd])
  -- one curve
  have hone : ∀ (f : ℝ → ℝ × ℝ × ℝ) (fv ff : ℝ → ℝ × ℝ × ℝ), ContinuousOn f (Icc 0 1) →
      ContinuousOn fv (Icc 0 1) → ContinuousOn ff (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, f s ∈ openCube) →
      (∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![fv s, ff s]) →
      ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b c, dist a (f s) < μ → dist b (fv s) < μ →
        dist c (ff s) < μ → a ∈ openCube ∧ LinearIndependent ℝ ![b, c] := by
    intro f fv ff hf hfv hff hmem hind
    refine (hI.eventually_forall_of_forall_eventually (P := fun μ s => s ∈ Icc (0 : ℝ) 1 →
      ∀ a b c, dist a (f s) < μ → dist b (fv s) < μ → dist c (ff s) < μ →
        a ∈ openCube ∧ LinearIndependent ℝ ![b, c]) fun s hs => ?_).mono fun μ h s hs => h s hs hs
    filter_upwards [eventually_dist_lt_mem (hf s hs) hcube (hmem s hs),
      eventually_dist_lt_mem ((hfv.prodMk hff) s hs) hLI (hind s hs)] with p h1 h2 hp a b c ha hb hc
    exact ⟨h1 hp a ha, h2 hp (b, c) (by rw [Prod.dist_eq]; exact max_lt hb hc)⟩
  have hpair : ∀ (P : ℝ → ℝ → ℝ → Prop), (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, s, t), p.2.1 ∈ Icc (0 : ℝ) 1 → p.2.2 ∈ Icc (0 : ℝ) 1 →
        P p.1 p.2.1 p.2.2) →
      ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, P μ s t := fun P h =>
    ((hI.prod hI).eventually_forall_of_forall_eventually (P := fun μ q => q.1 ∈ Icc (0 : ℝ) 1 →
      q.2 ∈ Icc (0 : ℝ) 1 → P μ q.1 q.2) fun q hq => h q.1 hq.1 q.2 hq.2).mono
        fun μ hμ s hs t ht => hμ (s, t) ⟨hs, ht⟩ hs ht
  have hloop : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b c, dist a (γ.loop i s) < μ →
      dist b (γ.loopVel i s) < μ → dist c (γ.loopFraming i s) < μ →
        a ∈ openCube ∧ LinearIndependent ℝ ![b, c] :=
    eventually_all.2 fun i => hone _ _ _ (hγ.loop_continuousOn i _)
      (hγ.loop_continuous i).continuousOn (hγ.loopFraming_continuous i).continuousOn
      (hγ.loop_mem i) (hγ.loop_independent i)
  have hedge : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b c, dist a (γ.edge j s) < μ →
      dist b (γ.edgeVel j s) < μ → dist c (γ.edgeFraming j s) < μ →
        a ∈ openCube ∧ LinearIndependent ℝ ![b, c] :=
    eventually_all.2 fun j => hone _ _ _ (hγ.edge_continuousOn j) (hγ.edge_continuous j)
      (hγ.edgeFraming_continuous j) (hγ.edge_mem j) (hγ.edge_independent j)
  have hll : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i i', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ D : Drawing N, D.IsShaped → γ.Near μ D → D.loop i s = D.loop i' t →
        i = i' ∧ (s = t ∨ |s - t| = 1) := by
    refine eventually_all.2 fun i => eventually_all.2 fun i' => hpair _ fun s hs t ht => ?_
    by_cases h : γ.loop i s = γ.loop i' t
    · obtain ⟨rfl, hst⟩ := hγ.loop_injective i i' s hs t ht h
      filter_upwards [hγ.eventually_loop_injective i hs ht hst] with p hp _ _ D hD hn he
      exact ⟨rfl, hp D hD hn he⟩
    · filter_upwards [eventually_dist_lt_ne (hγ.loop_continuousOn i _) (hγ.loop_continuousOn i' _)
        hs ht h] with p hp h1 h2 D _ hn he
      exact absurd he (hp h1 h2 _ _ (hn.1 i _ h1).1 (hn.1 i' _ h2).1)
  have hle : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ D : Drawing N, γ.Near μ D → D.loop i s ≠ D.edge j t := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => hpair _ fun s hs t ht => ?_
    filter_upwards [eventually_dist_lt_ne (hγ.loop_continuousOn i _) (hγ.edge_continuousOn j)
      hs ht (hγ.loop_edge i j s hs t ht)] with p hp h1 h2 D hn
    exact hp h1 h2 _ _ (hn.1 i _ h1).1 (hn.2 j _ h2).1
  have hee : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ j j', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ D : Drawing N, D.IsShaped → γ.Near μ D → D.edge j s = D.edge j' t → (j = j' ∧ s = t) ∨
        ∃ e e' v, s = endTime e ∧ t = endTime e' ∧ N.attach (j, e) = .inr v ∧
          N.attach (j', e') = .inr v := by
    refine eventually_all.2 fun j => eventually_all.2 fun j' => hpair _ fun s hs t ht => ?_
    by_cases hsame : j = j' ∧ s = t
    · obtain ⟨rfl, rfl⟩ := hsame
      filter_upwards [hγ.eventually_edge_injective j hs] with p hp h1 h2 D hD hn he
      exact Or.inl ⟨rfl, hp h1 h2 D hD hn he⟩
    by_cases h : γ.edge j s = γ.edge j' t
    · obtain ⟨e, e', v, rfl, rfl, hx, hy⟩ := (hγ.edge_injective j j' s hs t ht h).resolve_left hsame
      have hne : ((j, e) : Fin N.edges × Bool) ≠ (j', e') := fun he => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he
        exact hsame ⟨rfl, rfl⟩
      filter_upwards [hγ.eventually_edge_vertex hx hy hne] with p hp h1 h2 D hD hn he
      obtain ⟨q1, q2⟩ := hp h1 h2 D hD hn he
      exact Or.inr ⟨e, e', v, q1, q2, hx, hy⟩
    · filter_upwards [eventually_dist_lt_ne (hγ.edge_continuousOn j) (hγ.edge_continuousOn j')
        hs ht h] with p hp h1 h2 D _ hn he
      exact absurd he (hp h1 h2 _ _ (hn.2 j _ h1).1 (hn.2 j' _ h2).1)
  have hgen : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ x y : Fin N.edges × Bool, ∀ v, N.attach x = .inr v →
      N.attach y = .inr v → x ≠ y → ∀ b f b', dist b (γ.vel x) < μ → dist f (γ.frame x) < μ →
        dist b' (γ.vel y) < μ → ∀ a r : ℝ, 0 < a → b' ≠ a • b + r • f := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun v => ?_
    by_cases h : N.attach x = .inr v ∧ N.attach y = .inr v ∧ x ≠ y
    · obtain ⟨hx, hy, hxy⟩ := h
      have hiw : LinearIndependent ℝ ![γ.vel y, γ.frame x] := by
        rw [(hγ.joined x y v hx hy).2]; exact hγ.edge_independent _ _ (endTime_mem_unit _)
      obtain ⟨ε, hε, hne⟩ := exists_pos_forall_ne_combination
        (v := γ.vel x) (f := γ.frame x) (w := γ.vel y)
        (hγ.edge_independent _ _ (endTime_mem_unit _)) hiw (hγ.generic x y v hx hy hxy)
      filter_upwards [eventually_lt_nhds hε] with μ hμ _ _ _ b f b' hb hf hb'
      exact hne b f b' (hb.trans hμ) (hf.trans hμ) (hb'.trans hμ)
    · exact Eventually.of_forall fun μ hx hy hxy => absurd ⟨hx, hy, hxy⟩ h
  have hord : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ i i' : Fin N.ends, i < i' → ∀ a b,
      dist a (γ.pos (N.freeEnd i)) < μ → dist b (γ.pos (N.freeEnd i')) < μ → a.1 < b.1 := by
    refine eventually_all.2 fun i => eventually_all.2 fun i' => ?_
    by_cases h : i < i'
    · have hd : 0 < (γ.pos (N.freeEnd i')).1 - (γ.pos (N.freeEnd i)).1 :=
        sub_pos.2 (hγ.end_order h)
      filter_upwards [eventually_lt_nhds (half_pos hd)] with μ hμ _ a b ha hb
      have h1 := (le_max_left _ _).trans_lt (Prod.dist_eq.symm.trans_lt ha)
      have h2 := (le_max_left _ _).trans_lt (Prod.dist_eq.symm.trans_lt hb)
      rw [Real.dist_eq] at h1 h2
      linarith [(abs_lt.1 h1).2, (abs_lt.1 h2).1]
    · exact Eventually.of_forall fun μ hii => absurd hii h
  obtain ⟨m, hm, hmpos⟩ := ((((hloop.and hedge).and (hll.and hle)).and ((hee.and hgen).and hord)
    ).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
  obtain ⟨⟨⟨kl, ke⟩, kll, kle⟩, ⟨kee, kgen⟩, kord⟩ := hm
  refine ⟨m, hmpos, fun D hn hD => { toIsShaped := hD, embedded := ?_ }⟩
  exact
    { loop_mem := fun i s hs => (kl i s hs _ _ _ (hn.1 i s hs).1 (hn.1 i s hs).2.1
        (hn.1 i s hs).2.2).1
      edge_mem := fun j s hs => (ke j s hs _ _ _ (hn.2 j s hs).1 (hn.2 j s hs).2.1
        (hn.2 j s hs).2.2).1
      loop_independent := fun i s hs => (kl i s hs _ _ _ (hn.1 i s hs).1 (hn.1 i s hs).2.1
        (hn.1 i s hs).2.2).2
      edge_independent := fun j s hs => (ke j s hs _ _ _ (hn.2 j s hs).1 (hn.2 j s hs).2.1
        (hn.2 j s hs).2.2).2
      loop_injective := fun i i' s hs t ht he => kll i i' s hs t ht D hD hn he
      loop_edge := fun i j s hs t ht => kle i j s hs t ht D hn
      edge_injective := fun j j' s hs t ht he => kee j j' s hs t ht D hD hn he
      generic := fun x y v hx hy hxy => kgen x y v hx hy hxy _ _ _
        (hn.2 x.1 _ (endTime_mem_unit _)).2.1 (hn.2 x.1 _ (endTime_mem_unit _)).2.2
        (hn.2 y.1 _ (endTime_mem_unit _)).2.1
      end_order := fun i i' h => kord i i' h _ _ (hn.2 _ _ (endTime_mem_unit _)).1
        (hn.2 _ _ (endTime_mem_unit _)).1 }

end Reading.IsWeb

/-! ### Convexity -/

/-- The pointwise combination of two drawings. -/
def Drawing.lineMap (D D' : Drawing N) (t : ℝ) : Drawing N where
  loop i s := (1 - t) • D.loop i s + t • D'.loop i s
  loopFraming i s := (1 - t) • D.loopFraming i s + t • D'.loopFraming i s
  edge j s := (1 - t) • D.edge j s + t • D'.edge j s
  edgeFraming j s := (1 - t) • D.edgeFraming j s + t • D'.edgeFraming j s

/-- The combination at `0` is the first drawing. -/
theorem Drawing.lineMap_zero (D D' : Drawing N) : D.lineMap D' 0 = D := by
  cases D
  simp [Drawing.lineMap]

/-- The combination at `1` is the second drawing. -/
theorem Drawing.lineMap_one (D D' : Drawing N) : D.lineMap D' 1 = D' := by
  cases D'
  simp [Drawing.lineMap]

/-- The velocity of a combination of two smooth curves. -/
theorem deriv_combination {f g : ℝ → F} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a b s : ℝ) : deriv (fun u => a • f u + b • g u) s = a • deriv f s + b • deriv g s :=
  (((hf s).hasDerivAt.const_smul a).add ((hg s).hasDerivAt.const_smul b)).deriv

/-- The velocities of the edges of a combination. -/
theorem Drawing.edgeVel_lineMap {D D' : Drawing N} (hD : D.IsSmooth) (hD' : D'.IsSmooth) (t : ℝ)
    (j : Fin N.edges) (s : ℝ) : (D.lineMap D' t).reading.edgeVel j s =
      (1 - t) • D.reading.edgeVel j s + t • D'.reading.edgeVel j s :=
  deriv_combination ((hD.edge_contDiff j).differentiable (by simp))
    ((hD'.edge_contDiff j).differentiable (by simp)) _ _ _

/-- The velocities of the loops of a combination. -/
theorem Drawing.loopVel_lineMap {D D' : Drawing N} (hD : D.IsSmooth) (hD' : D'.IsSmooth) (t : ℝ)
    (i : Fin N.loops) (s : ℝ) : (D.lineMap D' t).reading.loopVel i s =
      (1 - t) • D.reading.loopVel i s + t • D'.reading.loopVel i s :=
  deriv_combination ((hD.loop_contDiff i).differentiable (by simp))
    ((hD'.loop_contDiff i).differentiable (by simp)) _ _ _

/-- A combination of two numbers below a bound is below it. -/
theorem combination_lt {a b c t : ℝ} (ha : a < c) (hb : b < c) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * a + t * b < c := by
  simpa using (convex_Iio c) (mem_Iio.2 ha) (mem_Iio.2 hb) (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)

/-- A combination of two positive numbers is positive. -/
theorem combination_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1 - t) * a + t * b := by
  simpa using (convex_Ioi (0 : ℝ)) (mem_Ioi.2 ha) (mem_Ioi.2 hb) (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)

/-- **Shaped drawings form a convex set.** -/
theorem Drawing.IsShaped.lineMap {D D' : Drawing N} (hD : D.IsShaped) (hD' : D'.IsShaped) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (D.lineMap D' t).IsShaped where
  loop_contDiff i :=
    ((hD.loop_contDiff i).const_smul _).add ((hD'.loop_contDiff i).const_smul _)
  loopFraming_contDiff i :=
    ((hD.loopFraming_contDiff i).const_smul _).add ((hD'.loopFraming_contDiff i).const_smul _)
  edge_contDiff j :=
    ((hD.edge_contDiff j).const_smul _).add ((hD'.edge_contDiff j).const_smul _)
  edgeFraming_contDiff j :=
    ((hD.edgeFraming_contDiff j).const_smul _).add ((hD'.edgeFraming_contDiff j).const_smul _)
  placed :=
    { loop_periodic := fun i s => by
        simp only [Drawing.reading, Drawing.lineMap]
        exact congrArg₂ (fun x y => (1 - t) • x + t • y) (hD.placed.loop_periodic i s)
          (hD'.placed.loop_periodic i s)
      loopVel_periodic := fun i s => by
        rw [Drawing.loopVel_lineMap hD.toIsSmooth hD'.toIsSmooth,
          Drawing.loopVel_lineMap hD.toIsSmooth hD'.toIsSmooth, hD.placed.loopVel_periodic i s,
          hD'.placed.loopVel_periodic i s]
      loopFraming_periodic := fun i s => by
        simp only [Drawing.reading, Drawing.lineMap]
        exact congrArg₂ (fun x y => (1 - t) • x + t • y) (hD.placed.loopFraming_periodic i s)
          (hD'.placed.loopFraming_periodic i s)
      joined := fun x y v hx hy =>
        ⟨congrArg₂ (fun p q => (1 - t) • p + t • q) (hD.placed.joined x y v hx hy).1
            (hD'.placed.joined x y v hx hy).1,
          congrArg₂ (fun p q => (1 - t) • p + t • q) (hD.placed.joined x y v hx hy).2
            (hD'.placed.joined x y v hx hy).2⟩
      end_level := fun i => by
        show (1 - t) * (D.reading.pos (N.freeEnd i)).2.2 +
          t * (D'.reading.pos (N.freeEnd i)).2.2 = 1 / 2
        rw [hD.placed.end_level i, hD'.placed.end_level i]
        ring
      end_framing := fun i => by
        obtain ⟨r, hr, e⟩ := hD.placed.end_framing i
        obtain ⟨r', hr', e'⟩ := hD'.placed.end_framing i
        refine ⟨(1 - t) * r + t * r', combination_pos hr hr' ht, ?_⟩
        show (1 - t) • D.reading.frame (N.freeEnd i) + t • D'.reading.frame (N.freeEnd i) = _
        rw [e, e']
        simp
      loop_below := fun i s hs =>
        combination_lt (hD.placed.loop_below i s hs) (hD'.placed.loop_below i s hs) ht
      edge_below := fun j s hs h =>
        combination_lt (hD.placed.edge_below j s hs h) (hD'.placed.edge_below j s hs h) ht }
  straight := by
    obtain ⟨δ, hδ, h⟩ := hD.straight
    obtain ⟨δ', hδ', h'⟩ := hD'.straight
    refine ⟨min δ δ', lt_min hδ hδ', fun x s hs => ?_⟩
    obtain ⟨e₁, e₂⟩ := h x s (hs.trans (min_le_left _ _))
    obtain ⟨e₁', e₂'⟩ := h' x s (hs.trans (min_le_right _ _))
    constructor
    · show (1 - t) • D.edge x.1 s + t • D'.edge x.1 s =
        ((1 - t) • D.reading.pos x + t • D'.reading.pos x) +
          (s - endTime x.2) • (D.lineMap D' t).reading.edgeVel x.1 (endTime x.2)
      rw [e₁, e₁', Drawing.edgeVel_lineMap hD.toIsSmooth hD'.toIsSmooth]
      simp only [Reading.vel]
      module
    · show (1 - t) • D.edgeFraming x.1 s + t • D'.edgeFraming x.1 s = _
      rw [e₂, e₂']
      rfl
  end_outward i := by
    show 0 < outward (N.freeEnd i).2 *
      ((D.lineMap D' t).reading.edgeVel (N.freeEnd i).1 (endTime (N.freeEnd i).2)).2.2
    rw [Drawing.edgeVel_lineMap hD.toIsSmooth hD'.toIsSmooth]
    have := combination_pos (hD.end_outward i) (hD'.end_outward i) ht
    simp only [Reading.vel] at this
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith

/-- **The drawings close to a reading form a convex set.** -/
theorem Reading.Near.lineMap {D' : Drawing N} (hn : γ.Near m D) (hn' : γ.Near m D')
    (hD : D.IsSmooth) (hD' : D'.IsSmooth) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ.Near m (D.lineMap D' t) := by
  have key : ∀ {a b c : ℝ × ℝ × ℝ}, dist a c < m → dist b c < m →
      dist ((1 - t) • a + t • b) c < m := fun ha hb =>
    Metric.mem_ball.1 ((convex_ball _ m) (Metric.mem_ball.2 ha) (Metric.mem_ball.2 hb)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t))
  refine ⟨fun i s hs => ⟨key (hn.1 i s hs).1 (hn'.1 i s hs).1, ?_,
      key (hn.1 i s hs).2.2 (hn'.1 i s hs).2.2⟩,
    fun j s hs => ⟨key (hn.2 j s hs).1 (hn'.2 j s hs).1, ?_,
      key (hn.2 j s hs).2.2 (hn'.2 j s hs).2.2⟩⟩
  · show dist ((D.lineMap D' t).reading.loopVel i s) _ < m
    rw [Drawing.loopVel_lineMap hD hD']
    exact key (hn.1 i s hs).2.1 (hn'.1 i s hs).2.1
  · show dist ((D.lineMap D' t).reading.edgeVel j s) _ < m
    rw [Drawing.edgeVel_lineMap hD hD']
    exact key (hn.2 j s hs).2.1 (hn'.2 j s hs).2.1

/-! ### Families of readings -/

variable {U : Type*} [TopologicalSpace U]

/-- A family of readings in which the points, velocities and framings depend continuously on the
parameter of the family and that of the curves together. -/
structure Reading.IsContinuousFamily (γ : U → Reading N) (W : Set U) : Prop where
  loop : ∀ i, ContinuousOn (fun p : U × ℝ => (γ p.1).loop i p.2) (W ×ˢ Icc 0 1)
  loopVel : ∀ i, ContinuousOn (fun p : U × ℝ => (γ p.1).loopVel i p.2) (W ×ˢ Icc 0 1)
  loopFraming : ∀ i, ContinuousOn (fun p : U × ℝ => (γ p.1).loopFraming i p.2) (W ×ˢ Icc 0 1)
  edge : ∀ j, ContinuousOn (fun p : U × ℝ => (γ p.1).edge j p.2) (W ×ˢ Icc 0 1)
  edgeVel : ∀ j, ContinuousOn (fun p : U × ℝ => (γ p.1).edgeVel j p.2) (W ×ˢ Icc 0 1)
  edgeFraming : ∀ j, ContinuousOn (fun p : U × ℝ => (γ p.1).edgeFraming j p.2) (W ×ˢ Icc 0 1)

/-- Closeness to a continuous family of maps of `[0, 1]` persists near a parameter. -/
theorem eventually_forall_dist_lt {E : Type*} [PseudoMetricSpace E] {g : U × ℝ → E}
    {W : Set U} {u₀ : U} (hg : ContinuousOn g (W ×ˢ Icc 0 1)) (hu₀ : u₀ ∈ W) {d : ℝ → E}
    (hd : ContinuousOn d (Icc 0 1)) {μ : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, dist (d s) (g (u₀, s)) < μ) :
    ∀ᶠ u in 𝓝[W] u₀, ∀ s ∈ Icc (0 : ℝ) 1, dist (d s) (g (u, s)) < μ := by
  have hc : ContinuousOn (fun p : U × ℝ => dist (d p.2) (g p)) (W ×ˢ Icc 0 1) :=
    continuous_dist.comp_continuousOn
      ((hd.comp continuousOn_snd fun (p : U × ℝ) (hp : p ∈ W ×ˢ Icc 0 1) => hp.2).prodMk hg)
  refine eventually_nhdsWithin_iff.2 ((isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun u s => u ∈ W → s ∈ Icc (0 : ℝ) 1 → dist (d s) (g (u, s)) < μ) fun s hs => ?_).mono
      fun u hu hW s hs => hu s hs hW hs)
  filter_upwards [eventually_nhdsWithin_iff.1
    ((hc (u₀, s) ⟨hu₀, hs⟩).eventually_lt_const (h s hs))] with p hp h1 h2
  exact hp ⟨h1, h2⟩

/-- Closeness of a smooth drawing persists when the reading moves continuously. -/
theorem Reading.Near.eventually {γ : U → Reading N} {W : Set U} {u₀ : U}
    (hγ : Reading.IsContinuousFamily γ W) (hu₀ : u₀ ∈ W) (hD : D.IsSmooth)
    (hn : (γ u₀).Near m D) : ∀ᶠ u in 𝓝[W] u₀, (γ u).Near m D := by
  refine Filter.Eventually.and (eventually_all.2 fun i => ?_) (eventually_all.2 fun j => ?_)
  · filter_upwards [
      eventually_forall_dist_lt (hγ.loop i) hu₀ (hD.loop_contDiff i).continuous.continuousOn
        fun s hs => (hn.1 i s hs).1,
      eventually_forall_dist_lt (hγ.loopVel i) hu₀
        ((hD.loop_contDiff i).continuous_deriv (by simp)).continuousOn
        fun s hs => (hn.1 i s hs).2.1,
      eventually_forall_dist_lt (hγ.loopFraming i) hu₀
        (hD.loopFraming_contDiff i).continuous.continuousOn fun s hs => (hn.1 i s hs).2.2]
      with u h1 h2 h3 s hs using ⟨h1 s hs, h2 s hs, h3 s hs⟩
  · filter_upwards [
      eventually_forall_dist_lt (hγ.edge j) hu₀ (hD.edge_contDiff j).continuous.continuousOn
        fun s hs => (hn.2 j s hs).1,
      eventually_forall_dist_lt (hγ.edgeVel j) hu₀
        ((hD.edge_contDiff j).continuous_deriv (by simp)).continuousOn
        fun s hs => (hn.2 j s hs).2.1,
      eventually_forall_dist_lt (hγ.edgeFraming j) hu₀
        (hD.edgeFraming_contDiff j).continuous.continuousOn fun s hs => (hn.2 j s hs).2.2]
      with u h1 h2 h3 s hs using ⟨h1 s hs, h2 s hs, h3 s hs⟩

/-- A drawing close to a reading near `γ u₀` is close to `γ u₀`. -/
theorem Reading.eventually_near_of_near {γ : U → Reading N} {W : Set U} {u₀ : U}
    (hγ : Reading.IsContinuousFamily γ W) (hu₀ : u₀ ∈ W) {μ : ℝ} (hμ : m < μ) :
    ∀ᶠ u in 𝓝[W] u₀, ∀ D : Drawing N, (γ u).Near m D → (γ u₀).Near μ D := by
  have key : ∀ {g : U × ℝ → ℝ × ℝ × ℝ}, ContinuousOn g (W ×ˢ Icc 0 1) →
      ∀ᶠ u in 𝓝[W] u₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, dist a (g (u, s)) < m →
        dist a (g (u₀, s)) < μ := by
    intro g hg
    filter_upwards [eventually_forall_dist_lt hg hu₀ (d := fun s => g (u₀, s))
      (hg.comp (f := fun s : ℝ => (u₀, s)) (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hu₀, hs⟩) (μ := μ - m) fun s _ => by rw [dist_self]; linarith]
      with u hu s hs a ha
    linarith [dist_triangle a (g (u, s)) (g (u₀, s)), hu s hs, dist_comm (g (u, s)) (g (u₀, s))]
  filter_upwards [eventually_all.2 fun i => key (hγ.loop i),
    eventually_all.2 fun i => key (hγ.loopVel i), eventually_all.2 fun i => key (hγ.loopFraming i),
    eventually_all.2 fun j => key (hγ.edge j), eventually_all.2 fun j => key (hγ.edgeVel j),
    eventually_all.2 fun j => key (hγ.edgeFraming j)] with u h1 h2 h3 h4 h5 h6 D hn
  exact ⟨fun i s hs => ⟨h1 i s hs _ (hn.1 i s hs).1, h2 i s hs _ (hn.1 i s hs).2.1,
      h3 i s hs _ (hn.1 i s hs).2.2⟩,
    fun j s hs => ⟨h4 j s hs _ (hn.2 j s hs).1, h5 j s hs _ (hn.2 j s hs).2.1,
      h6 j s hs _ (hn.2 j s hs).2.2⟩⟩

end Skein.SLnCounit
