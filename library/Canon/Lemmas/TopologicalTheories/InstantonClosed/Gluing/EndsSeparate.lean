/-
Half-lines of glued solutions leave the compact sets and are separated.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Sequences

/-!
# Glued ends, up to gauge

Far out along a half-line of glued solutions the gauge classes on a half-line of times are those
of one piece.  Where that piece has another end than the solutions, the half-line leaves every
compact set of solutions.  Two half-lines which meet far out have the same pieces: the classes of
the solutions agree, and those of the trajectories agree up to a translation.

* `FarTopology.InstantonClosed.pathForm`: the connection at a time of a continuous path.
* `FarTopology.InstantonClosed.eventually_notMem_of_end_ne`: leaving the compact sets.
* `FarTopology.InstantonClosed.exists_translate_eq`: equal classes up to translation.
* `FarTopology.InstantonClosed.exists_disjoint_of_ne`,
  `FarTopology.InstantonClosed.exists_disjoint_of_not_translate`: different pieces give disjoint
  ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- Two paths which agree, in the limit, after translations by `d n` on half-lines bounded above,
and tend at `-∞` to one point without being constant there, are translates of each other. -/
theorem exists_translate_eq {Y : Type*} [MetricSpace Y] {p p' : ℝ → Y} {q : Y} {d : ℕ → ℝ}
    (hp' : Continuous p') (hq : Tendsto p atBot (𝓝 q))
    (hq' : Tendsto p' atBot (𝓝 q)) (hne : ∃ t, p t ≠ q) (hne' : ∃ t, p' t ≠ q)
    (hd : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ K, t + d n ≤ K →
      dist (p t) (p' (t + d n)) ≤ ε) :
    ∃ c, ∀ t, p t = p' (t + c) := by
  by_cases hB : ∃ C, ∃ᶠ n in atTop, |d n| ≤ C
  · obtain ⟨C, hC⟩ := hB
    obtain ⟨c, -, φ, hφ, hc⟩ := isCompact_Icc.tendsto_subseq' (s := Icc (-C) C)
      (hC.mono fun n hn => abs_le.1 hn)
    refine ⟨c, fun t => eq_of_dist_eq_zero ?_⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
    have h1 := (hφ.tendsto_atTop.eventually (hd (max t (t + c + 1)) (ε / 2) (half_pos hε))).and
      (hc.eventually (Iio_mem_nhds (lt_add_one c)))
    have h2 : Tendsto (fun n => p' (t + d (φ n))) atTop (𝓝 (p' (t + c))) :=
      (hp'.tendsto _).comp (hc.const_add t)
    obtain ⟨n, ⟨hn, hlt⟩, hn'⟩ :=
      (h1.and (h2.eventually (Metric.closedBall_mem_nhds _ (half_pos hε)))).exists
    have h3 := hn t (le_max_left _ _) (le_max_of_le_right (by simp at hlt ⊢; linarith))
    linarith [dist_triangle (p t) (p' (t + d (φ n))) (p' (t + c)), Metric.mem_closedBall.1 hn']
  exfalso
  push Not at hB
  by_cases hlow : ∃ᶠ n in atTop, d n < 0
  · obtain ⟨t, ht⟩ := hne
    refine ht (eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      dist_nonneg))
    obtain ⟨s₀, hs₀⟩ := eventually_atBot.1
      (hq'.eventually (Metric.closedBall_mem_nhds q (half_pos hε)))
    obtain ⟨n, hn0, hn, hbig⟩ := (hlow.and_eventually
      ((hd t (ε / 2) (half_pos hε)).and (hB (|t - s₀|)))).exists
    rw [abs_of_neg hn0] at hbig
    have h1 := hn t le_rfl (by linarith)
    have h2 := Metric.mem_closedBall.1 (hs₀ (t + d n) (by linarith [le_abs_self (t - s₀)]))
    linarith [dist_triangle (p t) (p' (t + d n)) q]
  · obtain ⟨t, ht⟩ := hne'
    refine ht (eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      dist_nonneg))
    obtain ⟨s₀, hs₀⟩ := eventually_atBot.1
      (hq.eventually (Metric.closedBall_mem_nhds q (half_pos hε)))
    obtain ⟨n, hn0, hn, hbig⟩ :=
      ((not_frequently.1 hlow).and ((hd t (ε / 2) (half_pos hε)).and (hB (|t - s₀|)))).exists
    rw [abs_of_nonneg (not_lt.1 hn0)] at hbig
    have h1 := hn (t - d n) (by linarith [not_lt.1 hn0]) (by linarith)
    have h2 := Metric.mem_closedBall.1 (hs₀ (t - d n) (by linarith [le_abs_self (t - s₀)]))
    rw [sub_add_cancel] at h1
    linarith [dist_triangle_left (p' t) q (p (t - d n))]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The connection at a time of a continuous path of coefficients. -/
def pathForm (F : C(ℝ × M, Fin 3 → ℍ[ℝ])) (t : ℝ) : Form M :=
  fun a x => F (t, x) a

variable [CompactSpace M]

/-- The gauge class at a time depends continuously on the path. -/
theorem continuous_point_pathForm {X : Set C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hX : ∀ F ∈ X, ∀ t, IsConnection (pathForm F t)) (t : ℝ) :
    Continuous fun F : X => GaugeSpace.point (e := f) (pathForm F.1 t) (hX F.1 F.2 t) := by
  refine continuous_iff_continuousAt.2 fun F => ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    ((continuous_subtype_val (p := (· ∈ X))).tendsto F))
    ({t} ×ˢ univ) (isCompact_singleton.prod isCompact_univ)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε)] with G hG
  refine lt_of_le_of_lt (GaugeSpace.dist_point_le _ _ (half_pos hε).le fun a x => ?_)
    (half_lt_self hε)
  have h1 := (hG (t, x) ⟨rfl, mem_univ _⟩).le
  rw [dist_comm, dist_eq_norm] at h1
  exact (norm_le_pi_norm (G.1 (t, x) - F.1 (t, x)) a).trans h1

/-- **The half-line leaves the compact sets.**  Let the paths of `X` have the class `q` at an end
`l`, and let the classes on a set of times of `l` tend along the half-line to those of a piece
with another class at that end. -/
theorem eventually_notMem_of_end_ne {X : Set C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hX : ∀ F ∈ X, ∀ t, IsConnection (pathForm F t)) {l : Filter ℝ} [l.NeBot] {S : Set ℝ}
    (hS : S ∈ l) {q q' : SeparationQuotient (GaugeSpace f)}
    (hend : ∀ F : X, Tendsto (fun t => GaugeSpace.point (e := f) (pathForm F.1 t) (hX F.1 F.2 t))
      l (𝓝 q))
    (E : ℝ → X) {p : ℝ → SeparationQuotient (GaugeSpace f)}
    (hE : ∀ t ∈ S, Tendsto
      (fun T => GaugeSpace.point (e := f) (pathForm (E T).1 t) (hX _ (E T).2 t)) atTop (𝓝 (p t)))
    (hp : Tendsto p l (𝓝 q')) (hne : q ≠ q') {K : Set X} (hK : IsCompact K) :
    ∀ᶠ T in atTop, E T ∉ K := by
  by_contra hcon
  have hfr : ∃ᶠ T in atTop, E T ∈ K :=
    (not_eventually.1 hcon).mono fun T hT => not_not.1 hT
  obtain ⟨x, -, hx⟩ := hK.exists_mapClusterPt_of_frequently hfr
  have heq : ∀ t ∈ S, GaugeSpace.point (e := f) (pathForm x.1 t) (hX x.1 x.2 t) = p t := by
    intro t ht
    have h1 : MapClusterPt (GaugeSpace.point (e := f) (pathForm x.1 t) (hX x.1 x.2 t)) atTop
        fun T => GaugeSpace.point (e := f) (pathForm (E T).1 t) (hX _ (E T).2 t) :=
      hx.continuousAt_comp (f := fun F : X =>
        GaugeSpace.point (e := f) (pathForm F.1 t) (hX F.1 F.2 t))
        (continuous_point_pathForm (f := f) hX t).continuousAt
    exact eq_of_nhds_neBot (h1.neBot.mono (inf_le_inf le_rfl (hE t ht)))
  exact hne (tendsto_nhds_unique (hend x) (hp.congr' (mem_of_superset hS fun t ht =>
    (heq t ht).symm)))

/-- **Different pieces give disjoint ends.**  If far out two half-lines have at each time of the
solutions the classes of two pieces which differ at one time, they are disjoint far out. -/
theorem exists_disjoint_of_ne {X : Set C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hX : ∀ F ∈ X, ∀ t, IsConnection (pathForm F t)) (E E' : ℝ → X) {t : ℝ}
    {q q' : SeparationQuotient (GaugeSpace f)}
    (hE : Tendsto (fun T => GaugeSpace.point (e := f) (pathForm (E T).1 t) (hX _ (E T).2 t))
      atTop (𝓝 q))
    (hE' : Tendsto (fun T => GaugeSpace.point (e := f) (pathForm (E' T).1 t) (hX _ (E' T).2 t))
      atTop (𝓝 q'))
    (hne : q ≠ q') : ∃ T, Disjoint (E '' Ici T) (E' '' Ici T) := by
  obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := t2_separation hne
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hE.eventually (hU.mem_nhds hqU)).and (hE'.eventually (hV.mem_nhds hqV)))
  refine ⟨T, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
  have h1 := (hT s' hs').2
  simp only [h] at h1
  exact hUV.le_bot ⟨(hT s hs).1, h1⟩

/-- **Trajectories which are no translates give disjoint ends.**  Let two half-lines have far out,
in their moving times bounded above, read in the direction `σ`, uniformly the classes of two paths
which tend at `-∞` to one class without being constant.  If the paths are no translates, the
half-lines are disjoint far out. -/
theorem exists_disjoint_of_not_translate {X : Set C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hX : ∀ F ∈ X, ∀ t, IsConnection (pathForm F t)) (E E' : ℝ → X) (τ τ' : ℝ → ℝ) (σ : ℝ)
    {p p' : ℝ → SeparationQuotient (GaugeSpace f)} {q : SeparationQuotient (GaugeSpace f)}
    (hp' : Continuous p') (hq : Tendsto p atBot (𝓝 q)) (hq' : Tendsto p' atBot (𝓝 q))
    (hne : ∃ t, p t ≠ q) (hne' : ∃ t, p' t ≠ q)
    (hE : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
      (GaugeSpace.point (e := f) (pathForm (E T).1 (σ * (t + τ T))) (hX _ (E T).2 _)) (p t) ≤ ε)
    (hE' : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
      (GaugeSpace.point (e := f) (pathForm (E' T).1 (σ * (t + τ' T))) (hX _ (E' T).2 _)) (p' t) ≤ ε)
    (hno : ¬∃ c, ∀ t, p t = p' (t + c)) : ∃ T, Disjoint (E '' Ici T) (E' '' Ici T) := by
  by_contra hcon
  push Not at hcon
  have hmeet : ∀ n : ℕ, ∃ s ≥ (n : ℝ), ∃ s' ≥ (n : ℝ), E s = E' s' := fun n => by
    obtain ⟨_, ⟨s, hs, rfl⟩, s', hs', h⟩ := Set.not_disjoint_iff.1 (hcon n)
    exact ⟨s, hs, s', hs', h.symm⟩
  choose s hs s' hs' heq using hmeet
  have hst : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  have hst' : Tendsto s' atTop atTop := tendsto_atTop_mono hs' tendsto_natCast_atTop_atTop
  refine hno (exists_translate_eq (d := fun n => τ (s n) - τ' (s' n)) hp' hq hq' hne hne'
    fun K ε hε => ?_)
  filter_upwards [hst.eventually (hE K (ε / 2) (half_pos hε)),
    hst'.eventually (hE' K (ε / 2) (half_pos hε))] with n hn hn' t ht htd
  have h1 := hn t ht
  have h2 := hn' _ htd
  have hpt : GaugeSpace.point (e := f) (pathForm (E' (s' n)).1 (σ * (t + (τ (s n) - τ' (s' n)) +
        τ' (s' n)))) (hX _ (E' (s' n)).2 _) =
      GaugeSpace.point (e := f) (pathForm (E (s n)).1 (σ * (t + τ (s n)))) (hX _ (E (s n)).2 _) :=
    by
    simp only [heq n, show t + (τ (s n) - τ' (s' n)) + τ' (s' n) = t + τ (s n) by ring]
  rw [hpt] at h2
  linarith [dist_triangle_left (p t) (p' (t + (τ (s n) - τ' (s' n))))
    (GaugeSpace.point (e := f) (pathForm (E (s n)).1 (σ * (t + τ (s n)))) (hX _ (E (s n)).2 _))]

end FarTopology.InstantonClosed

end
