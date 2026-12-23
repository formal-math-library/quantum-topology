/-
Gluing of Ricci flows and the continuation of a flow past a finite time.
-/
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.Riemannian.ChartMetric

/-!
# Gluing of Ricci flows

* `Riemannian.isBoundedFamily_singleton`: a single metric is a bounded family.
* `Riemannian.IsRicciFlowOn.eqOn_of_unique`: uniqueness on `[0, T)` gives agreement on the common
  times of two flows.
* `Riemannian.IsRicciFlowOn.piecewise`: two flows that agree on an overlap give one flow.
* `Riemannian.IsRicciFlowOn.exists_extension`: with existence for a uniform time from a bounded
  family and uniqueness, a flow whose metrics stay bounded near a finite end time continues past
  it.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A single metric is a bounded family. -/
theorem isBoundedFamily_singleton
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) : IsBoundedFamily {g} where
  deriv_le e he K hK hKe k := by
    have hc : ContinuousOn (iteratedFDeriv ℝ k (chartMetric g.inner e)) e.target := by
      refine ((contDiffOn_chartMetric g he).continuousOn_iteratedFDerivWithin
        (m := k) (WithTop.coe_le_coe.2 le_top) e.open_target.uniqueDiffOn).congr fun y hy => ?_
      exact (iteratedFDerivWithin_of_isOpen k e.open_target hy).symm
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKe)
    exact ⟨B, fun h hh y hy => by rw [mem_singleton_iff.1 hh]; exact hB y hy⟩
  pos e he K hK hKe := by
    have hm := isMetricOn_chartMetric g he
    set P : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      K ×ˢ Metric.sphere 0 1
    have hPc : IsCompact P := hK.prod (isCompact_sphere 0 1)
    have hQ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        chartMetric g.inner e p.1 p.2 p.2) P := by
      refine ContinuousOn.clm_apply (ContinuousOn.clm_apply ?_ continuousOn_snd) continuousOn_snd
      exact (contDiffOn_chartMetric g he).continuousOn.comp continuousOn_fst
        fun p hp => hKe hp.1
    obtain ⟨ε, hε, hb⟩ : ∃ ε > 0, ∀ p ∈ P, ε ≤ chartMetric g.inner e p.1 p.2 p.2 := by
      rcases P.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      obtain ⟨p, hp, hp'⟩ := hPc.exists_isMinOn h hQ
      exact ⟨_, hm.pos p.1 (hKe hp.1) p.2
        (norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hp.2]; exact one_ne_zero)),
        fun q hq => hp' hq⟩
    refine ⟨ε, hε, fun h hh y hy v => ?_⟩
    rw [mem_singleton_iff.1 hh]
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have := hb (y, ‖v‖⁻¹ • v) ⟨hy, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
    simp only [map_smul, smul_apply, smul_eq_mul] at this
    rw [← mul_assoc, ← sq, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hn 2)] at this
    exact this

variable {g g₁ g₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x)}

/-- A nontrivial interval `[0, T)` has `T > 0`. -/
theorem IsRicciFlowOn.zero_lt {T : ℝ} (hg : IsRicciFlowOn g (Ico 0 T)) : 0 < T := by
  obtain ⟨a, ha⟩ := hg.nontrivial.nonempty
  exact lt_of_le_of_lt ha.1 ha.2

/-- Uniqueness on intervals of the same length gives agreement at all common times. -/
theorem IsRicciFlowOn.eqOn_of_unique
    (huniq : ∀ (T : ℝ) (h₁ h₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn h₁ (Ico 0 T) → IsRicciFlowOn h₂ (Ico 0 T) → h₁ 0 = h₂ 0 →
        ∀ t ∈ Ico 0 T, h₁ t = h₂ t)
    {T₁ T₂ : ℝ} (h₁ : IsRicciFlowOn g₁ (Ico 0 T₁)) (h₂ : IsRicciFlowOn g₂ (Ico 0 T₂))
    (h0 : g₁ 0 = g₂ 0) : ∀ t ∈ Ico 0 T₁ ∩ Ico 0 T₂, g₁ t = g₂ t := by
  intro t ht
  have hT : 0 < min T₁ T₂ := lt_min h₁.zero_lt h₂.zero_lt
  have hnt : (Ico 0 (min T₁ T₂)).Nontrivial :=
    (Set.Ico_infinite hT).nontrivial
  refine huniq _ g₁ g₂ (h₁.mono (Ico_subset_Ico_right (min_le_left _ _)) ordConnected_Ico hnt)
    (h₂.mono (Ico_subset_Ico_right (min_le_right _ _)) ordConnected_Ico hnt) h0 t
    ⟨ht.1.1, lt_min ht.1.2 ht.2.2⟩

/-- The equation and the smoothness of a family are local in time: a flow on `[0, T₁)` and one on
`(a, T₂)` which agree where both are defined make a flow on `[0, T₂)`. -/
theorem IsRicciFlowOn.piecewise {T₁ T₂ a : ℝ} (h₁ : IsRicciFlowOn g₁ (Ico 0 T₁))
    (h₂ : IsRicciFlowOn g₂ (Ioo a T₂)) (ha : a < T₁) (hT : T₁ ≤ T₂)
    (heq : ∀ t ∈ Ioo a T₁, g₁ t = g₂ t) :
    IsRicciFlowOn (fun t => if t < T₁ then g₁ t else g₂ t) (Ico 0 T₂) := by
  set g' := fun t => if t < T₁ then g₁ t else g₂ t with hg'
  have e₁ : ∀ t, t < T₁ → g' t = g₁ t := fun t ht => if_pos ht
  have e₂ : ∀ t, a < t → g' t = g₂ t := fun t ht => by
    by_cases h : t < T₁
    · rw [e₁ t h, heq t ⟨ht, h⟩]
    · exact if_neg h
  refine .of_hasDerivWithinAt ordConnected_Ico (Set.Ico_infinite (h₁.zero_lt.trans_le hT)).nontrivial
    (fun e he => ?_) (fun t ht x v w => ?_)
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    by_cases h : t < T₁
    · have hn : Iio T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ∈ 𝓝 (t, y) :=
        (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨h, mem_univ _⟩
      refine ((((h₁.contDiffOn_chartMetric e he) (t, y) ⟨⟨ht.1, h⟩, hy⟩).congr_of_mem
        (fun p hp => by rw [e₁ p.1 hp.1.2]) ⟨⟨ht.1, h⟩, hy⟩).mono_of_mem_nhdsWithin ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with p hp hp'
      exact ⟨⟨hp.1.1, hp'.1⟩, hp.2⟩
    · have hat : a < t := ha.trans_le (not_lt.1 h)
      have hn : Ioi a ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ∈ 𝓝 (t, y) :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hat, mem_univ _⟩
      refine ((((h₂.contDiffOn_chartMetric e he) (t, y) ⟨⟨hat, ht.2⟩, hy⟩).congr_of_mem
        (fun p hp => by rw [e₂ p.1 hp.1.1]) ⟨⟨hat, ht.2⟩, hy⟩).mono_of_mem_nhdsWithin ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with p hp hp'
      exact ⟨⟨hp'.1, hp.1.2⟩, hp.2⟩
  · by_cases h : t < T₁
    · rw [e₁ t h]
      refine ((h₁.hasDerivWithinAt_inner t ⟨ht.1, h⟩ x v w).congr_of_mem
        (fun s hs => by rw [e₁ s hs.2]) ⟨ht.1, h⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
        with s hs hs'
      exact ⟨hs.1, hs'⟩
    · have hat : a < t := ha.trans_le (not_lt.1 h)
      rw [e₂ t hat]
      refine ((h₂.hasDerivWithinAt_inner t ⟨hat, ht.2⟩ x v w).congr_of_mem
        (fun s hs => by rw [e₂ s hs.1]) ⟨hat, ht.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)]
        with s hs hs'
      exact ⟨hs', hs.2⟩

/-- **Continuation.** With existence for a time that depends only on a bound of the initial
metric, and uniqueness, a flow on `[0, T)` whose metrics form a bounded family near `T` is the
beginning of a flow on a longer interval. -/
theorem IsRicciFlowOn.exists_extension
    (hex : ∀ G, IsBoundedFamily G → ∃ T' > 0, ∀ g₀ ∈ G,
      ∃ h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x),
        IsRicciFlowOn h (Ico 0 T') ∧ h 0 = g₀)
    (huniq : ∀ (T : ℝ) (h₁ h₂ : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)),
      IsRicciFlowOn h₁ (Ico 0 T) → IsRicciFlowOn h₂ (Ico 0 T) → h₁ 0 = h₂ 0 →
        ∀ t ∈ Ico 0 T, h₁ t = h₂ t)
    {T : ℝ} (hg : IsRicciFlowOn g (Ico 0 T)) (hb : IsBoundedFamily (g '' Ico (T / 2) T)) :
    ∃ T' > T, ∃ g', IsRicciFlowOn g' (Ico 0 T') ∧ ∀ t ∈ Ico 0 T, g' t = g t := by
  have hT := hg.zero_lt
  obtain ⟨τ, hτ, hτ'⟩ := hex _ hb
  set t₀ := max (T / 2) (T - τ / 2) with ht₀
  have h1 : T / 2 ≤ t₀ := le_max_left _ _
  have h2 : t₀ < T := max_lt (by linarith) (by linarith)
  have h3 : T < t₀ + τ := by linarith [le_max_right (T / 2) (T - τ / 2)]
  obtain ⟨h, hh, hh0⟩ := hτ' _ ⟨t₀, ⟨h1, h2⟩, rfl⟩
  -- the tail of `g`, started at `t₀`
  have htail : IsRicciFlowOn (fun t => g (t + t₀)) (Ico 0 (T - t₀)) := by
    have := (hg.comp_sub (-t₀))
    simp only [sub_neg_eq_add] at this
    exact this.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ordConnected_Ico
      (Set.Ico_infinite (by linarith)).nontrivial
  have heq := htail.eqOn_of_unique huniq hh (by simp [hh0])
  have hsh : IsRicciFlowOn (fun t => h (t - t₀)) (Ioo t₀ (t₀ + τ)) :=
    (hh.comp_sub t₀).mono (fun t ht => ⟨sub_nonneg.2 ht.1.le, by linarith [ht.2]⟩)
      ordConnected_Ioo (Set.Ioo_infinite (by linarith)).nontrivial
  refine ⟨t₀ + τ, h3, _, hg.piecewise hsh h2 h3.le (fun t ht => ?_), fun t ht => if_pos ht.2⟩
  have := heq (t - t₀) ⟨⟨sub_nonneg.2 ht.1.le, by linarith [ht.2]⟩,
    ⟨sub_nonneg.2 ht.1.le, by linarith [ht.2]⟩⟩
  simpa using this

end Riemannian
