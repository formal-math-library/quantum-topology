import Canon.Lemmas.RiemannSurface.FatGraphUnique

/-!
# The cyclic order of an oriented fat graph does not depend on how its arcs are run

Two oriented fat graphs on a Riemann surface with the same links, whose arcs differ by
increasing changes of the parameter, have the same cyclic order at every vertex.
-/

open Set

namespace RiemannSurface

/-- The ends of arcs that are run through increasing changes of the parameter of `[0, 1]` are
the ends of the arcs themselves, run through increasing changes of the parameter. -/
theorem exists_endCurve_eq_comp {S L : Type*} {arc arc' : L → ℝ → S} (φ : L → ℝ → ℝ)
    (hφc : ∀ l, ContinuousOn (φ l) (Icc 0 1)) (hφm : ∀ l, StrictMonoOn (φ l) (Icc 0 1))
    (hφ0 : ∀ l, φ l 0 = 0) (hφ1 : ∀ l, φ l 1 = 1)
    (ha : ∀ l, ∀ s ∈ Icc (0 : ℝ) 1, arc' l s = arc l (φ l s)) (k : L × Bool) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc 0 1) ∧ StrictMonoOn ψ (Icc 0 1) ∧ ψ 0 = 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, endCurve arc' k s = endCurve arc k (ψ s) := by
  obtain ⟨l, b⟩ := k
  cases b
  · exact ⟨φ l, hφc l, hφm l, hφ0 l, fun s hs => ha l s hs⟩
  · have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨fun s => 1 - φ l (1 - s), ?_, ?_, ?_, ?_⟩
    · exact continuousOn_const.sub
        ((hφc l).comp (continuous_const.sub continuous_id).continuousOn hmem)
    · intro s hs s' hs' hlt
      have h1 := hφm l (hmem s' hs') (hmem s hs) (by linarith)
      simp only
      linarith
    · simp [hφ1 l]
    · intro s hs
      simp only [endCurve, if_true]
      rw [ha l (1 - s) (hmem s hs), sub_sub_cancel]

/-- Where two functions on `[0, 1]`, the second being the first run through an increasing
change `ψ` of the parameter, first reach the value `r`: the two places correspond under `ψ`. -/
theorem eq_of_first_reach {ψ f g : ℝ → ℝ} (hψc : ContinuousOn ψ (Icc 0 1))
    (hψm : StrictMonoOn ψ (Icc 0 1)) (hψ0 : ψ 0 = 0) (hfg : ∀ s ∈ Icc (0 : ℝ) 1, g s = f (ψ s))
    {r t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (ht'1 : t' ≤ 1) (hlt : ∀ s ∈ Ico 0 t, f s < r)
    (heq : f t = r) (hlt' : ∀ s ∈ Ico 0 t', g s < r) (heq' : g t' = r) : ψ t' = t := by
  have hmem : t' ∈ Icc (0 : ℝ) 1 := ⟨ht'.le, ht'1⟩
  have h0 : 0 ≤ ψ t' := by
    have h1 := hψm.monotoneOn (left_mem_Icc.2 zero_le_one) hmem ht'.le
    rwa [hψ0] at h1
  rcases lt_trichotomy (ψ t') t with h1 | h1 | h1
  · have h2 := hlt (ψ t') ⟨h0, h1⟩
    rw [← hfg t' hmem, heq'] at h2
    exact absurd h2 (lt_irrefl r)
  · exact h1
  · have hsub : Icc 0 t' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht'1
    have hmemt : t ∈ Ioo (ψ 0) (ψ t') := by
      rw [hψ0]
      exact ⟨ht, h1⟩
    obtain ⟨s, hs, hst⟩ := intermediate_value_Ioo ht'.le (hψc.mono hsub) hmemt
    have h2 := hlt' s ⟨hs.1.le, hs.2⟩
    rw [hfg s (hsub ⟨hs.1.le, hs.2.le⟩), hst, heq] at h2
    exact absurd h2 (lt_irrefl r)

end RiemannSurface

namespace RiemannSurface.OrientedFatGraph

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S]
  {P : Finset S} {V L : Type*} [Finite V] [Finite L]

/-- Two oriented fat graphs with the same sources and targets of the links, the arcs of the
second being those of the first run through continuous increasing changes `φ l` of the parameter
of `[0, 1]`, have the same cyclic order. -/
theorem next_eq_of_arc_eq_comp (G G' : OrientedFatGraph S P V L) (hs : G.source = G'.source)
    (ht : G.target = G'.target) (φ : L → ℝ → ℝ) (hφc : ∀ l, ContinuousOn (φ l) (Icc 0 1))
    (hφm : ∀ l, StrictMonoOn (φ l) (Icc 0 1)) (hφ0 : ∀ l, φ l 0 = 0) (hφ1 : ∀ l, φ l 1 = 1)
    (ha : ∀ l, ∀ s ∈ Icc (0 : ℝ) 1, G'.arc l s = G.arc l (φ l s)) : G.next = G'.next := by
  refine Equiv.ext fun h => ?_
  obtain ⟨v, hv⟩ : ∃ v, endVertex G.source G.target h = v := ⟨_, rfl⟩
  -- the ends of `G'` are those of `G`, run through increasing changes of the parameter
  have hψ := exists_endCurve_eq_comp φ hφc hφm hφ0 hφ1 ha
  -- the two graphs draw the vertex of `h` at the same point, where `h` starts
  have hp : G.point v = G'.point v := by
    obtain ⟨ψ, -, -, hψ0, hψe⟩ := hψ h
    have h1 := hψe 0 (left_mem_Icc.2 zero_le_one)
    rw [hψ0, G'.endCurve_zero h, G.endCurve_zero h, ← hs, ← ht, hv] at h1
    exact h1.symm
  -- a circle around the vertex in a chart, small enough for both graphs
  obtain ⟨ε, hε, H⟩ := G.next_spec v (chartAt ℂ (G.point v)) (chart_mem_atlas ℂ _)
    (mem_chart_source ℂ _)
  obtain ⟨ε', hε', H'⟩ := G'.next_spec v (chartAt ℂ (G.point v)) (chart_mem_atlas ℂ _)
    (by rw [← hp]; exact mem_chart_source ℂ _)
  have hr : 0 < min ε ε' / 2 := half_pos (lt_min hε hε')
  obtain ⟨t, Ht⟩ := H (min ε ε' / 2)
    ⟨hr, (half_lt_self (lt_min hε hε')).trans_le (min_le_left _ _)⟩
  obtain ⟨t', Ht'⟩ := H' (min ε ε' / 2)
    ⟨hr, (half_lt_self (lt_min hε hε')).trans_le (min_le_right _ _)⟩
  rw [← hs, ← ht, ← hp] at Ht'
  -- the two graphs first cross the circle at the same points
  have hC : ∀ k, endVertex G.source G.target k = v →
      endCurve G'.arc k (t' k) = endCurve G.arc k (t k) := by
    intro k hk
    obtain ⟨⟨h0, -, -, hlt, heq⟩, -⟩ := Ht k hk
    obtain ⟨⟨h0', hhalf', -, hlt', heq'⟩, -⟩ := Ht' k hk
    obtain ⟨ψ, hψc, hψm, hψ0, hψe⟩ := hψ k
    have ht1 : t' k ∈ Icc (0 : ℝ) 1 := ⟨h0'.le, by linarith⟩
    rw [hψe _ ht1]
    congr 1
    exact eq_of_first_reach hψc hψm hψ0
      (f := fun s => ‖chartAt ℂ (G.point v) (endCurve G.arc k s) -
        chartAt ℂ (G.point v) (G.point v)‖)
      (g := fun s => ‖chartAt ℂ (G.point v) (endCurve G'.arc k s) -
        chartAt ℂ (G.point v) (G.point v)‖)
      (fun s hs => by simp only [hψe s hs]) h0 h0' ht1.2 hlt heq hlt' heq'
  -- the crossing points of different ends are different
  have hB : ∀ k k', endVertex G.source G.target k = v → endVertex G.source G.target k' = v →
      k ≠ k' → chartAt ℂ (G.point v) (endCurve G.arc k (t k)) - chartAt ℂ (G.point v) (G.point v) ≠
        chartAt ℂ (G.point v) (endCurve G.arc k' (t k')) - chartAt ℂ (G.point v) (G.point v) := by
    intro k k' hk hk' hne heq
    obtain ⟨⟨h0, hhalf, hsrc, -, -⟩, -⟩ := Ht k hk
    obtain ⟨⟨h0', hhalf', hsrc', -, -⟩, -⟩ := Ht k' hk'
    exact G.endCurve_ne_endCurve hne ⟨h0, hhalf⟩ ⟨h0', hhalf'⟩
      ((chartAt ℂ (G.point v)).injOn (hsrc _ ⟨h0.le, le_rfl⟩) (hsrc' _ ⟨h0'.le, le_rfl⟩)
        (sub_left_inj.1 heq))
  -- and they all lie on the circle
  have hz : ∀ k, endVertex G.source G.target k = v →
      ‖chartAt ℂ (G.point v) (endCurve G.arc k (t k)) - chartAt ℂ (G.point v) (G.point v)‖ =
        min ε ε' / 2 := fun k hk => (Ht k hk).1.2.2.2.2
  have hz0 : chartAt ℂ (G.point v) (endCurve G.arc h (t h)) -
      chartAt ℂ (G.point v) (G.point v) ≠ 0 := by
    rw [← norm_pos_iff, hz h hv]
    exact hr
  obtain ⟨-, hn, hmin⟩ := Ht h hv
  obtain ⟨-, hn', hmin'⟩ := Ht' h hv
  have hmin'' : ∀ h', endVertex G.source G.target h' = v → h' ≠ h →
      positiveAngle
          (chartAt ℂ (G.point v) (endCurve G.arc h (t h)) - chartAt ℂ (G.point v) (G.point v))
          (chartAt ℂ (G.point v) (endCurve G.arc (G'.next h) (t (G'.next h))) -
            chartAt ℂ (G.point v) (G.point v)) ≤
        positiveAngle
          (chartAt ℂ (G.point v) (endCurve G.arc h (t h)) - chartAt ℂ (G.point v) (G.point v))
          (chartAt ℂ (G.point v) (endCurve G.arc h' (t h')) -
            chartAt ℂ (G.point v) (G.point v)) := by
    intro h' hh' hne'
    have h1 := hmin' h' hh' hne'
    rwa [hC h hv, hC _ hn', hC h' hh'] at h1
  by_contra hne
  by_cases h1 : G.next h = h
  · -- `h` follows itself in `G`: a full turn, so the end that follows in `G'` is at a full turn
    have h2 : G'.next h ≠ h := fun h2 => hne (h1.trans h2.symm)
    have hle := hmin (G'.next h) hn' h2
    rw [h1, positiveAngle_self hz0] at hle
    exact hB _ _ hn' hv h2 (eq_of_positiveAngle_eq hz0 ((hz _ hn').trans (hz h hv).symm)
      ((le_antisymm (positiveAngle_le _ _) hle).trans (positiveAngle_self hz0).symm))
  · by_cases h2 : G'.next h = h
    · have hle := hmin'' (G.next h) hn h1
      rw [h2, positiveAngle_self hz0] at hle
      exact hB _ _ hn hv h1 (eq_of_positiveAngle_eq hz0 ((hz _ hn).trans (hz h hv).symm)
        ((le_antisymm (positiveAngle_le _ _) hle).trans (positiveAngle_self hz0).symm))
    · exact hB _ _ hn hn' hne (eq_of_positiveAngle_eq hz0 ((hz _ hn).trans (hz _ hn').symm)
        (le_antisymm (hmin (G'.next h) hn' h2) (hmin'' (G.next h) hn h1)))

end RiemannSurface.OrientedFatGraph
