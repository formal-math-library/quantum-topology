import Canon.Geometry.Manifold.RiemannSurface.FatGraph
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The cyclic order of an oriented fat graph is determined by its drawing

Two oriented fat graphs on a Riemann surface with the same links, drawn along the same arcs, have
the same cyclic order at every vertex: the order is a property of the drawing.
-/

open Set

namespace RiemannSurface

/-- The angle by which a number is turned to point along another is at most a full turn. -/
theorem positiveAngle_le (u w : ℂ) : positiveAngle u w ≤ 2 * Real.pi := by
  have h := (toIocMod_mem_Ioc Real.two_pi_pos 0 (w / u).arg).2
  rwa [zero_add] at h

/-- A nonzero number is turned by a full turn to point along itself. -/
theorem positiveAngle_self {u : ℂ} (hu : u ≠ 0) : positiveAngle u u = 2 * Real.pi := by
  rw [positiveAngle, div_self hu, Complex.arg_one, toIocMod_apply_left, zero_add]

/-- Two numbers of the same norm at the same angle from a nonzero number are equal. -/
theorem eq_of_positiveAngle_eq {u w w' : ℂ} (hu : u ≠ 0) (hn : ‖w‖ = ‖w'‖)
    (h : positiveAngle u w = positiveAngle u w') : w = w' := by
  obtain ⟨n, hn'⟩ := (toIocMod_eq_toIocMod Real.two_pi_pos).1 h
  have h1 := Complex.arg_mem_Ioc (w / u)
  have h2 := Complex.arg_mem_Ioc (w' / u)
  have hpi := Real.pi_pos
  rw [zsmul_eq_mul] at hn'
  have hn0 : n = 0 := by
    have hlt : (n : ℝ) < 1 := by
      by_contra hge
      have h3 : (1 : ℝ) ≤ n := not_lt.1 hge
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hgt : (-1 : ℝ) < n := by
      by_contra hge
      have h3 : (n : ℝ) ≤ -1 := not_lt.1 hge
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    have h3 : n < 1 := by exact_mod_cast hlt
    have h4 : -1 < n := by exact_mod_cast hgt
    omega
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn'
  have hnorm : ‖w / u‖ = ‖w' / u‖ := by rw [norm_div, norm_div, hn]
  exact (div_left_inj' hu).1 (Complex.ext_norm_arg hnorm hn'.symm)

/-- Two families of arcs that agree on `[0, 1]` have the same ends there. -/
theorem endCurve_eq_of_eqOn {S L : Type*} {arc arc' : L → ℝ → S}
    (ha : ∀ l, EqOn (arc l) (arc' l) (Icc 0 1)) (k : L × Bool) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : endCurve arc k s = endCurve arc' k s := by
  obtain ⟨l, b⟩ := k
  cases b
  · exact ha l hs
  · exact ha l ⟨by linarith [hs.2], by linarith [hs.1]⟩

end RiemannSurface

namespace RiemannSurface.OrientedFatGraph

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S]
  {P : Finset S} {V L : Type*} [Finite V] [Finite L]

/-- The end that follows an end lies at the same vertex. -/
theorem endVertex_next (G : OrientedFatGraph S P V L) (h : L × Bool) :
    endVertex G.source G.target (G.next h) = endVertex G.source G.target h := by
  obtain ⟨ε, hε, H⟩ := G.next_spec (endVertex G.source G.target h)
    (chartAt ℂ (G.point (endVertex G.source G.target h))) (chart_mem_atlas ℂ _)
    (mem_chart_source ℂ _)
  obtain ⟨t, ht⟩ := H (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
  exact (ht h rfl).2.1

/-- An end starts at the point of its vertex. -/
theorem endCurve_zero (G : OrientedFatGraph S P V L) (h : L × Bool) :
    endCurve G.arc h 0 = G.point (endVertex G.source G.target h) := by
  obtain ⟨l, b⟩ := h
  cases b
  · simp [endCurve, endVertex, G.arc_zero]
  · simp [endCurve, endVertex, G.arc_one]

/-- Two different ends do not meet at parameters strictly between `0` and `1 / 2`: different
links meet only at their end points, and the two ends of a link run over its two halves. -/
theorem endCurve_ne_endCurve (G : OrientedFatGraph S P V L) {k k' : L × Bool} (hk : k ≠ k')
    {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (hs' : s' ∈ Ioo (0 : ℝ) (1 / 2)) :
    endCurve G.arc k s ≠ endCurve G.arc k' s' := by
  have key : ∀ (b : Bool) (s : ℝ), s ∈ Ioo (0 : ℝ) (1 / 2) → ∃ u ∈ Ioo (0 : ℝ) 1,
      (∀ l, endCurve G.arc (l, b) s = G.arc l u) ∧ (b = true ↔ 1 / 2 < u) := by
    intro b s hs
    cases b
    · exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, fun l => rfl,
        fun h => absurd h (by simp), fun h => absurd h (not_lt.2 hs.2.le)⟩
    · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, fun l => rfl,
        fun _ => by linarith [hs.2], fun _ => rfl⟩
  obtain ⟨l, b⟩ := k
  obtain ⟨l', b'⟩ := k'
  obtain ⟨u, hu, hue, hub⟩ := key b s hs
  obtain ⟨u', hu', hue', hub'⟩ := key b' s' hs'
  rw [hue, hue']
  by_cases hl : l = l'
  · subst hl
    intro heq
    have huu : u = u' := G.injOn_arc l hu hu' heq
    subst huu
    exact hk (Prod.ext rfl (Bool.eq_iff_iff.2 (hub.trans hub'.symm)))
  · exact G.arc_ne_arc l l' hl u hu u' hu'

/-- Two oriented fat graphs with the same sources and targets of the links, whose arcs agree on
`[0, 1]`, have the same cyclic order: the values of the arcs outside `[0, 1]` do not matter. -/
theorem next_eq_of_eqOn_arc (G G' : OrientedFatGraph S P V L) (hs : G.source = G'.source)
    (ht : G.target = G'.target) (ha : ∀ l, EqOn (G.arc l) (G'.arc l) (Icc 0 1)) :
    G.next = G'.next := by
  refine Equiv.ext fun h => ?_
  obtain ⟨v, hv⟩ : ∃ v, endVertex G.source G.target h = v := ⟨_, rfl⟩
  -- the ends of the two graphs agree on `[0, 1]`
  have hE : ∀ (k : L × Bool) (s : ℝ), 0 ≤ s → s < 1 / 2 →
      endCurve G'.arc k s = endCurve G.arc k s := fun k s h0 h1 =>
    (endCurve_eq_of_eqOn ha k ⟨h0, by linarith⟩).symm
  -- the two graphs draw the vertex of `h` at the same point, where `h` starts
  have hp : G.point v = G'.point v := by
    rw [← hv, ← G.endCurve_zero h, ← hE h 0 le_rfl (by norm_num), G'.endCurve_zero h, hs, ht]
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
  -- the first crossings of the circle agree
  have hA : ∀ k, endVertex G.source G.target k = v → t k = t' k := by
    intro k hk
    obtain ⟨⟨h0, hhalf, -, hlt, heq⟩, -⟩ := Ht k hk
    obtain ⟨⟨h0', hhalf', -, hlt', heq'⟩, -⟩ := Ht' k hk
    rcases lt_trichotomy (t k) (t' k) with hlt1 | heq1 | hgt1
    · have h1 := hlt' (t k) ⟨h0.le, hlt1⟩
      rw [hE k (t k) h0.le hhalf] at h1
      exact absurd heq (ne_of_lt h1)
    · exact heq1
    · rw [hE k (t' k) h0'.le hhalf'] at heq'
      exact absurd heq' (ne_of_lt (hlt (t' k) ⟨h0'.le, hgt1⟩))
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
    rwa [← hA h hv, ← hA _ hn', ← hA h' hh', hE h _ (Ht h hv).1.1.le (Ht h hv).1.2.1,
      hE _ _ (Ht _ hn').1.1.le (Ht _ hn').1.2.1, hE h' _ (Ht h' hh').1.1.le (Ht h' hh').1.2.1] at h1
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

/-- Two oriented fat graphs with the same sources and targets of the links and the same arcs have
the same cyclic order. -/
theorem next_eq_of_arc_eq (G G' : OrientedFatGraph S P V L) (hs : G.source = G'.source)
    (ht : G.target = G'.target) (ha : G.arc = G'.arc) : G.next = G'.next := by
  exact next_eq_of_eqOn_arc G G' hs ht fun l x _ => by rw [ha]

end RiemannSurface.OrientedFatGraph
