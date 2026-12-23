import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Count
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.OfVector

/-!
# The coordinates of a disc are no multiple

The numbers of points, arcs and curves of the pattern of admissible coordinates are linear in
them, so its Euler characteristic is. The pattern of a disc has Euler characteristic one, so its
coordinates are not a proper multiple of integral coordinates.

## Main results

* `Canon.TetraComplex.eq_one_of_isAcyclic_ofVector`
-/

namespace Canon.TetraComplex

open Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {v : Finset V → Finset V → ℕ}

/-- The pattern of a multiple of admissible coordinates has a multiple of the Euler
characteristic. -/
theorem eulerChar_ofVector_mul (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v) {q : ℕ}
    {u : Finset V → Finset V → ℕ} (hu : K.IsAdmissible u)
    (h : ∀ s ∈ K.tets, ∀ U ∈ discParts s, v s U = q * u s U) :
    (ofVector hK hv).eulerChar = q * (ofVector hK hu).eulerChar := by
  have hcount : ∀ e ∈ K.edges, (ofVector hK hv).count e = q * (ofVector hK hu).count e := by
    intro e he
    obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
    rw [count_ofVector hK hv he, count_ofVector hK hu he, hv.edgeWeight_eq hK hs hes he2,
      hu.edgeWeight_eq hK hs hes he2, crossing, crossing, Finset.mul_sum]
    exact Finset.sum_congr rfl fun U hU => h s hs U (Finset.mem_filter.1 hU).1
  have hpts : (ofVector hK hv).pts.card = q * (ofVector hK hu).pts.card := by
    rw [card_pts_eq_sum_count, card_pts_eq_sum_count, Finset.mul_sum]
    exact Finset.sum_congr rfl hcount
  have harcs : (ofVector hK hv).arcs.card = q * (ofVector hK hu).arcs.card := by
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [mul_left_comm, two_mul_card_arcs, two_mul_card_arcs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => by rw [hcount e he, mul_assoc]
  have hcurves : ∀ s ∈ K.tets,
      ((ofVector hK hv).curvesIn s).card = q * ((ofVector hK hu).curvesIn s).card := by
    intro s hs
    rw [(isReduced_ofVector hK hv).card_curvesIn hs, (isReduced_ofVector hK hu).card_curvesIn hs,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun U hU => by
      rw [coord_ofVector hK hv hs hU, coord_ofVector hK hu hs hU, h s hs U hU]
  rw [eulerChar, eulerChar, hpts, harcs, Finset.sum_congr rfl fun s hs => by rw [hcurves s hs]]
  push_cast
  rw [← Finset.mul_sum]
  ring

/-- Coordinates of a connected acyclic pattern with boundary are no proper multiple. -/
theorem eq_one_of_isAcyclic_ofVector (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v)
    (hP : (ofVector hK hv).IsAcyclic) (hc : (ofVector hK hv).IsConnected)
    (hb : ∃ F x, (ofVector hK hv).IsIncidence F x ∧ (K.tetsAt F).card = 1) {q : ℕ}
    {u : Finset V → Finset V → ℕ} (h : ∀ s ∈ K.tets, ∀ U ∈ discParts s, v s U = q * u s U) :
    q = 1 := by
  have h1 := (hc.isAcyclic_iff_eulerChar_eq_one hK hb).1 hP
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨x, hx⟩ := hc.1
    obtain ⟨s, hs, hxs, h2⟩ := K.mem_edges.1 ((ofVector hK hv).mem_edges x hx)
    have hpos : 0 < (ofVector hK hv).count x.1 :=
      Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
    rw [(isReduced_ofVector hK hv).count_eq_crossing hs hxs h2, crossing,
      Finset.sum_eq_zero fun U hU => by
        rw [coord_ofVector hK hv hs (Finset.mem_filter.1 hU).1, h s hs U (Finset.mem_filter.1 hU).1,
          zero_mul]] at hpos
    exact absurd hpos (lt_irrefl 0)
  have hu : K.IsAdmissible u := by
    refine ⟨fun s hs U hU W hW hU2 hW2 hu0 hw0 => hv.quad s hs U hU W hW hU2 hW2 ?_ ?_,
      fun s hs t ht F hF hFs hFt a ha => Nat.eq_of_mul_eq_mul_left hq ?_⟩
    · rw [h s hs U hU]; exact Nat.mul_ne_zero hq.ne' hu0
    · rw [h s hs W hW]; exact Nat.mul_ne_zero hq.ne' hw0
    · have := hv.matching s hs t ht F hF hFs hFt a ha
      simp only [arcCount, Finset.mul_sum] at this ⊢
      rwa [Finset.sum_congr rfl fun U hU => h s hs U (Finset.mem_filter.1 hU).1,
        Finset.sum_congr rfl fun U hU => h t ht U (Finset.mem_filter.1 hU).1] at this
  rw [eulerChar_ofVector_mul hK hv hu h] at h1
  have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg q) h1
  exact_mod_cast this

end Canon.TetraComplex
