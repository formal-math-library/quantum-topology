import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Vertex
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Admissible

/-!
# Vertex discs and spanning patterns

For loops of boundary edges, the coordinates of a vertex disc are those of a connected spanning
pattern, and conversely a vertex vector whose pattern is connected and spanning is a vertex disc.

## Main results

* `Canon.Complexity.NormalDisc.IsVertexDisc.isSpanning_ofVector`, `isVertexDisc_of_isSpanning`.
-/

namespace Canon.Complexity.NormalDisc

open TetraComplex TetraComplex.Pattern

variable {V : Type} [LinearOrder V] {K : TetraComplex V} {Ms : Finset (Finset (Finset V))}
  {v : Finset V → Finset V → ℕ}

/-- Twice the Euler characteristic of the pattern of coordinates. -/
theorem two_mul_eulerChar_ofVector (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v) :
    2 * (ofVector hK hv).eulerChar =
      2 * ((∑ e ∈ K.edges, K.edgeWeight v e : ℕ) : ℤ) +
        2 * ((∑ s ∈ K.tets, ∑ U ∈ discParts s, v s U : ℕ) : ℤ) -
        ((∑ e ∈ K.edges, K.edgeWeight v e * (K.trianglesAt e).card : ℕ) : ℤ) := by
  set Q := ofVector hK hv
  have hpts : Q.pts.card = ∑ e ∈ K.edges, K.edgeWeight v e :=
    (card_pts_eq_sum_count Q).trans
      (Finset.sum_congr rfl fun e he => count_ofVector hK hv he)
  have harcs : 2 * Q.arcs.card = ∑ e ∈ K.edges, K.edgeWeight v e * (K.trianglesAt e).card :=
    (two_mul_card_arcs Q).trans
      (Finset.sum_congr rfl fun e he => by rw [count_ofVector hK hv he])
  have hcurves : ∑ s ∈ K.tets, (Q.curvesIn s).card = ∑ s ∈ K.tets, ∑ U ∈ discParts s, v s U :=
    Finset.sum_congr rfl fun s hs => ((isReduced_ofVector hK hv).card_curvesIn hs).trans
      (Finset.sum_congr rfl fun U hU => coord_ofVector hK hv hs hU)
  rw [eulerChar, ← Nat.cast_sum, hpts, hcurves, ← harcs]
  push_cast
  ring

/-- On loops of edges of the complex the pattern of coordinates has the weights as points. -/
theorem countOn_ofVector (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v)
    (hM : K.HasEqualParity Ms) {μ : Finset (Finset V)} (hμ : μ ∈ Ms) :
    (ofVector hK hv).countOn μ = ∑ e ∈ μ, K.edgeWeight v e := by
  rw [countOn_eq_sum_count]
  exact Finset.sum_congr rfl fun e he => count_ofVector hK hv (hM.mem_edges μ hμ e he)

/-- The pattern of a vertex disc is spanning and connected. -/
theorem IsVertexDisc.isSpanning_ofVector (hK : K.IsPseudoManifold) (hM : K.HasEqualParity Ms)
    (hne : Ms.Nonempty) (hv : IsVertexDisc K Ms v) :
    (ofVector hK hv.admissible).IsSpanning Ms ∧ (ofVector hK hv.admissible).IsConnected := by
  set Q := ofVector hK hv.admissible
  have hQR : Q.IsReduced := isReduced_ofVector hK hv.admissible
  have hon : ∀ μ ∈ Ms, Q.countOn μ = 1 := fun μ hμ =>
    (countOn_ofVector hK hv.admissible hM hμ).trans (hv.unit μ hμ)
  obtain ⟨μ, hμ⟩ := hne
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq (hon μ hμ).symm)
  obtain ⟨hzp, hzμ⟩ := Finset.mem_filter.1 hz
  obtain ⟨t, ht, hzt, hz2⟩ := K.mem_edges.1 (Q.mem_edges z hzp)
  have h1 : crossing v t z.1 = 1 := by
    rw [← hv.admissible.edgeWeight_eq hK ht hzt hz2]
    refine le_antisymm ?_ ?_
    · rw [← hv.unit μ hμ]
      exact Finset.single_le_sum (f := fun e => K.edgeWeight v e) (fun _ _ => Nat.zero_le _) hzμ
    · rw [← count_ofVector hK hv.admissible (Q.mem_edges z hzp)]
      exact Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨hzp, rfl⟩⟩
  have hQc : Q.IsConnected := hQR.isConnected_of_indecomposable ⟨z, hzp⟩
    fun u u' hu _ hadd => hv.vertex.eq_zero_or_eq_zero (isPrimitive_of_crossing_eq_one ht h1) hu
        fun s hs U hU =>
      (hadd s hs U hU).trans (coord_ofVector hK hv.admissible hs hU)
  obtain ⟨F, hF, hone⟩ := hM.isBoundaryEdge μ hμ z.1 hzμ
  refine ⟨⟨(hQc.isAcyclic_iff_eulerChar_eq_one hK
    ⟨F, z, isIncidence_of_mem_trianglesAt hzp hF, hone⟩).2 ?_, hon⟩, hQc⟩
  have h := two_mul_eulerChar_ofVector hK hv.admissible
  have he : (2 * ((∑ e ∈ K.edges, K.edgeWeight v e : ℕ) : ℤ) +
      2 * ((∑ s ∈ K.tets, ∑ U ∈ discParts s, v s U : ℕ) : ℤ)) =
      2 + ((∑ e ∈ K.edges, K.edgeWeight v e * (K.trianglesAt e).card : ℕ) : ℤ) := by
    exact_mod_cast hv.euler
  change 2 * Q.eulerChar = _ at h
  omega

/-- A vertex vector whose pattern is connected and spanning is a vertex disc. -/
theorem isVertexDisc_of_isSpanning (hK : K.IsPseudoManifold) (hM : K.HasEqualParity Ms)
    (hne : Ms.Nonempty) (hv : K.IsAdmissible v) (hvec : K.IsVertexVector v)
    (hspan : (ofVector hK hv).IsSpanning Ms) (hc : (ofVector hK hv).IsConnected) :
    IsVertexDisc K Ms v := by
  refine ⟨hv, fun μ hμ => (countOn_ofVector hK hv hM hμ).symm.trans (hspan.2 μ hμ), ?_, hvec⟩
  have h1 := (hc.isAcyclic_iff_eulerChar_eq_one hK ((isEssential_self_iff.2
      hspan).exists_boundary_incidence hM hne)).1
    hspan.1
  have h := two_mul_eulerChar_ofVector hK hv
  rw [h1] at h
  omega

end Canon.Complexity.NormalDisc
