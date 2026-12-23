/-
The search for odd discs on lists is exact.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscCounts
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Key
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Vertex

/-!
# The search for odd discs

Admissible coordinates that are no sum of two give a connected pattern, so with Euler number one
and an odd count on the dual edges a disc; and a primitive vertex is no sum of two.  So the search
finds a disc that is odd on some values exactly when there is one among the bounded primitive
vertices.

## Main results

* `NormalSurfaces.Haken.IsMemberList.exists_of_hasOddDiscList`: what is found is an odd disc.
* `NormalSurfaces.Haken.IsMemberList.hasOddDiscList_of_exists`: odd vertices are found.

This file contains auxiliary lemmas only.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern NormalSurface TetrahedralGluing Finset

namespace NormalSurfaces.Haken

/-- The edges between the pairs of a list of pairs of numbers below `N`. -/
def avoidedEdges (N : ℕ) (z : List (ℕ × ℕ)) : Finset (Finset (Fin N)) :=
  ((univ : Finset (Fin N × Fin N)).filter fun q =>
    q.1 ≠ q.2 ∧ ((q.1 : ℕ), (q.2 : ℕ)) ∈ z).image fun q => {q.1, q.2}

/-- Membership in the avoided edges. -/
theorem mem_avoidedEdges {N : ℕ} {z : List (ℕ × ℕ)} {e : Finset (Fin N)} :
    e ∈ avoidedEdges N z ↔ ∃ u v : Fin N, u ≠ v ∧ ((u : ℕ), (v : ℕ)) ∈ z ∧ e = {u, v} := by
  simp [avoidedEdges, and_assoc, eq_comm (a := e)]

namespace IsMemberList

variable {N : ℕ} {ts : List (List ℕ)} {K : TetraComplex (Fin N)} {s l : List ℕ}
variable {z : List (ℕ × ℕ)} (h : IsMemberList ts K)
include h

/-- The test that the coordinates are no sum says so of their vector. -/
theorem hasNoSplitting_iff :
    hasNoSplitting ts l = true ↔ ∀ u u' : Finset (Fin N) → Finset (Fin N) → ℕ,
      K.IsAdmissible u → K.IsAdmissible u' →
      (∀ t ∈ K.tets, ∀ U ∈ discParts t, u t U + u' t U = vectorOfList N ts l t U) →
      (∀ t ∈ K.tets, ∀ U ∈ discParts t, u t U = 0) ∨
        ∀ t ∈ K.tets, ∀ U ∈ discParts t, u' t U = 0 := by
  have hk : ∀ {k}, k < 7 * ts.length → k / 7 < ts.length ∧ k % 7 < 7 ∧ 7 * (k / 7) + k % 7 = k :=
    fun {k} hk => ⟨by omega, Nat.mod_lt _ (by norm_num), Nat.div_add_mod k 7⟩
  have hrest : ∀ (a : List ℕ) {k}, k < 7 * ts.length →
      (restList ts l a).getD k 0 = l.getD k 0 - a.getD k 0 := fun a k hk => by
    rw [restList, List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]),
      List.getElem_map, List.getElem_range]
  simp only [hasNoSplitting, List.all_eq_true, isTrivialSummand, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, allBelow_iff, decide_eq_true_eq, Bool.and_eq_true,
    beq_iff_eq]
  constructor
  · intro H u u' hu hu' hadd
    set a := listOfVector ts u with ha
    have hval : ∀ k, k < 7 * ts.length → a.getD k 0 ≤ l.getD k 0 ∧
        (restList ts l a).getD k 0 = u' (memberSet N ts (k / 7)) (memberPart N ts (k / 7) (k % 7)) ∧
          a.getD k 0 = u (memberSet N ts (k / 7)) (memberPart N ts (k / 7) (k % 7)) := by
      intro k hk'
      obtain ⟨hi, hj, hkk⟩ := hk hk'
      have e := hadd _ (h.memberSet_mem hi) _ (h.memberPart_mem hi hj)
      have ea : a.getD k 0 = u (memberSet N ts (k / 7)) (memberPart N ts (k / 7) (k % 7)) := by
        rw [ha, listOfVector, List.getD_eq_getElem _ _
          (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range]
      rw [h.vectorOfList_apply hi hj, discEntry, hkk] at e
      rw [hrest a hk']
      omega
    have hle : ∀ k < 7 * ts.length, a.getD k 0 ≤ discTotal ts l := fun k hk' => by
      refine (hval k hk').1.trans ?_
      rw [discTotal, sumBelow_eq]
      exact Finset.single_le_sum (f := fun k => l.getD k 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hk')
    have hbox : a ∈ boxList (7 * ts.length) (discTotal ts l) := by
      have hlen : a.length = 7 * ts.length := by
        rw [ha, listOfVector, List.length_map, List.length_range]
      refine mem_boxList.2 ⟨hlen, fun x hx => ?_⟩
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.1 hx
      rw [← List.getD_eq_getElem _ 0 hk']
      exact hle k (hlen ▸ hk')
    have hta : isAdmissibleList ts a = true := h.isAdmissibleList_iff.2
      (isAdmissible_congr hu fun t ht U hU => (h.vectorOfList_listOfVector u t ht U hU).symm)
    have htr : isAdmissibleList ts (restList ts l a) = true := by
      refine h.isAdmissibleList_iff.2 (isAdmissible_congr hu' fun t ht U hU => ?_)
      obtain ⟨i, hi, rfl⟩ := h.mem_tets.1 ht
      rw [h.discParts_memberSet hi, Finset.mem_image] at hU
      obtain ⟨j, hj, rfl⟩ := hU
      rw [Finset.mem_range] at hj
      rw [h.vectorOfList_apply hi hj, discEntry, (hval (7 * i + j) (by omega)).2.1,
        show (7 * i + j) / 7 = i by omega, show (7 * i + j) % 7 = j by omega]
    have hzero : ∀ (g : Finset (Fin N) → Finset (Fin N) → ℕ) (b : List ℕ),
        (∀ k < 7 * ts.length,
          b.getD k 0 = g (memberSet N ts (k / 7)) (memberPart N ts (k / 7) (k % 7))) →
        (∀ k < 7 * ts.length, b.getD k 0 = 0) → ∀ t ∈ K.tets, ∀ U ∈ discParts t, g t U = 0 := by
      intro g b hb hb0 t ht U hU
      obtain ⟨i, hi, rfl⟩ := h.mem_tets.1 ht
      rw [h.discParts_memberSet hi, Finset.mem_image] at hU
      obtain ⟨j, hj, rfl⟩ := hU
      rw [Finset.mem_range] at hj
      have := hb (7 * i + j) (by omega)
      rw [hb0 _ (by omega), show (7 * i + j) / 7 = i by omega,
        show (7 * i + j) % 7 = j by omega] at this
      exact this.symm
    rcases H a hbox with e | e | e | e
    · exact absurd (fun k hk' => (hval k hk').1) e
    · exact absurd ⟨hta, htr⟩ e
    · exact Or.inl (hzero u a (fun k hk' => (hval k hk').2.2) e)
    · exact Or.inr (hzero u' _ (fun k hk' => (hval k hk').2.1) e)
  · intro H a _
    by_cases hle : ∀ i < 7 * ts.length, a.getD i 0 ≤ l.getD i 0
    swap
    · exact Or.inl hle
    by_cases hadm : isAdmissibleList ts a = true ∧ isAdmissibleList ts (restList ts l a) = true
    swap
    · exact Or.inr (Or.inl hadm)
    refine Or.inr (Or.inr ?_)
    refine (H _ _ (h.isAdmissibleList_iff.1 hadm.1) (h.isAdmissibleList_iff.1 hadm.2) ?_).imp
      (fun e k hk' => ?_) fun e k hk' => ?_
    · intro t ht U hU
      obtain ⟨i, hi, rfl⟩ := h.mem_tets.1 ht
      rw [h.discParts_memberSet hi, Finset.mem_image] at hU
      obtain ⟨j, hj, rfl⟩ := hU
      rw [Finset.mem_range] at hj
      simp only [h.vectorOfList_apply hi hj, discEntry, hrest a (show 7 * i + j < _ by omega)]
      have := hle (7 * i + j) (by omega)
      omega
    all_goals
      obtain ⟨hi, hj, hkk⟩ := hk hk'
      have e' := e _ (h.memberSet_mem hi) _ (h.memberPart_mem hi hj)
      rwa [h.vectorOfList_apply hi hj, discEntry, hkk] at e'

/-- The test of the free edges. -/
theorem isOffList_iff (hK : K.IsPseudoManifold) (hv : K.IsAdmissible (vectorOfList N ts l)) :
    isOffList N ts l z = true ↔ ∀ e ∈ avoidedEdges N z, (ofVector hK hv).count e = 0 := by
  have key : ∀ u v : Fin N, u ≠ v →
      (pointCount ts l u v = 0 ↔ (ofVector hK hv).count {u, v} = 0) := fun u v huv => by
    rw [h.pointCount_eq huv]
    by_cases he : ({u, v} : Finset (Fin N)) ∈ K.edges
    · rw [count_ofVector hK hv he]
    · have h0 : (ofVector hK hv).count {u, v} = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx (e : x.1 = {u, v}) =>
          he (e ▸ (ofVector hK hv).mem_edges x hx))
      rw [iff_true_right h0, edgeWeight, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
      intro t ht
      exact absurd (K.mem_edges.2 ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2,
        Finset.card_pair huv⟩) he
  simp only [isOffList, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq, not_lt]
  constructor
  · intro H e he
    obtain ⟨u, v, huv, hz, rfl⟩ := mem_avoidedEdges.1 he
    have h1 := H _ hz
    simp only [not_le.2 u.isLt, not_le.2 v.isLt, or_self, false_or, Fin.val_inj, huv] at h1
    exact (key u v huv).1 h1
  · rintro H ⟨u, v⟩ hz
    by_cases hlt : u < N ∧ v < N
    swap
    · exact Or.inl (by omega)
    by_cases huv : u = v
    · exact Or.inr (Or.inl huv)
    have hne : (⟨u, hlt.1⟩ : Fin N) ≠ ⟨v, hlt.2⟩ := fun e => huv (congrArg Fin.val e)
    exact Or.inr (Or.inr ((key _ _ hne).2 (H _ (mem_avoidedEdges.2 ⟨_, _, hne, hz, rfl⟩))))

/-- **What the search finds is an odd disc.** -/
theorem exists_of_hasOddDiscList (hK : K.IsPseudoManifold) (ht : hasOddDiscList N ts z = true) :
    ∃ w : Fin N → Fin N → ZMod 2,
      (∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, w a b + w b c = w a c) ∧
      ∃ v, ∃ hv : K.IsAdmissible v, (ofVector hK hv).IsOddSpanning (K.capEdges w) ∧
        (ofVector hK hv).IsConnected ∧ ∀ e ∈ avoidedEdges N z, (ofVector hK hv).count e = 0 := by
  simp only [hasOddDiscList, List.any_eq_true, Bool.and_eq_true] at ht
  obtain ⟨s, -, hs, l, -, hl, hoff⟩ := ht
  simp only [isOddDiscList, Bool.and_eq_true] at hl
  obtain ⟨hadm, heuler, hodd, hsplit⟩ := hl
  have hv := h.isAdmissibleList_iff.1 hadm
  rw [h.hasOddCap_iff hK hv] at hodd
  obtain ⟨F, x, hi, hF⟩ := exists_boundary_incidence_of_countOn_capEdges hodd
  have hc : (ofVector hK hv).IsConnected :=
    (isReduced_ofVector hK hv).isConnected_of_indecomposable ⟨x, hi.2.1⟩
      fun u u' hu hu' hadd => h.hasNoSplitting_iff.1 hsplit u u' hu hu' fun t ht U hU =>
        (hadd t ht U hU).trans (coord_ofVector hK hv ht hU)
  exact ⟨bitFun N s, h.isSideBits_iff.1 hs, _, hv,
    ⟨(hc.isAcyclic_iff_eulerChar_eq_one hK ⟨F, x, hi, hF⟩).2 ((h.isEulerOne_iff hK hv).1 heuler),
      hodd⟩, hc, (h.isOffList_iff hK hv).1 hoff⟩

/-- **Odd vertices are found.** -/
theorem hasOddDiscList_of_exists (hK : K.IsPseudoManifold) {w : Fin N → Fin N → ZMod 2}
    (hw : ∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, w a b + w b c = w a c)
    {v : Finset (Fin N) → Finset (Fin N) → ℕ} (hv : K.IsAdmissible v) (hvv : K.IsVertexVector v)
    (hprim : K.IsPrimitive v) (hodd : (ofVector hK hv).IsOddSpanning (K.capEdges w))
    (hc : (ofVector hK hv).IsConnected)
    (hoff : ∀ e ∈ avoidedEdges N z, (ofVector hK hv).count e = 0)
    (hbound : ∀ t ∈ K.tets, ∀ U ∈ discParts t, v t U ≤ 2 ^ (7 * K.tets.card)) :
    hasOddDiscList N ts z = true := by
  obtain ⟨s, hs, rfl⟩ := exists_bitFun_eq w
  simp only [hasOddDiscList, List.any_eq_true, Bool.and_eq_true]
  set l := listOfVector ts v with hl
  have hagree : ∀ t ∈ K.tets, ∀ U ∈ discParts t, vectorOfList N ts l t U = v t U :=
    h.vectorOfList_listOfVector v
  have hv' : K.IsAdmissible (vectorOfList N ts l) :=
    isAdmissible_congr hv fun t ht U hU => (hagree t ht U hU).symm
  refine ⟨s, hs, h.isSideBits_iff.2 hw, l, mem_boxList.2 ⟨?_, fun x hx => ?_⟩, ?_,
    (h.isOffList_iff hK hv').2 fun e he => ?_⟩
  · rw [hl, listOfVector, List.length_map, List.length_range]
  · rw [hl, listOfVector, List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [List.mem_range] at hk
    rw [← h.card_tets]
    have hi : k / 7 < ts.length := by omega
    exact hbound _ (h.memberSet_mem hi) _ (h.memberPart_mem hi (Nat.mod_lt _ (by norm_num)))
  obtain ⟨F, x, hinc, hF⟩ := exists_boundary_incidence_of_countOn_capEdges hodd.2
  have hχ := (hc.isAcyclic_iff_eulerChar_eq_one hK ⟨F, x, hinc, hF⟩).1 hodd.1
  simp only [isOddDiscList, Bool.and_eq_true]
  refine ⟨h.isAdmissibleList_iff.2 hv', (h.isEulerOne_iff hK hv').2 ?_,
    (h.hasOddCap_iff hK hv').2 ?_, h.hasNoSplitting_iff.2 fun u u' hu _ hadd => ?_⟩
  · have e₁ := eulerChar_ofVector hK hv
    have e₂ := eulerChar_ofVector hK hv'
    rw [show ∑ t ∈ K.tets, ∑ U ∈ discParts t, vectorOfList N ts l t U =
        ∑ t ∈ K.tets, ∑ U ∈ discParts t, v t U from
      Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun U hU => hagree t ht U hU] at e₂
    simp only [edgeWeight_congr (K := K) hagree] at e₂
    omega
  · rw [← hodd.2, countOn_ofVector_capEdges, countOn_ofVector_capEdges]
    simp only [edgeWeight_congr (K := K) hagree]
  · exact hvv.eq_zero_or_eq_zero hprim hu fun t ht U hU =>
      (hadd t ht U hU).trans (hagree t ht U hU)
  by_cases hm : e ∈ K.edges
  · rw [count_ofVector hK hv' hm, edgeWeight_congr (K := K) hagree, ← count_ofVector hK hv hm]
    exact hoff e he
  · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx e' =>
      hm (e' ▸ (ofVector hK hv').mem_edges x hx))

end IsMemberList

end NormalSurfaces.Haken
