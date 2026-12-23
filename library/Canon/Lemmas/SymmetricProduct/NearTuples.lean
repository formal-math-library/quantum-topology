/-
Tuples that agree off a small set.
-/
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Tuples that agree off a small set

If two points of a symmetric product have the same points off a small set, then they are near each
other.

## Main results

* `SymmetricProductSpace.exists_mk_eq_of_count_eq`: they have orderings that agree off the set.
* `SymmetricProductSpace.exists_mem_nhds_forall_count_eq`: they are near each other.
-/

open Set SymmetricProductSpace Topology Metric Filter Uniformity

namespace SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

open Classical in
/-- Tuples with the same points off a set have orderings that agree off this set. -/
theorem exists_mk_eq_of_count_eq {D : Set S} {v v' : SymmetricProductSpace S g}
    (h : ∀ p ∉ D, (points v).count p = (points v').count p) : ∃ p p' : Fin g → S,
      mk p = v ∧ mk p' = v' ∧ ∀ i, p i = p' i ∨ p i ∈ D ∧ p' i ∈ D := by
  have h1 (L : List S) (hL : L.length = g) :
      ∃ p : Fin g → S, List.ofFn p = L ∧ ∀ i : Fin g, p i = L[i] := by
    subst hL
    exact ⟨fun i => L[i], List.ofFn_getElem, fun i => rfl⟩
  set l := ((points v).filter (· ∉ D)).toList with hl
  have h5 (v : SymmetricProductSpace S g) (x : S) (hx : x ∈ ((points v).filter (· ∈ D)).toList) :
      x ∈ D := (Multiset.mem_filter.1 (Multiset.mem_toList.1 hx)).2
  have h2 : ((l ++ ((points v).filter (· ∈ D)).toList : List S) : Multiset S) = points v := by
    rw [← Multiset.coe_add, add_comm, Multiset.coe_toList, Multiset.coe_toList,
      Multiset.filter_add_not]
  have h3 : ((l ++ ((points v').filter (· ∈ D)).toList : List S) : Multiset S) = points v' := by
    have h4 : (points v).filter (· ∉ D) = (points v').filter (· ∉ D) := by
      ext p
      simp only [Multiset.count_filter]
      by_cases hp : p ∈ D
      · simp [hp]
      · simp [hp, h p hp]
    rw [← Multiset.coe_add, add_comm, Multiset.coe_toList, Multiset.coe_toList, h4,
      Multiset.filter_add_not]
  obtain ⟨p, hp, hp'⟩ := h1 _ (by rw [← Multiset.coe_card, h2, card_points])
  obtain ⟨q, hq, hq'⟩ := h1 _ (by rw [← Multiset.coe_card, h3, card_points])
  refine ⟨p, q, ext (by rw [points_mk, hp, h2]), ext (by rw [points_mk, hq, h3]), fun i => ?_⟩
  rw [hp', hq']
  by_cases hi : i < l.length
  · exact .inl (by simp [hi])
  · refine .inr ⟨?_, ?_⟩
    all_goals
      simp only [Fin.getElem_fin, List.getElem_append, hi, dite_false]
      exact h5 _ _ (List.getElem_mem _)

open Classical in
/-- **Tuples that agree off a small set** are near each other. -/
theorem exists_mem_nhds_forall_count_eq [CompactSpace S] [T2Space S] (z : S)
    {O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g)}
    (hO : O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g))) : ∃ V ∈ 𝓝 z,
      ∀ v v' : SymmetricProductSpace S g, (∀ p ∉ V, (points v).count p = (points v').count p) →
        (v, v') ∈ O := by
  let := uniformSpaceOfCompactR1 (γ := S)
  have h1 : Prod.map mk mk ⁻¹' O ∈ 𝓤 (Fin g → S) := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    have hc : Continuous (Prod.map mk mk : (Fin g → S) × (Fin g → S) → _) :=
      isQuotientMap_mk.continuous.prodMap isQuotientMap_mk.continuous
    refine hc.tendsto_nhdsSet (s := diagonal (Fin g → S)) (fun x hx => ?_) hO
    exact congrArg mk hx
  rw [Pi.uniformity, mem_iInf_of_finite] at h1
  obtain ⟨t, ht, ht'⟩ := h1
  choose V hV hVt using ht
  have h2 : (⋂ i, V i) ∈ 𝓝 (z, z) := by
    have h3 := iInter_mem.2 hV
    rw [← nhdsSet_diagonal_eq_uniformity] at h3
    exact mem_nhdsSet_iff_forall.1 h3 (z, z) rfl
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h2
  refine ⟨A ∩ B, inter_mem hA hB, fun v v' h => ?_⟩
  obtain ⟨p, p', rfl, rfl, hp⟩ := exists_mk_eq_of_count_eq h
  have h4 : (p, p') ∈ ⋂ i, t i := mem_iInter.2 fun i => hVt i ?_
  · exact (ht' ▸ h4 : (p, p') ∈ Prod.map mk mk ⁻¹' O)
  rcases hp i with hp | hp
  · have h5 := mem_iInter.1 (refl_mem_uniformity (iInter_mem.2 hV) (x := p i)) i
    simpa [hp] using h5
  · exact mem_iInter.1 (hAB ⟨hp.1.1, hp.2.2⟩) i

end SymmetricProductSpace
