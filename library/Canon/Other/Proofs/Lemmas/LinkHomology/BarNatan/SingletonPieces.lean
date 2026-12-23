import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LabelQuotient

/-!
# Gluing on pulled-back labels and single-label pieces

A gluing may be computed on coarser labels and pulled back. Pieces on single labels only shift the
degrees of a family that has each label once.

## Main results

* `BarNatan.amalgamate_eq_comap_map`, `BarNatan.amalgamate_singletons_add`.
-/

namespace Canon.BarNatan

open ComponentData

variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype A]

/-- A glued surface is the pullback of its image under a map of labels that identifies only glued
labels. -/
theorem amalgamate_eq_comap_map (ν : A → N) {X : Multiset (ComponentData A)}
    (hglue : ∀ a b, ν a = ν b → GluedTogether X a b) :
    amalgamate X = (amalgamate (X.map (ComponentData.map ν))).map (comap ν) := by
  rw [amalgamate_map_of_forall ν fun Q hQ Q' _ a ha b _ e => (hglue a b e Q hQ).1 ha,
    Multiset.map_map]
  refine ((Multiset.map_congr rfl fun Q hQ => ?_).trans (Multiset.map_id' _)).symm
  refine ComponentData.ext (Finset.ext fun b => ?_) rfl rfl
  simp only [Function.comp_apply, mem_comap_boundary, map_boundary, Finset.mem_image]
  exact ⟨fun ⟨a, ha, e⟩ => (hglue a b e Q hQ).1 ha, fun hb => ⟨b, hb, rfl⟩⟩

omit [Fintype A] in
/-- Pieces on single labels only change the degrees and dots of a family that has each label
once. -/
theorem amalgamate_singletons_add {F Z : Multiset (ComponentData A)}
    (hF : ∀ a, F.countP (fun p => a ∈ p.boundary) = 1)
    (hZ : ∀ z ∈ Z, ∃ a, z.boundary = {a}) :
    amalgamate (Z + F) = F.map fun Q => ⟨Q.boundary,
      Q.degree + ((Z.filter fun z => z.boundary ⊆ Q.boundary).map (·.degree)).sum,
      Q.dots + ((Z.filter fun z => z.boundary ⊆ Q.boundary).map (·.dots)).sum⟩ := by
  induction Z using Multiset.induction with
  | empty =>
    rw [zero_add, IsSeparated.amalgamate_eq fun a => (hF a).le]
    exact ((Multiset.map_congr rfl fun Q _ => by simp).trans (Multiset.map_id' _)).symm
  | cons z Z ih =>
    obtain ⟨a, ha⟩ := hZ z (Multiset.mem_cons_self _ _)
    have hm : ∀ (Q : ComponentData A), Meets z Q ↔ a ∈ Q.boundary := fun Q => by
      simp [meets_iff, ha]
    rw [Multiset.cons_add, amalgamate, Multiset.foldr_cons, ← amalgamate,
      ih fun w hw => hZ w (Multiset.mem_cons_of_mem hw), insertComponent_eq_map, Multiset.map_map]
    · refine Multiset.map_congr rfl fun Q _ => ?_
      simp only [Function.comp_apply, hm]
      by_cases h : a ∈ Q.boundary
      · rw [if_pos h, Multiset.filter_cons_of_pos _ (by simpa [ha] using h)]
        ext1
        · simp [ha, h]
        · simp only [add_degree, Multiset.map_cons, Multiset.sum_cons]
          omega
        · simp only [add_dots, Multiset.map_cons, Multiset.sum_cons]
          omega
      · rw [if_neg h, Multiset.filter_cons_of_neg _ (by simpa [ha] using h)]
    · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      simp only [hm]
      exact hF a

end Canon.BarNatan
