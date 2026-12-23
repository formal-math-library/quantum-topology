/-
Acyclicity of complexes that flow onto a star.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.Chains
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Flows onto a star

Every face with a vertex of positive weight has a distinguished vertex `v` and a lighter vertex
`u` that may be adjoined; the pair does not change when `u` is adjoined or when vertices other
than `v` are left out, and the faces of weight zero may be coned off with a vertex `a`. Such a
complex is acyclic in every length: grade a face by `∑ (w x + 1)` over its vertices other than
`u`; in each grade coning with `u` is a contraction modulo the lower grades. This is the
combinatorial form of Hatcher's surgery flow.

## Main results

* `Acyclic.of_flow`
-/

namespace StableMappingClass.Acyclic

variable {V : Type*} [DecidableEq V]

/-- A complex with a flow onto the star of a vertex is acyclic in every length. -/
theorem of_flow {K : Set (Finset V)} (hK : IsLowerSet K) (w : V → ℕ)
    (Step : Finset V → V → V → Prop)
    (exists_step : ∀ σ ∈ K, ∀ x ∈ σ, w x ≠ 0 → ∃ v u, Step σ v u)
    (step_unique : ∀ σ ∈ K, ∀ v u v' u', Step σ v u → Step σ v' u' → v = v' ∧ u = u')
    (step_mem : ∀ σ ∈ K, ∀ v u, Step σ v u → v ∈ σ ∧ w u < w v ∧ insert u σ ∈ K)
    (step_insert : ∀ σ ∈ K, ∀ v u, Step σ v u → Step (insert u σ) v u)
    (step_subset : ∀ σ ∈ K, ∀ τ v u, Step σ v u → τ ⊆ σ → v ∈ τ → Step τ v u)
    {a : V} (hcone : ∀ σ ∈ K, (∀ x ∈ σ, w x = 0) → insert a σ ∈ K) (m : ℕ) :
    Acyclic K m := by
  classical
  let U : Finset V → V := fun σ => if h : ∃ v u, Step σ v u then h.choose_spec.choose else a
  let S : Finset V → ℕ := fun σ => ∑ x ∈ σ, (w x + 1)
  let r : Finset V → ℕ := fun σ => if ∃ v u, Step σ v u then S (σ.erase (U σ)) else 0
  have hU : ∀ σ ∈ K, ∀ v u, Step σ v u → U σ = u := fun σ hσ v u h => by
    have h' : ∃ v u, Step σ v u := ⟨v, u, h⟩
    simp only [U, dif_pos h']
    exact (step_unique σ hσ _ _ _ _ h'.choose_spec.choose_spec h).2
  have hr : ∀ σ ∈ K, ∀ v u, Step σ v u → r σ = S (σ.erase u) := fun σ hσ v u h => by
    simp only [r, if_pos (⟨v, u, h⟩ : ∃ v u, Step σ v u), hU σ hσ v u h]
  have hrS : ∀ σ, r σ ≤ S σ := fun σ => by
    simp only [r]
    split_ifs
    · exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    · exact Nat.zero_le _
  -- A face of a face of positive rank has smaller rank or is one of its pair.
  have face : ∀ σ ∈ K, ∀ v u, Step σ v u → ∀ τ ⊆ σ,
      r τ < r σ ∨ (v ∈ τ ∧ τ.erase u = σ.erase u) := by
    intro σ hσ v u h τ hτ
    obtain ⟨hv, hw, -⟩ := step_mem σ hσ v u h
    by_cases hvτ : v ∈ τ
    · rw [hr σ hσ v u h, hr τ (hK hτ hσ) v u (step_subset σ hσ τ v u h hτ hvτ)]
      rcases eq_or_ne (τ.erase u) (σ.erase u) with e | e
      · exact .inr ⟨hvτ, e⟩
      · obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.2 ⟨Finset.erase_subset_erase u hτ, e⟩)
        exact .inl (Finset.sum_lt_sum_of_subset (Finset.erase_subset_erase u hτ) hx hx'
          (Nat.succ_pos _) fun _ _ _ => Nat.zero_le _)
    · refine .inl (lt_of_le_of_lt (hrS τ) ?_)
      rw [hr σ hσ v u h]
      have hve : v ∈ σ.erase u := Finset.mem_erase.2 ⟨by rintro rfl; omega, hv⟩
      calc S τ ≤ S (insert u ((σ.erase u).erase v)) :=
            Finset.sum_le_sum_of_subset fun x hx => by
              have : x ≠ v := fun e => hvτ (e ▸ hx)
              have := hτ hx
              by_cases x = u <;> simp [*]
        _ = (w u + 1) + S ((σ.erase u).erase v) := Finset.sum_insert (by simp)
        _ < (w v + 1) + S ((σ.erase u).erase v) := by omega
        _ = S (σ.erase u) := Finset.add_sum_erase _ (fun x => w x + 1) hve
  let B : ℕ → Set (Finset V) := fun N => {σ ∈ K | r σ ≤ N}
  have main : ∀ N k z, z ∈ chainsOn (B N) k → bd z = 0 →
      ∃ y ∈ chainsOn K (k + 1), bd y = z := by
    intro N
    induction N with
    | zero =>
      intro k z hz hbd
      refine ⟨cone a z, cone_mem_chainsOn (fun σ hσ => hcone σ hσ.1 fun x hx => ?_) hz,
        by rw [bd_cone, hbd, map_zero, sub_zero]⟩
      by_contra hne
      obtain ⟨v, u, h⟩ := exists_step σ hσ.1 x hx hne
      obtain ⟨hv, hw, -⟩ := step_mem σ hσ.1 v u h
      have := hr σ hσ.1 v u h
      have : w v + 1 ≤ S (σ.erase u) := Finset.single_le_sum (f := fun x => w x + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨by rintro rfl; omega, hv⟩)
      have := hσ.2
      omega
    | succ N ih =>
      intro k z hz hbd
      let h : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) := Finsupp.linearCombination ℤ fun l =>
        if r l.toFinset = N + 1 then Finsupp.single (U l.toFinset :: l) 1 else 0
      have hh : ∀ l, h (Finsupp.single l 1) =
          if r l.toFinset = N + 1 then Finsupp.single (U l.toFinset :: l) 1 else 0 := fun l => by
        rw [Finsupp.linearCombination_single, one_smul]
      have top : ∀ σ, r σ = N + 1 → ∃ v u, Step σ v u := fun σ h => by
        by_contra hc
        simp only [r, if_neg hc] at h
        omega
      have hmem : ∀ l : List V, l.toFinset ∈ B (N + 1) → r l.toFinset = N + 1 →
          (U l.toFinset :: l).toFinset ∈ B (N + 1) := fun l hl htop => by
        obtain ⟨v, u, hst⟩ := top _ htop
        obtain ⟨hv, hw, hins⟩ := step_mem _ hl.1 v u hst
        rw [List.toFinset_cons, hU _ hl.1 v u hst]
        refine ⟨hins, le_of_eq ?_⟩
        rw [← htop, hr _ hins v u (step_insert _ hl.1 v u hst), hr _ hl.1 v u hst,
          Finset.erase_insert_eq_erase]
      have hhz : h z ∈ chainsOn (B (N + 1)) (k + 1) := by
        refine map_mem h (fun l hl => ?_) hz
        rw [hh]
        split_ifs with htop
        · exact single_mem_chainsOn 1 (by simp [hl.1]) (hmem l hl.2 htop)
        · exact zero_mem _
      have hlow : z - bd (h z) ∈ chainsOn (B N) k := by
        have key : ((LinearMap.id : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ)) - bd.comp h - h.comp bd) z ∈
            chainsOn (B N) k := by
          refine map_mem _ (fun l hl => ?_) hz
          obtain ⟨hlen, hlK, hlr⟩ := hl
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hh]
          rw [bd_single l, one_smul]
          by_cases htop : r l.toFinset = N + 1
          · obtain ⟨v, u, hst⟩ := top _ htop
            rw [if_pos htop, hU _ hlK v u hst, ← cone_single, bd_cone, sub_sub_cancel,
              bd_single, one_smul]
            refine map_mem (cone u - h) (fun t ht => ?_) (bdList_mem l)
            have hts : t.toFinset ⊆ l.toFinset := fun x hx =>
              List.mem_toFinset.2 (ht.2.subset (List.mem_toFinset.1 hx))
            rw [LinearMap.sub_apply, cone_single, hh]
            obtain ⟨hv, hw, hins⟩ := step_mem _ hlK v u hst
            have hins_r : r (insert u l.toFinset) = N + 1 := by
              rw [hr _ hins v u (step_insert _ hlK v u hst), Finset.erase_insert_eq_erase,
                ← hr _ hlK v u hst, htop]
            rcases face _ hins v u (step_insert _ hlK v u hst) (insert u t.toFinset)
              (Finset.insert_subset_insert u hts) with hlt | ⟨hvt, heq⟩
            · rw [if_neg, sub_zero]
              · refine single_mem_chainsOn 1 (by simp [← hlen, ← ht.1]) ?_
                rw [List.toFinset_cons]
                exact ⟨hK (Finset.insert_subset_insert u hts) hins, by omega⟩
              · intro htt
                rcases face _ hlK v u hst t.toFinset hts with hlt' | ⟨hvt, heq⟩
                · omega
                · have e : r (insert u t.toFinset) = r t.toFinset := by
                    have hst' := step_subset _ hlK _ v u hst hts hvt
                    rw [hr _ (hK (Finset.insert_subset_insert u hts) hins) v u
                      (step_insert _ (hK hts hlK) v u hst'), Finset.erase_insert_eq_erase,
                      hr _ (hK hts hlK) v u hst']
                  omega
            · have hvt' : v ∈ t.toFinset := by
                rcases Finset.mem_insert.1 hvt with rfl | hvt
                · omega
                · exact hvt
              have hst' := step_subset _ hlK _ v u hst hts hvt'
              rw [if_pos, hU _ (hK hts hlK) v u hst', sub_self]
              · exact zero_mem _
              · rw [hr _ (hK hts hlK) v u hst', ← hins_r,
                  hr _ hins v u (step_insert _ hlK v u hst), ← heq,
                  Finset.erase_insert_eq_erase]
          · rw [if_neg htop, map_zero, sub_zero]
            refine sub_mem (single_mem_chainsOn 1 hlen ⟨hlK, by omega⟩) ?_
            refine map_mem h (fun t ht => ?_) (bdList_mem l)
            rw [hh, if_neg]
            · exact zero_mem _
            · intro htt
              have hts : t.toFinset ⊆ l.toFinset := fun x hx =>
                List.mem_toFinset.2 (ht.2.subset (List.mem_toFinset.1 hx))
              by_cases hex : ∃ v u, Step l.toFinset v u
              · obtain ⟨v, u, hst⟩ := hex
                rcases face _ hlK v u hst t.toFinset hts with hlt | ⟨hvt, heq⟩
                · omega
                · rw [hr _ (hK hts hlK) v u (step_subset _ hlK _ v u hst hts hvt), heq,
                    ← hr _ hlK v u hst] at htt
                  exact htop htt
              · obtain ⟨v, u, hst⟩ := top _ htt
                obtain ⟨hv, hw, -⟩ := step_mem _ (hK hts hlK) v u hst
                exact hex (exists_step _ hlK v (hts hv) (by omega))
        simpa [LinearMap.sub_apply, hbd] using key
      obtain ⟨y, hy, hyz⟩ := ih k (z - bd (h z)) hlow (by simp [hbd])
      exact ⟨y + h z, add_mem hy (chainsOn_mono (fun _ hσ => hσ.1) _ hhz), by simp [hyz]⟩
  intro k _ z hz hbd
  exact main (z.support.sup fun l => r l.toFinset) k z
    (mem_chainsOn.2 fun l hl => ⟨(of_mem_support hz hl).1, (of_mem_support hz hl).2,
      Finset.le_sup (f := fun l : List V => r l.toFinset) hl⟩) hbd

end StableMappingClass.Acyclic
