import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.LayerList
import Canon.Published2.Prism.Basic

/-!
# The simplices of a prism in a layer

Over a simplex of marked vertices the layer between the two sides is the prism over the simplex.
It is filled by the simplices of the staircase triangulation.

## Main results

* `Published3.Links.stairMember_orderEmbOfFin`
-/

namespace Published3.Links

open Finset NormalSurfaces.Haken

/-- **The simplices of a layer are those of the staircase triangulation of a prism.** The simplex
at the vertex number `i` of a simplex `u` with `m + 1` vertices has the vertices
`v₀, …, vᵢ, wᵢ, …, wₘ`, in this order; the vertices `v_j` of the bottom are the copies of the
vertices of `u` on the first side and the vertices `w_j` of the top those on the second side. -/
theorem stairMember_orderEmbOfFin {n m : ℕ} (inS : Fin n → Bool) {u : Finset (Fin n)}
    (hu : u.card = m + 1) (i : Fin (m + 1)) :
    stairMember inS u (u.orderEmbOfFin hu i) = List.ofFn (Published2.Prism.vertices
      (fun j => layerLabel inS (u.orderEmbOfFin hu j) false)
      (fun j => layerLabel inS (u.orderEmbOfFin hu j) true) i) := by
  set e := u.orderEmbOfFin hu
  -- the vertices of the simplex, those of the bottom written `(j, 0)` and those of the top `(j, 1)`
  let c : Fin (m + 2) → Fin (m + 1) × Fin 2 := fun k =>
    (i.predAbove k, if k ≤ i.castSucc then 0 else 1)
  have hfst : ∀ k, ((c k).1 : ℕ) = if (k : ℕ) ≤ i then (k : ℕ) else k - 1 := fun k => by
    simp only [c, Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp <;> omega
  have hsnd : ∀ k, (c k).2 = if (k : ℕ) ≤ i then 0 else 1 := fun k => rfl
  -- both lists have the same members in the same order: first the bottom, then the top
  let r : Fin n × Fin 2 → Fin n × Fin 2 → Prop := fun p q => p.2 < q.2 ∨ p.2 = q.2 ∧ p.1 < q.1
  have hirr : Std.Irrefl r := ⟨fun p => by simp [r]⟩
  have hanti : Std.Antisymm r := ⟨fun p q h h' => by
    rcases h with h | h <;> rcases h' with h' | h' <;> omega⟩
  have hsort : ∀ (s : Finset (Fin n)) (b : Fin 2),
      (s.sort.map fun v => (v, b)).Pairwise r := fun s b =>
    List.pairwise_map.2 (s.sortedLT_sort.pairwise.imp fun h => .inr ⟨rfl, h⟩)
  have key : ((u.filter (· ≤ e i)).sort.map fun v => (v, (0 : Fin 2))) ++
      ((u.filter (e i ≤ ·)).sort.map fun v => (v, 1)) =
        List.ofFn fun k => (e (c k).1, (c k).2) := by
    refine List.Pairwise.eq_of_mem_iff (r := r) (List.pairwise_append.2
      ⟨hsort _ _, hsort _ _, by simp +contextual [r]⟩)
        (List.pairwise_ofFn.2 fun k l (hkl : (k : ℕ) < l) => ?_) fun ⟨v, b⟩ => ?_
    · simp only [r, e.lt_iff_lt]
      simp only [Fin.lt_def, hfst, hsnd]
      split_ifs <;> simp <;> omega
    · have hmem : ∀ v, v ∈ u ↔ ∃ j, e j = v := fun v => by
        rw [← Set.mem_range, range_orderEmbOfFin, mem_coe]
      simp only [List.mem_append, List.mem_map, mem_sort, mem_filter, List.mem_ofFn, Prod.mk.injEq,
        hmem]
      constructor
      · rintro (⟨_, ⟨⟨j, rfl⟩, h⟩, rfl, rfl⟩ | ⟨_, ⟨⟨j, rfl⟩, h⟩, rfl, rfl⟩)
        · have h' : (j : ℕ) ≤ i := e.le_iff_le.1 h
          exact ⟨j.castSucc, congrArg e (Fin.ext (by simp [hfst, h'])), by simp [hsnd, h']⟩
        · have h' : ¬ (j : ℕ) + 1 ≤ i := fun h' => absurd (e.le_iff_le.1 h : (i : ℕ) ≤ j) (by omega)
          exact ⟨j.succ, congrArg e (Fin.ext (by simp [hfst, h'])), by simp [hsnd, h']⟩
      · rintro ⟨k, rfl, rfl⟩
        by_cases h : (k : ℕ) ≤ i
        · exact .inl ⟨_, ⟨⟨_, rfl⟩, e.le_iff_le.2 (Fin.le_def.2 (by simp [hfst, h]))⟩, rfl,
            by simp [hsnd, h]⟩
        · refine .inr ⟨_, ⟨⟨_, rfl⟩, e.le_iff_le.2 (Fin.le_def.2 ?_)⟩, rfl, by simp [hsnd, h]⟩
          rw [hfst, if_neg h]
          omega
  have h := congrArg (List.map fun p : Fin n × Fin 2 => layerLabel inS p.1 (p.2 = 1)) key
  rw [List.map_append, List.map_map, List.map_map, List.map_ofFn] at h
  refine h.trans (congrArg List.ofFn (funext fun k => ?_))
  by_cases hk : k ≤ i.castSucc <;> simp [Published2.Prism.vertices, c, hk]

end Published3.Links
