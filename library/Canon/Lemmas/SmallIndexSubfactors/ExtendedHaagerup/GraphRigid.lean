import Canon.Lemmas.Subfactor.AsaedaHaagerupGramRigid
import Canon.PrincipalGraph.IndexBelowFive

/-!
# The extended Haagerup pair is determined by its numbers of paths of length two

Both extended Haagerup graphs are trees. For the class of the base vertex of the first and the
class not containing the base of the second, a matrix of natural numbers without zero rows whose
Gram matrix is that of the paths of length two is the adjacency matrix, up to a numbering of its
rows.

## Main statements

* `SmallIndexSubfactors.ExtendedHaagerup.extendedHaagerup_rigid`
* `SmallIndexSubfactors.ExtendedHaagerup.extendedHaagerupDual_rigid_odd`
-/

open PointedGraph Subfactor.AsaedaHaagerupGram

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- Distinct rows chosen in the columns of all neighbours give the adjacency matrix, when the
columns have the sizes of the neighbourhoods. -/
theorem exists_equiv_of_rows {m : ℕ} {U V : Type*} [Fintype U] (e : Fin m → V → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0) (A : U → V → ℕ) (hA : ∀ w v, A w v ≤ 1) (p : U → Prop)
    (hp : ∀ w v, A w v ≠ 0 → p w) (S : V → Finset (Fin m))
    (hS : ∀ j v, e j v = if j ∈ S v then 1 else 0)
    (hcard : ∀ v v', (S v ∩ S v').card = ∑ w, A w v * A w v') (t : U → Fin m)
    (ht : ∀ w w', p w → p w' → t w = t w' → w = w')
    (hmem : ∀ w v, A w v ≠ 0 → t w ∈ S v) :
    ∃ σ : Fin m ≃ {w // p w}, ∀ j v, e j v = A (σ j) v := by
  refine exists_equiv_of_image e hrow A hA p hp S hS t ht fun v => ?_
  symm
  refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hj
    exact hmem w v (Finset.mem_filter.1 hw).2
  · have h1 : (S v).card = ∑ w, A w v * A w v := by rw [← hcard, Finset.inter_self]
    rw [Finset.card_image_of_injOn fun w hw w' hw' h =>
      ht w w' (hp w v (Finset.mem_filter.1 hw).2) (hp w' v (Finset.mem_filter.1 hw').2) h, h1,
      Finset.card_filter]
    refine le_of_eq (Finset.sum_congr rfl fun w _ => ?_)
    have := hA w v
    rcases Nat.eq_zero_or_pos (A w v) with h | h
    · simp [h]
    · simp [show A w v = 1 by omega]

/-- The first graph: the vertices at even distance from the base. -/
abbrev EvenVertex : Type :=
  {v : Fin 14 // v ∈ ({0, 2, 4, 6, 8, 10, 11, 13} : Finset (Fin 14))}

/-- The second graph: the vertices at odd distance from the base. -/
abbrev DualOddVertex : Type :=
  {v : Fin 12 // v ∈ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12))}

/-- Edges of the first graph join the two classes. -/
theorem extendedHaagerup_bipartite : ∀ v w : Fin 14, extendedHaagerup.adj v w ≠ 0 →
    (v ∈ ({0, 2, 4, 6, 8, 10, 11, 13} : Finset (Fin 14)) ↔
      ¬ w ∈ ({0, 2, 4, 6, 8, 10, 11, 13} : Finset (Fin 14))) := by
  decide

/-- Edges of the second graph join the two classes. -/
theorem extendedHaagerupDual_bipartite : ∀ v w : Fin 12, extendedHaagerupDual.adj v w ≠ 0 →
    (v ∈ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12)) ↔
      ¬ w ∈ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12))) := by
  decide

/-- **The first graph is determined by its paths of length two at the class of the base.** -/
theorem extendedHaagerup_rigid (m : ℕ) (e : Fin m → EvenVertex → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : EvenVertex, ∑ j, e j v * e j v' =
      ∑ w, extendedHaagerup.adj v w * extendedHaagerup.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 14 // w ∉ ({0, 2, 4, 6, 8, 10, 11, 13} : Finset (Fin 14))},
      ∀ j v, e j v = extendedHaagerup.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, extendedHaagerup.adj v w * extendedHaagerup.adj v' w) hgram (by decide)
  have h1 : ∀ v v' : EvenVertex,
      ∑ w, extendedHaagerup.adj v w * extendedHaagerup.adj v' w = 1 →
      ∃ x, x ∈ S v ∧ x ∈ S v' := fun v v' h => by
    obtain ⟨x, hx, hx', -⟩ := exists_mem_of_card_inter_eq_one ((hcard v v').trans h)
    exact ⟨x, hx, hx'⟩
  obtain ⟨t₁, a₀, a₂⟩ := h1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  obtain ⟨t₃, b₂, b₄⟩ := h1 ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  obtain ⟨t₅, c₄, c₆⟩ := h1 ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide)
  obtain ⟨t₇, d₆, d₈⟩ := h1 ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide)
  obtain ⟨t₉, f₈, f₁₀⟩ := h1 ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  obtain ⟨t₁₂, g₁₁, g₁₃⟩ := h1 ⟨11, by decide⟩ ⟨13, by decide⟩ (by decide)
  have hne : ∀ {x y : Fin m} {v v' : EvenVertex}, x ∈ S v → y ∈ S v' →
      ∑ w, extendedHaagerup.adj v w * extendedHaagerup.adj v' w = 0 → x ≠ y :=
    fun hx hy h hxy => not_mem_of_card_inter_eq_zero ((hcard _ _).trans h) hx (hxy ▸ hy)
  -- the third neighbour of the centre
  obtain ⟨z, z₆, z₁₁⟩ := h1 ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
  obtain ⟨q, -, hq⟩ := exists_eq_pair
    (show (S ⟨6, by decide⟩).card = 2 by rw [← Finset.inter_self (S _), hcard]; decide) c₆
  have e₁₁ : t₇ ∈ S ⟨11, by decide⟩ := by
    rw [hq, Finset.mem_insert, Finset.mem_singleton] at d₆ z₆
    rcases d₆ with h | h
    · exact absurd h.symm (hne c₄ d₈ (by decide))
    rcases z₆ with h' | h'
    · exact absurd h'.symm (hne c₄ z₁₁ (by decide))
    rw [h, ← h']
    exact z₁₁
  let t : Fin 14 → Fin m :=
    ![t₁, t₁, t₁, t₃, t₁, t₅, t₁, t₇, t₁, t₉, t₁, t₁, t₁₂, t₁]
  have hmem : ∀ (w : Fin 14) (v : EvenVertex), extendedHaagerup.adj w v ≠ 0 → t w ∈ S v := by
    rintro w ⟨v, hv⟩ h
    fin_cases w <;> fin_cases hv <;>
      first
      | exact absurd h (by decide)
      | exact a₀ | exact a₂ | exact b₂ | exact b₄ | exact c₄ | exact c₆ | exact d₆ | exact d₈
      | exact e₁₁ | exact f₈ | exact f₁₀ | exact g₁₁ | exact g₁₃
  have hsep : ∀ w w' : Fin 14, w ∉ ({0, 2, 4, 6, 8, 10, 11, 13} : Finset (Fin 14)) →
      w' ∉ ({0, 2, 4, 6, 8, 10, 11, 13} : Finset (Fin 14)) → w ≠ w' →
      ∃ v v' : EvenVertex, extendedHaagerup.adj w v ≠ 0 ∧ extendedHaagerup.adj w' v' ≠ 0 ∧
        ∑ x, extendedHaagerup.adj v x * extendedHaagerup.adj v' x = 0 := by
    decide +kernel
  refine exists_equiv_of_rows e hrow (fun w v => extendedHaagerup.adj w v) (by decide)
    (fun w => w ∉ ({0, 2, 4, 6, 8, 10, 11, 13} : Finset (Fin 14)))
    (fun w v h => (extendedHaagerup_bipartite v w (by rwa [extendedHaagerup.adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [extendedHaagerup.adj_comm v, extendedHaagerup.adj_comm v'])) t (fun w w' hw hw' h => ?_)
    hmem
  by_contra hww
  obtain ⟨v, v', hv, hv', h0⟩ := hsep w w' hw hw' hww
  exact hne (hmem w v hv) (hmem w' v' hv') h0 h

/-- **The second graph is determined by its paths of length two at the odd class.** -/
theorem extendedHaagerupDual_rigid_odd (m : ℕ) (e : Fin m → DualOddVertex → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : DualOddVertex, ∑ j, e j v * e j v' =
      ∑ w, extendedHaagerupDual.adj v w * extendedHaagerupDual.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 12 // w ∉ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12))},
      ∀ j v, e j v = extendedHaagerupDual.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, extendedHaagerupDual.adj v w * extendedHaagerupDual.adj v' w) hgram
    (by decide)
  have h1 : ∀ v v' : DualOddVertex,
      ∑ w, extendedHaagerupDual.adj v w * extendedHaagerupDual.adj v' w = 1 →
      ∃ x, x ∈ S v ∧ x ∈ S v' := fun v v' h => by
    obtain ⟨x, hx, hx', -⟩ := exists_mem_of_card_inter_eq_one ((hcard v v').trans h)
    exact ⟨x, hx, hx'⟩
  obtain ⟨t₂, a₁, a₃⟩ := h1 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  obtain ⟨t₄, b₃, b₅⟩ := h1 ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  obtain ⟨t₆, c₅, c₇⟩ := h1 ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  obtain ⟨t₈, d₇, d₁₀⟩ := h1 ⟨7, by decide⟩ ⟨10, by decide⟩ (by decide)
  have hne : ∀ {x y : Fin m} {v v' : DualOddVertex}, x ∈ S v → y ∈ S v' →
      ∑ w, extendedHaagerupDual.adj v w * extendedHaagerupDual.adj v' w = 0 → x ≠ y :=
    fun hx hy h hxy => not_mem_of_card_inter_eq_zero ((hcard _ _).trans h) hx (hxy ▸ hy)
  have d₁₁ : t₈ ∈ S ⟨11, by decide⟩ := by
    obtain ⟨z, z₁₀, z₁₁⟩ := h1 ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide)
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1
      (show (S ⟨10, by decide⟩).card = 1 by rw [← Finset.inter_self (S _), hcard]; decide)
    rw [hq, Finset.mem_singleton] at d₁₀ z₁₀
    rw [d₁₀, ← z₁₀]
    exact z₁₁
  -- the ends at the first and at the seventh vertex
  obtain ⟨t₀, ht₀, hS₁⟩ := exists_eq_pair
    (show (S ⟨1, by decide⟩).card = 2 by rw [← Finset.inter_self (S _), hcard]; decide) a₁
  have e₁ : t₀ ∈ S ⟨1, by decide⟩ := by rw [hS₁]; simp
  obtain ⟨t₉, h₆, h₈, hS₇⟩ := exists_eq_triple
    (show (S ⟨7, by decide⟩).card = 3 by rw [← Finset.inter_self (S _), hcard]; decide) c₇ d₇
    (hne c₅ d₁₀ (by decide))
  have e₇ : t₉ ∈ S ⟨7, by decide⟩ := by rw [hS₇]; simp
  let t : Fin 12 → Fin m := ![t₀, t₀, t₂, t₀, t₄, t₀, t₆, t₀, t₈, t₉, t₀, t₀]
  have hmem : ∀ (w : Fin 12) (v : DualOddVertex),
      extendedHaagerupDual.adj w v ≠ 0 → t w ∈ S v := by
    rintro w ⟨v, hv⟩ h
    fin_cases w <;> fin_cases hv <;>
      first
      | exact absurd h (by decide)
      | exact e₁ | exact a₁ | exact a₃ | exact b₃ | exact b₅ | exact c₅ | exact c₇ | exact d₇
      | exact d₁₀ | exact d₁₁ | exact e₇
  have hsep : ∀ w w' : Fin 12, w ∉ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12)) →
      w' ∉ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12)) → w ≠ w' →
      (w = 0 ∧ w' = 2 ∨ w = 2 ∧ w' = 0 ∨ w = 9 ∧ w' = 6 ∨ w = 6 ∧ w' = 9 ∨
        w = 9 ∧ w' = 8 ∨ w = 8 ∧ w' = 9) ∨
      ∃ v v' : DualOddVertex,
        extendedHaagerupDual.adj w v ≠ 0 ∧ extendedHaagerupDual.adj w' v' ≠ 0 ∧
        ∑ x, extendedHaagerupDual.adj v x * extendedHaagerupDual.adj v' x = 0 := by
    decide +kernel
  refine exists_equiv_of_rows e hrow (fun w v => extendedHaagerupDual.adj w v) (by decide)
    (fun w => w ∉ ({1, 3, 5, 7, 10, 11} : Finset (Fin 12)))
    (fun w v h =>
      (extendedHaagerupDual_bipartite v w (by rwa [extendedHaagerupDual.adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [extendedHaagerupDual.adj_comm v, extendedHaagerupDual.adj_comm v'])) t
    (fun w w' hw hw' h => ?_) hmem
  by_contra hww
  rcases hsep w w' hw hw' hww with h' | ⟨v, v', hv, hv', h0⟩
  · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    exacts [ht₀ h, ht₀ h.symm, h₆ h, h₆ h.symm, h₈ h, h₈ h.symm]
  · exact hne (hmem w v hv) (hmem w' v' hv') h0 h

end ExtendedHaagerup

end SmallIndexSubfactors
