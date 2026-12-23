import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.GraphRigid

/-!
# The graph 2221 is determined by its numbers of paths of length two

For either class of vertices of 2221, a matrix of natural numbers without zero rows whose Gram
matrix is that of the paths of length two is the adjacency matrix, up to a numbering of its rows.

## Main statements

* `SmallIndexSubfactors.Izumi2221.izumi2221_rigid`
* `SmallIndexSubfactors.Izumi2221.izumi2221_rigid_odd`
-/

open PointedGraph Subfactor.AsaedaHaagerupGram

namespace SmallIndexSubfactors

namespace Izumi2221

/-- The vertices at even distance from the base. -/
abbrev EvenVertex : Type :=
  {v : Fin 8 // v ∈ ({0, 2, 4, 6} : Finset (Fin 8))}

/-- The vertices at odd distance from the base. -/
abbrev OddVertex : Type :=
  {v : Fin 8 // v ∈ ({1, 3, 5, 7} : Finset (Fin 8))}

/-- Edges join the two classes. -/
theorem izumi2221_bipartite : ∀ v w : Fin 8, izumi2221.adj v w ≠ 0 →
    (v ∈ ({0, 2, 4, 6} : Finset (Fin 8)) ↔ ¬ w ∈ ({0, 2, 4, 6} : Finset (Fin 8))) := by
  decide

/-- Edges join the two classes, read from the odd one. -/
theorem izumi2221_bipartite_odd : ∀ v w : Fin 8, izumi2221.adj v w ≠ 0 →
    (v ∈ ({1, 3, 5, 7} : Finset (Fin 8)) ↔ ¬ w ∈ ({1, 3, 5, 7} : Finset (Fin 8))) := by
  decide

/-- **2221 is determined by its paths of length two at the class of the base.** -/
theorem izumi2221_rigid (m : ℕ) (e : Fin m → EvenVertex → ℕ) (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : EvenVertex, ∑ j, e j v * e j v' =
      ∑ w, izumi2221.adj v w * izumi2221.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 8 // w ∉ ({0, 2, 4, 6} : Finset (Fin 8))},
      ∀ j v, e j v = izumi2221.adj (σ j) v := by
  -- no entry exceeds one: at the centre a larger one would be the only one of its column
  have hle : ∀ j v, e j v ≤ 1 := by
    intro j v
    by_contra hgt
    have hsq : ∑ i, e i v * e i v ≤ 4 := by
      rw [hgram]
      exact (show ∀ v : EvenVertex,
        ∑ w, izumi2221.adj v w * izumi2221.adj v w ≤ 4 by decide) v
    have hj : 2 * 2 ≤ e j v * e j v := Nat.mul_le_mul (by omega) (by omega)
    have hrest : ∀ i, i ≠ j → e i v = 0 := fun i hi => by
      by_contra h0
      have h := Finset.sum_le_univ_sum_of_nonneg (f := fun i => e i v * e i v) (s := {i, j})
        (fun _ => Nat.zero_le _)
      rw [Finset.sum_pair hi] at h
      have : 0 < e i v * e i v := Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨v', hv'⟩ : ∃ v' : EvenVertex,
        ∑ w, izumi2221.adj v w * izumi2221.adj v' w = 1 :=
      (show ∀ v : EvenVertex, ∃ v' : EvenVertex,
        ∑ w, izumi2221.adj v w * izumi2221.adj v' w = 1 by decide) v
    rw [← hgram, Finset.sum_eq_single j (fun i _ hi => by rw [hrest i hi, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h)] at hv'
    exact hgt (le_of_eq (Nat.eq_one_of_mul_eq_one_right hv'))
  obtain ⟨S, hS, hcard⟩ : ∃ S : EvenVertex → Finset (Fin m),
      (∀ j v, e j v = if j ∈ S v then 1 else 0) ∧
      ∀ v v', (S v ∩ S v').card = ∑ w, izumi2221.adj v w * izumi2221.adj v' w := by
    refine ⟨fun v => Finset.univ.filter fun j => e j v = 1, fun j v => ?_, fun v v' => ?_⟩
    · have := hle j v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> omega
    · rw [← hgram, ← Subfactor.HaagerupGram.sum_indicator_mul_indicator]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hle j v
      have := hle j v'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp_all <;> omega
  have h1 : ∀ v v' : EvenVertex,
      ∑ w, izumi2221.adj v w * izumi2221.adj v' w = 1 → ∃ x, x ∈ S v ∧ x ∈ S v' := fun v v' h => by
    obtain ⟨x, hx, hx', -⟩ := exists_mem_of_card_inter_eq_one ((hcard v v').trans h)
    exact ⟨x, hx, hx'⟩
  obtain ⟨t₁, a₀, a₂⟩ := h1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  obtain ⟨t₃, b₄, b₂⟩ := h1 ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)
  obtain ⟨t₅, c₆, c₂⟩ := h1 ⟨6, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hne : ∀ {x y : Fin m} {v v' : EvenVertex}, x ∈ S v → y ∈ S v' →
      ∑ w, izumi2221.adj v w * izumi2221.adj v' w = 0 → x ≠ y :=
    fun hx hy h hxy => not_mem_of_card_inter_eq_zero ((hcard _ _).trans h) hx (hxy ▸ hy)
  have h₁₃ := hne a₀ b₄ (by decide)
  have h₁₅ := hne a₀ c₆ (by decide)
  have h₃₅ := hne b₄ c₆ (by decide)
  -- the short arm is the fourth neighbour of the centre
  obtain ⟨t₇, d₂, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({t₁, t₃, t₅} : Finset (Fin m))) (t := S ⟨2, by decide⟩) (by
      have h : (S ⟨2, by decide⟩).card = 4 := by
        rw [← Finset.inter_self (S _), hcard]; decide
      exact Finset.card_le_three.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨h₇₁, h₇₃, h₇₅⟩ := hd
  let t : Fin 8 → Fin m := ![t₁, t₁, t₁, t₃, t₁, t₅, t₁, t₇]
  have hmem : ∀ (w : Fin 8) (v : EvenVertex), izumi2221.adj w v ≠ 0 → t w ∈ S v := by
    rintro w ⟨v, hv⟩ h
    fin_cases w <;> fin_cases hv <;>
      first
      | exact absurd h (by decide)
      | exact a₀ | exact a₂ | exact b₂ | exact b₄ | exact c₂ | exact c₆ | exact d₂
  refine ExtendedHaagerup.exists_equiv_of_rows e hrow (fun w v => izumi2221.adj w v) (by decide)
    (fun w => w ∉ ({0, 2, 4, 6} : Finset (Fin 8)))
    (fun w v h => (izumi2221_bipartite v w (by rwa [izumi2221.adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [izumi2221.adj_comm v, izumi2221.adj_comm v'])) t (fun w w' hw hw' h => ?_) hmem
  fin_cases w <;> fin_cases w' <;>
    first
    | rfl
    | exact absurd (by decide) hw
    | exact absurd (by decide) hw'
    | exact absurd h h₁₃ | exact absurd h h₁₃.symm | exact absurd h h₁₅
    | exact absurd h h₁₅.symm | exact absurd h h₃₅ | exact absurd h h₃₅.symm
    | exact absurd h h₇₁ | exact absurd h.symm h₇₁ | exact absurd h h₇₃
    | exact absurd h.symm h₇₃ | exact absurd h h₇₅ | exact absurd h.symm h₇₅

/-- **2221 is determined by its paths of length two at the odd class.** -/
theorem izumi2221_rigid_odd (m : ℕ) (e : Fin m → OddVertex → ℕ) (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : OddVertex, ∑ j, e j v * e j v' =
      ∑ w, izumi2221.adj v w * izumi2221.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 8 // w ∉ ({1, 3, 5, 7} : Finset (Fin 8))},
      ∀ j v, e j v = izumi2221.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, izumi2221.adj v w * izumi2221.adj v' w) hgram (by decide)
  obtain ⟨t₂, hc⟩ := Finset.card_eq_one.1
    (show (S ⟨7, by decide⟩).card = 1 by rw [← Finset.inter_self (S _), hcard]; decide)
  have hcentre : ∀ v : OddVertex,
      ∑ w, izumi2221.adj v w * izumi2221.adj (7 : Fin 8) w = 1 → t₂ ∈ S v := fun v h => by
    obtain ⟨x, hx, hx', -⟩ := exists_mem_of_card_inter_eq_one ((hcard v ⟨7, by decide⟩).trans h)
    rw [hc, Finset.mem_singleton] at hx'
    exact hx' ▸ hx
  have a₁ := hcentre ⟨1, by decide⟩ (by decide)
  have a₃ := hcentre ⟨3, by decide⟩ (by decide)
  have a₅ := hcentre ⟨5, by decide⟩ (by decide)
  have a₇ : t₂ ∈ S ⟨7, by decide⟩ := by simp [hc]
  have hend : ∀ v : OddVertex, ∑ w, izumi2221.adj v w * izumi2221.adj v w = 2 → t₂ ∈ S v →
      ∃ x, x ∈ S v ∧ x ≠ t₂ := fun v h hv => by
    obtain ⟨x, hx, hxS⟩ := exists_eq_pair
      (show (S v).card = 2 by rw [← Finset.inter_self (S _), hcard]; exact h) hv
    exact ⟨x, by simp [hxS], hx⟩
  obtain ⟨t₀, e₁, h₀⟩ := hend ⟨1, by decide⟩ (by decide) a₁
  obtain ⟨t₄, e₃, h₄⟩ := hend ⟨3, by decide⟩ (by decide) a₃
  obtain ⟨t₆, e₅, h₆⟩ := hend ⟨5, by decide⟩ (by decide) a₅
  have hdis : ∀ {x y : Fin m} {v v' : OddVertex}, x ∈ S v → y ∈ S v' → t₂ ∈ S v → t₂ ∈ S v' →
      ∑ w, izumi2221.adj v w * izumi2221.adj v' w = 1 → x ≠ t₂ → x ≠ y := by
    intro x y v v' hx hy ht ht' h hne hxy
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 ((hcard v v').trans h)
    have h1 := Finset.mem_inter.2 ⟨hx, hxy ▸ hy⟩
    have h2 := Finset.mem_inter.2 ⟨ht, ht'⟩
    rw [hz, Finset.mem_singleton] at h1 h2
    exact hne (h1.trans h2.symm)
  have h₀₄ := hdis e₁ e₃ a₁ a₃ (by decide) h₀
  have h₀₆ := hdis e₁ e₅ a₁ a₅ (by decide) h₀
  have h₄₆ := hdis e₃ e₅ a₃ a₅ (by decide) h₄
  let t : Fin 8 → Fin m := ![t₀, t₀, t₂, t₀, t₄, t₀, t₆, t₀]
  have hmem : ∀ (w : Fin 8) (v : OddVertex), izumi2221.adj w v ≠ 0 → t w ∈ S v := by
    rintro w ⟨v, hv⟩ h
    fin_cases w <;> fin_cases hv <;>
      first
      | exact absurd h (by decide)
      | exact a₁ | exact a₃ | exact a₅ | exact a₇ | exact e₁ | exact e₃ | exact e₅
  refine ExtendedHaagerup.exists_equiv_of_rows e hrow (fun w v => izumi2221.adj w v) (by decide)
    (fun w => w ∉ ({1, 3, 5, 7} : Finset (Fin 8)))
    (fun w v h => (izumi2221_bipartite_odd v w (by rwa [izumi2221.adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [izumi2221.adj_comm v, izumi2221.adj_comm v'])) t (fun w w' hw hw' h => ?_) hmem
  fin_cases w <;> fin_cases w' <;>
    first
    | rfl
    | exact absurd (by decide) hw
    | exact absurd (by decide) hw'
    | exact absurd h h₀ | exact absurd h.symm h₀ | exact absurd h h₄ | exact absurd h.symm h₄
    | exact absurd h h₆ | exact absurd h.symm h₆ | exact absurd h h₀₄ | exact absurd h h₀₄.symm
    | exact absurd h h₀₆ | exact absurd h h₀₆.symm | exact absurd h h₄₆
    | exact absurd h h₄₆.symm

end Izumi2221

end SmallIndexSubfactors
