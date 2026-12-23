import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.GroupObjects
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.GraphRigid
import Canon.PrincipalGraph.Pointed

/-!
# The graph with one arm of length three for each element of a group

The spoke graph of `ι` has a centre and, for each `g`, an arm `(g, 0) — (g, 1) — (g, 2) — centre`;
it is pointed at `(0, 0)`. Its paths of length two between the even vertices are the table of
the products with the generator of a near group, and either class of vertices determines it.

## Main definitions

* `FarTopology.Subfactor.spokeGraph`: the pointed graph.
* `FarTopology.Subfactor.spokeEvenEquiv`, `spokeOddEquiv`: the two classes.

## Main results

* `FarTopology.Subfactor.spokeGraph_rigid`, `spokeGraph_rigid_odd`
* `FarTopology.Subfactor.exists_finset_columns_of_one`
-/

open Subfactor.AsaedaHaagerupGram
open SmallIndexSubfactors.ExtendedHaagerup (exists_equiv_of_rows)

namespace FarTopology.Subfactor

/-- Columns with squares of sum at most four are indicators when each of those with four has an
odd inner product with another column. -/
theorem exists_finset_columns_of_one {V : Type*} {m : ℕ} (e : Fin m → V → ℕ) (g : V → V → ℕ)
    (hgram : ∀ v v', ∑ j, e j v * e j v' = g v v')
    (hdiag : ∀ v, g v v ≤ 3 ∨ g v v = 4 ∧ ∃ v', g v v' = 1) :
    ∃ S : V → Finset (Fin m), (∀ j v, e j v = if j ∈ S v then 1 else 0) ∧
      ∀ v v', (S v ∩ S v').card = g v v' := by
  classical
  have hle : ∀ j v, e j v ≤ 1 := by
    intro j v
    by_contra hgt
    have hj : 4 ≤ e j v * e j v :=
      (show 4 = 2 * 2 from rfl) ▸ Nat.mul_le_mul (by omega) (by omega)
    have hsum := Finset.single_le_sum (f := fun i => e i v * e i v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    rw [hgram] at hsum
    rcases hdiag v with h | ⟨h, v', hv'⟩
    · omega
    · have hrest : ∀ i, i ≠ j → e i v = 0 := fun i hi => by
        by_contra h0
        have h' := Finset.sum_le_univ_sum_of_nonneg (f := fun i => e i v * e i v) (s := {i, j})
          (fun _ => Nat.zero_le _)
        rw [Finset.sum_pair hi, hgram] at h'
        have : 0 < e i v * e i v := Nat.mul_pos (by omega) (by omega)
        omega
      rw [← hgram, Finset.sum_eq_single j (fun i _ hi => by rw [hrest i hi, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h)] at hv'
      exact hgt (le_of_eq (Nat.eq_one_of_mul_eq_one_right hv'))
  refine ⟨fun v => Finset.univ.filter fun j => e j v = 1, fun j v => ?_, fun v v' => ?_⟩
  · have := hle j v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> omega
  · rw [← hgram, ← Subfactor.HaagerupGram.sum_indicator_mul_indicator]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hle j v) with h | h <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hle j v') with h' | h' <;>
      simp [h, h']

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The adjacency of the spoke graph. -/
def spokeAdj : Option (ι × Fin 3) → Option (ι × Fin 3) → ℕ
  | some (g, i), some (h, j) =>
    if g = h ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then 1 else 0
  | some (_, i), none => if i = 2 then 1 else 0
  | none, some (_, j) => if j = 2 then 1 else 0
  | none, none => 0

variable (ι) in
/-- **The spoke graph**, pointed at the end of the arm of zero. -/
def spokeGraph [Zero ι] : PointedGraph (Option (ι × Fin 3)) where
  adj := spokeAdj
  adj_comm := by
    rintro (_ | ⟨g, i⟩) (_ | ⟨h, j⟩) <;> simp [spokeAdj, eq_comm, or_comm]
  base := some (0, 0)

/-- The class of the base: the two ends of the middle edge of each arm other than the middle. -/
def spokeEven : Option (ι × Fin 3) → Bool
  | some (_, i) => decide (i ≠ 1)
  | none => false

/-- The vertices of the class of the base: the ends and the neighbours of the centre. -/
def spokeEvenEquiv : ι ⊕ ι ≃ {w : Option (ι × Fin 3) // spokeEven w = true} where
  toFun := Sum.elim (fun g => ⟨some (g, 0), rfl⟩) fun g => ⟨some (g, 2), rfl⟩
  invFun
    | ⟨some (g, i), _⟩ => if i = 0 then .inl g else .inr g
    | ⟨none, h⟩ => absurd h Bool.false_ne_true
  left_inv := by rintro (g | g) <;> simp
  right_inv := by
    rintro ⟨_ | ⟨g, i⟩, h⟩
    · simp [spokeEven] at h
    · fin_cases i <;> first | rfl | simp [spokeEven] at h

/-- The vertices of the other class: the middles and the centre. -/
def spokeOddEquiv : ι ⊕ Unit ≃ {w : Option (ι × Fin 3) // spokeEven w = false} where
  toFun := Sum.elim (fun g => ⟨some (g, 1), rfl⟩) fun _ => ⟨none, rfl⟩
  invFun
    | ⟨some (g, _), _⟩ => .inl g
    | ⟨none, _⟩ => .inr ()
  left_inv := by rintro (g | g) <;> rfl
  right_inv := by
    rintro ⟨_ | ⟨g, i⟩, h⟩
    · rfl
    · fin_cases i <;> first | rfl | simp [spokeEven] at h

omit [Fintype ι] in
/-- Edges join the two classes. -/
theorem spokeGraph_bipartite [Zero ι] : ∀ v w, (spokeGraph ι).adj v w ≠ 0 →
    (spokeEven v = true ↔ ¬ spokeEven w = true) := by
  rintro (_ | ⟨g, i⟩) (_ | ⟨h, j⟩) hne
  · simp [spokeGraph, spokeAdj] at hne
  · simp [spokeGraph, spokeAdj] at hne
    subst hne
    simp [spokeEven]
  · simp [spokeGraph, spokeAdj] at hne
    subst hne
    simp [spokeEven]
  · fin_cases i <;> fin_cases j <;> simp [spokeGraph, spokeAdj] at hne <;> simp [spokeEven]

variable [AddCommGroup ι]

/-- The paths of length two between the vertices of the class of the base. -/
theorem spokeGraph_even_paths (a b : ι ⊕ ι) :
    ∑ x, (spokeGraph ι).adj (spokeEvenEquiv a).1 x * (spokeGraph ι).adj (spokeEvenEquiv b).1 x =
      rightTable a b := by
  rcases a with g | g <;> rcases b with h | h <;>
    simp [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three, spokeGraph, spokeAdj,
      spokeEvenEquiv, rightTable, ite_and]
  all_goals split_ifs <;> simp_all

/-- The paths of length two between the middles and the centre. -/
theorem spokeGraph_odd_paths (a b : ι ⊕ Unit) :
    ∑ x, (spokeGraph ι).adj (spokeOddEquiv a).1 x * (spokeGraph ι).adj (spokeOddEquiv b).1 x =
      match a, b with
      | .inl g, .inl h => if g = h then 2 else 0
      | .inr _, .inr _ => Fintype.card ι
      | _, _ => 1 := by
  rcases a with g | g <;> rcases b with h | h <;>
    simp [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three, spokeGraph, spokeAdj,
      spokeOddEquiv, ite_and]
  all_goals split_ifs <;> simp_all

omit [Fintype ι] in
/-- Only the base has no neighbour of the other class but the middle of its arm. -/
theorem spokeGraph_base_unique (w : Option (ι × Fin 3)) (hw : ¬ spokeEven w = false)
    (h : ∀ x : {x : Option (ι × Fin 3) // spokeEven x = false},
      x ≠ ⟨some (0, 1), rfl⟩ → (spokeGraph ι).adj w x = 0) : w = (spokeGraph ι).base := by
  rcases w with _ | ⟨g, i⟩
  · exact absurd rfl hw
  · fin_cases i
    · by_contra hne
      have hg : g ≠ 0 := fun hg => hne (by rw [hg]; rfl)
      have := h ⟨some (g, 1), rfl⟩
        fun h0 => hg (congrArg Prod.fst (Option.some.inj (congrArg Subtype.val h0)))
      simp [spokeGraph, spokeAdj] at this
    · exact absurd rfl hw
    · have := h ⟨none, rfl⟩
        fun h0 => absurd (congrArg Subtype.val h0) (by simp)
      simp [spokeGraph, spokeAdj] at this

/-- **The class of the base determines the spoke graph.** -/
theorem spokeGraph_rigid (m : ℕ)
    (e : Fin m → {w : Option (ι × Fin 3) // spokeEven w = true} → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v', ∑ j, e j v * e j v' =
      ∑ w, (spokeGraph ι).adj v.1 w * (spokeGraph ι).adj v'.1 w) :
    ∃ σ : Fin m ≃ {w : Option (ι × Fin 3) // ¬ spokeEven w = true},
      ∀ j v, e j v = (spokeGraph ι).adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, (spokeGraph ι).adj v.1 w * (spokeGraph ι).adj v'.1 w) hgram (fun v => by
      obtain ⟨a, rfl⟩ := spokeEvenEquiv.surjective v
      rw [spokeGraph_even_paths]
      rcases a with a | a <;> simp [rightTable])
  have hc : ∀ a b, (S (spokeEvenEquiv a) ∩ S (spokeEvenEquiv b)).card = rightTable a b :=
    fun a b => (hcard _ _).trans (spokeGraph_even_paths a b)
  choose t ht ht' _ using fun g => exists_mem_of_card_inter_eq_one
    ((hc (.inl g) (.inr g)).trans (by simp [rightTable]))
  have hX : ∀ g, ∃ c, c ≠ t g ∧ S (spokeEvenEquiv (.inr g)) = {t g, c} := fun g => by
    obtain ⟨x, hx, hxS⟩ := exists_eq_pair
      (show (S (spokeEvenEquiv (.inr g))).card = 2 by
        rw [← Finset.inter_self (S _), hc]; simp [rightTable]) (ht' g)
    exact ⟨x, hx, hxS⟩
  choose c hct hcS using hX
  have hcross : ∀ g h, g ≠ h → t g ∉ S (spokeEvenEquiv (.inr h)) := fun g h hgh =>
    not_mem_of_card_inter_eq_zero ((hc (.inl g) (.inr h)).trans (by simp [rightTable, hgh])) (ht g)
  have hcc : ∀ g h, c g = c h := by
    intro g h
    by_cases hgh : g = h
    · rw [hgh]
    obtain ⟨z, hz, hz', -⟩ := exists_mem_of_card_inter_eq_one
      ((hc (.inr g) (.inr h)).trans (by simp [rightTable, hgh]))
    have hzg : z ≠ t g := fun h0 => hcross g h hgh (h0 ▸ hz')
    have hzh : z ≠ t h := fun h0 => hcross h g (Ne.symm hgh) (h0 ▸ hz)
    rw [hcS, Finset.mem_insert, Finset.mem_singleton] at hz hz'
    exact (hz.resolve_left hzg).symm.trans (hz'.resolve_left hzh)
  have hne : ∀ g h, g ≠ h → t g ≠ t h := fun g h hgh h0 =>
    not_mem_of_card_inter_eq_zero ((hc (.inl g) (.inl h)).trans (by simp [rightTable, hgh]))
      (ht g) (h0 ▸ ht h)
  let row : Option (ι × Fin 3) → Fin m := fun w => w.elim (c 0) fun p => t p.1
  refine exists_equiv_of_rows e hrow (fun w v => (spokeGraph ι).adj w v.1)
    (fun w v => by
      rcases w with _ | ⟨g, i⟩ <;> rcases v with ⟨_ | ⟨h, j⟩, hv⟩ <;>
        simp [spokeGraph, spokeAdj] <;> split_ifs <;> omega)
    (fun w => ¬ spokeEven w = true)
    (fun w v h => (spokeGraph_bipartite v.1 w (by rwa [(spokeGraph ι).adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [(spokeGraph ι).adj_comm v.1, (spokeGraph ι).adj_comm v'.1])) row ?_ ?_
  · rintro (_ | ⟨g, i⟩) (_ | ⟨h, j⟩) hw hw' heq
    · rfl
    · exact absurd (hcc 0 h ▸ heq) (hct h)
    · exact absurd (hcc 0 g ▸ heq.symm) (hct g)
    · fin_cases i <;> simp [spokeEven] at hw
      fin_cases j <;> simp [spokeEven] at hw'
      by_cases hgh : g = h
      · rw [hgh]
      · exact absurd heq (hne g h hgh)
  · intro w v h
    obtain ⟨a, rfl⟩ := spokeEvenEquiv.surjective v
    rcases w with _ | ⟨g, i⟩ <;> rcases a with a | a
    · simp [spokeGraph, spokeAdj, spokeEvenEquiv] at h
    · change c 0 ∈ _
      rw [hcc 0 a, hcS]
      simp
    · simp [spokeGraph, spokeAdj, spokeEvenEquiv] at h
      obtain ⟨rfl, -⟩ := h
      exact ht g
    · simp [spokeGraph, spokeAdj, spokeEvenEquiv] at h
      obtain ⟨rfl, -⟩ := h
      exact ht' g

/-- **The class of the middles and the centre determines the spoke graph of four arms.** -/
theorem spokeGraph_rigid_odd (hι : Fintype.card ι = 4) (m : ℕ)
    (e : Fin m → {w : Option (ι × Fin 3) // spokeEven w = false} → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v', ∑ j, e j v * e j v' =
      ∑ w, (spokeGraph ι).adj v.1 w * (spokeGraph ι).adj v'.1 w) :
    ∃ σ : Fin m ≃ {w : Option (ι × Fin 3) // ¬ spokeEven w = false},
      ∀ j v, e j v = (spokeGraph ι).adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns_of_one e
    (fun v v' => ∑ w, (spokeGraph ι).adj v.1 w * (spokeGraph ι).adj v'.1 w) hgram (fun v => by
      obtain ⟨a, rfl⟩ := spokeOddEquiv.surjective v
      rw [spokeGraph_odd_paths]
      rcases a with a | a
      · simp
      · exact Or.inr ⟨hι, spokeOddEquiv (.inl 0), spokeGraph_odd_paths _ _⟩)
  have hc : ∀ a b, (S (spokeOddEquiv a) ∩ S (spokeOddEquiv b)).card = _ :=
    fun a b => (hcard _ _).trans (spokeGraph_odd_paths a b)
  choose b hb hb' _ using fun g => exists_mem_of_card_inter_eq_one
    ((hc (.inl g) (.inr ())).trans rfl)
  have hM : ∀ g, ∃ a, a ≠ b g ∧ S (spokeOddEquiv (.inl g)) = {b g, a} := fun g => by
    obtain ⟨x, hx, hxS⟩ := exists_eq_pair
      (show (S (spokeOddEquiv (.inl g))).card = 2 by
        rw [← Finset.inter_self (S _), hc]; simp) (hb g)
    exact ⟨x, hx, hxS⟩
  choose a hab haS using hM
  have hdis : ∀ g h, g ≠ h → ∀ x, x ∈ S (spokeOddEquiv (.inl g)) →
      x ∉ S (spokeOddEquiv (.inl h)) := fun g h hgh x hx =>
    not_mem_of_card_inter_eq_zero ((hc (.inl g) (.inl h)).trans (by simp [hgh])) hx
  have hmem : ∀ g, a g ∈ S (spokeOddEquiv (.inl g)) := fun g => by simp [haS]
  let row : Option (ι × Fin 3) → Fin m := fun w =>
    w.elim (a 0) fun p => if p.2 = 0 then a p.1 else b p.1
  refine exists_equiv_of_rows e hrow (fun w v => (spokeGraph ι).adj w v.1)
    (fun w v => by
      rcases w with _ | ⟨g, i⟩ <;> rcases v with ⟨_ | ⟨h, j⟩, hv⟩ <;>
        simp [spokeGraph, spokeAdj] <;> split_ifs <;> omega)
    (fun w => ¬ spokeEven w = false)
    (fun w v h => fun hw => by
      have := spokeGraph_bipartite v.1 w (by rwa [(spokeGraph ι).adj_comm])
      rw [v.2, hw] at this
      simp at this)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [(spokeGraph ι).adj_comm v.1, (spokeGraph ι).adj_comm v'.1])) row ?_ ?_
  · rintro (_ | ⟨g, i⟩) (_ | ⟨h, j⟩) hw hw' heq
    · rfl
    · exact absurd rfl hw
    · exact absurd rfl hw'
    · have hgh : g = h := by
        by_contra hgh
        refine hdis g h hgh (row (some (g, i))) ?_ (heq ▸ ?_)
        · simp only [row, Option.elim_some]
          split_ifs
          exacts [hmem g, hb g]
        · simp only [row, Option.elim_some]
          split_ifs
          exacts [hmem h, hb h]
      subst hgh
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd rfl hw
        | exact absurd rfl hw'
        | exact absurd heq (hab g)
        | exact absurd heq.symm (hab g)
  · intro w v h
    obtain ⟨x, rfl⟩ := spokeOddEquiv.surjective v
    rcases w with _ | ⟨g, i⟩ <;> rcases x with x | x
    · simp [spokeGraph, spokeAdj, spokeOddEquiv] at h
    · simp [spokeGraph, spokeAdj, spokeOddEquiv] at h
    · simp [spokeGraph, spokeAdj, spokeOddEquiv] at h
      obtain ⟨rfl, -⟩ := h
      fin_cases i
      exacts [hmem g, hb g, hb g]
    · simp [spokeGraph, spokeAdj, spokeOddEquiv] at h
      subst h
      exact hb' g

end FarTopology.Subfactor
