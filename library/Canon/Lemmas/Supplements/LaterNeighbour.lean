/-
An order of the vertices of an infinite graph in which each has a later neighbour.
-/
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
# Later neighbours

In a countable, locally finite graph without finite components the vertices can be numbered so that
each has a neighbour with a larger number.  Vertices come in the order in which larger and larger
finite sets cut them off from infinity, and among those cut off by one set the ones further from the
others come first.

## Main results

* `Supplements.exists_later_neighbour`: the numbers.
-/

open Set Relation

namespace Supplements

variable {V : Type*} {r : V → V → Prop} {F F' : Set V} {v w : V}

/-- The vertices that can be reached from `v` along edges off the set `F`. -/
def reach (r : V → V → Prop) (F : Set V) (v : V) : Set V :=
  {w | ReflTransGen (fun a b => r a b ∧ a ∉ F ∧ b ∉ F) v w}

/-- Fewer vertices can be reached off a larger set. -/
theorem reach_anti (h : F ⊆ F') : reach r F' v ⊆ reach r F v := fun w hw =>
  ReflTransGen.mono (r := fun a b => r a b ∧ a ∉ F' ∧ b ∉ F') (fun _ _ h1 =>
    ⟨h1.1, fun h2 => h1.2.1 (h h2), fun h2 => h1.2.2 (h h2)⟩) v w hw

/-- No other vertex can be reached from one in the set. -/
theorem reach_of_mem (h : v ∈ F) : reach r F v = {v} := by
  refine Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.2 .refl)
  rcases ReflTransGen.cases_head hw with rfl | ⟨_, h1, -⟩
  · rfl
  · exact absurd h h1.2.1

/-- The same vertices can be reached from each of them. -/
theorem reach_eq [Std.Symm r] (h : w ∈ reach r F v) : reach r F w = reach r F v := by
  have : Std.Symm fun a b => r a b ∧ a ∉ F ∧ b ∉ F :=
    ⟨fun a b h => ⟨Std.Symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
  exact Subset.antisymm (fun _ hu => h.trans hu) fun _ hu =>
    (ReflTransGen.stdSymm.symm _ _ h).trans hu

/-- A finite set of vertices cuts off finitely many from infinity. -/
theorem finite_setOf_finite_reach [Std.Symm r] (hf : ∀ v, {w | r v w}.Finite)
    (hout : ∀ C : Set V, C.Finite → C.Nonempty → ∃ v ∈ C, ∃ w ∉ C, r v w) (hF : F.Finite) :
    {v | (reach r F v).Finite}.Finite := by
  refine (hF.union (((hF.biUnion fun b _ => hf b).inter_of_left
    {a | (reach r F a).Finite}).biUnion fun a ha => ha.2)).subset fun v hv => ?_
  by_cases hvF : v ∈ F
  · exact Or.inl hvF
  obtain ⟨a, ha, b, hb, hab⟩ := hout _ hv ⟨v, ReflTransGen.refl⟩
  have haF : a ∉ F := by
    rcases ReflTransGen.cases_tail ha with rfl | ⟨_, -, h1⟩
    · exact hvF
    · exact h1.2.2
  have hbF : b ∈ F := by_contra fun h => hb (ha.tail ⟨hab, haF, h⟩)
  have he := reach_eq ha
  exact Or.inr (mem_iUnion₂.2 ⟨a, ⟨mem_iUnion₂.2 ⟨b, hbF, Std.Symm.symm _ _ hab⟩,
    show (reach r F a).Finite from he ▸ hv⟩, he ▸ ReflTransGen.refl⟩)

/-- **Later neighbours.**  Let a graph on a countable set be locally finite, and let an edge leave
each finite set of vertices.  Then the vertices can be numbered so that each has a neighbour with a
larger number. -/
theorem exists_later_neighbour [Countable V] [Std.Symm r] (hf : ∀ v, {w | r v w}.Finite)
    (hout : ∀ C : Set V, C.Finite → C.Nonempty → ∃ v ∈ C, ∃ w ∉ C, r v w) :
    ∃ e : V → ℕ, Function.Injective e ∧ ∀ v, ∃ w, r v w ∧ e v < e w := by
  classical
  obtain ⟨ν, hν⟩ := exists_injective_nat V
  let F : ℕ → Set V := fun n => {v | ν v < n}
  have hF : ∀ n, (F n).Finite := fun n => Finite.of_injOn (f := ν) (t := Iio n)
    (fun _ h => h) hν.injOn (finite_Iio n)
  have hmono : ∀ {m n}, m ≤ n → F m ⊆ F n := fun h _ hv => lt_of_lt_of_le hv h
  -- the level of a vertex: the first set that cuts it off from infinity
  have hex : ∀ v, ∃ n, (reach r (F n) v).Finite := fun v =>
    ⟨ν v + 1, (reach_of_mem (r := r) (F := F (ν v + 1)) (Nat.lt_succ_self _)) ▸ finite_singleton v⟩
  let l : V → ℕ := fun v => Nat.find (hex v)
  have hl : ∀ v n, l v ≤ n ↔ (reach r (F n) v).Finite := fun v n =>
    ⟨fun h => (Nat.find_spec (hex v)).subset (reach_anti (hmono h)), fun h => Nat.find_min' _ h⟩
  have hfin : ∀ n, {v | l v ≤ n}.Finite := fun n => by
    simpa only [hl] using finite_setOf_finite_reach hf hout (hF n)
  have hpos : ∀ v, 0 < l v := fun v => by
    by_contra h
    have h0 := (hl v 0).1 (not_lt.1 h)
    obtain ⟨a, ha, b, hb, hab⟩ := hout _ h0 ⟨v, ReflTransGen.refl⟩
    exact hb (ha.tail ⟨hab, Nat.not_lt_zero _, Nat.not_lt_zero _⟩)
  -- the number of steps to a vertex of larger level
  let P : ℕ → ℕ → V → Prop := fun n => Nat.rec (motive := fun _ => V → Prop)
    (fun v => n < l v) fun _ p v => ∃ w, (r v w ∧ v ∉ F (n - 1) ∧ w ∉ F (n - 1)) ∧ p w
  have hP : ∀ v, ∃ k, P (l v) k v := fun v => by
    have hinf : (reach r (F (l v - 1)) v).Infinite := fun h => by
      have h1 := (hl v (l v - 1)).2 h
      have h2 := hpos v
      omega
    obtain ⟨w, hw, hlw⟩ := (hinf.sdiff (hfin (l v))).nonempty
    replace hlw : l v < l w := not_le.1 hlw
    generalize hn : l v = n at hw hlw ⊢
    clear hn hinf
    induction hw using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hlw⟩
    | head h1 _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, h1, hk⟩
  choose d hd using fun v => exists_minimal_of_wellFoundedLT (fun k => P (l v) k v) (hP v)
  let K : V → ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ) := fun v => toLex (l v, toLex (OrderDual.toDual (d v), ν v))
  have hK : Function.Injective K := fun v w h => hν (by
    have h1 := congrArg (fun x => (ofLex (ofLex x).2).2) h
    exact h1)
  have hKfin : ∀ v, {u | K u < K v}.Finite := fun v => (hfin (l v)).subset fun u hu => by
    rcases Prod.Lex.toLex_lt_toLex.1 hu with h | h
    exacts [h.le, h.1.le]
  have hlt : ∀ u v, K u < K v → {x | K x < K u}.ncard < {x | K x < K v}.ncard := fun u v h =>
    ncard_lt_ncard ⟨fun x hx => lt_trans hx h, fun h1 => lt_irrefl (K u) (h1 h)⟩ (hKfin v)
  refine ⟨fun v => {u | K u < K v}.ncard, fun u v h => hK ?_, fun v => ?_⟩
  · rcases lt_trichotomy (K u) (K v) with h1 | h1 | h1
    exacts [absurd h (hlt _ _ h1).ne, h1, absurd h (hlt _ _ h1).ne']
  · have hv := (hd v).prop
    obtain ⟨k, hk⟩ : ∃ k, d v = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
      lt_irrefl (l v) (h ▸ hv :)
    rw [hk] at hv
    obtain ⟨w, hvw, hw⟩ := hv
    refine ⟨w, hvw.1, hlt _ _ (Prod.Lex.toLex_lt_toLex.2 ?_)⟩
    by_cases hlw : l v < l w
    · exact Or.inl hlw
    have he : l v = l w := by
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 hlw)
      have h1 := (hl w (l v - 1)).1 (by omega)
      rw [reach_eq (v := v) (ReflTransGen.single hvw)] at h1
      have h2 := (hl v (l v - 1)).2 h1
      have h3 := hpos v
      omega
    refine Or.inr ⟨he, Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)⟩
    refine OrderDual.toDual_lt_toDual.2 (lt_of_le_of_lt (b := k) ?_ (by omega))
    exact not_lt.1 fun h => (hd w).not_prop_of_lt h (he ▸ hw)

end Supplements
