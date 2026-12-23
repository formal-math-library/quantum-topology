/-
The crossings of a path, read from both ends.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopPairing

/-!
# The crossings of a path and the stretches between them

Each crossing of a path splits it; the crossings of the path backwards are the same in the
opposite order; between two neighbouring crossings, and before the first and after the last, the
path is flat.

## Main results

* `LowDimensionalTopology.Tower.exists_split_of_cuts`, `LowDimensionalTopology.Tower.getElem?_cuts_reverse`.
* `LowDimensionalTopology.Tower.exists_segment`: the flat stretches.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*} {X : V → V → Prop}

/-- The crossings of a path with a marked pair. -/
theorem cuts_split {u v : List V} {a b : V} (hab : X a b) :
    cuts X (u ++ a :: b :: v) =
      cuts X (u ++ [a]) ++
        (u ++ [a], b) :: (cuts X (b :: v)).map fun p => (u ++ a :: p.1, p.2) := by
  rw [cuts_append, cuts, if_pos hab]
  simp [List.map_map, Function.comp_def]

open Classical in
/-- A crossing splits the path. -/
theorem exists_split_of_cuts : ∀ {w : List V} {i : ℕ} {x : List V × V},
    (cuts X w)[i]? = some x → ∃ u a v, x.1 = u ++ [a] ∧ w = u ++ a :: x.2 :: v ∧ X a x.2 ∧
      (cuts X (u ++ [a])).length = i
  | [], i, x, h => by simp [cuts] at h
  | [a], i, x, h => by simp [cuts] at h
  | a :: b :: w, i, x, h => by
    have rest : ∀ j, ((cuts X (b :: w)).map fun p => (a :: p.1, p.2))[j]? = some x →
        ∃ u c v, x.1 = u ++ [c] ∧ a :: b :: w = u ++ c :: x.2 :: v ∧ X c x.2 ∧
          (cuts X (u ++ [c])).length = (if X a b then 1 else 0) + j := by
      intro j hj
      rw [List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨y, hy, rfl⟩ := hj
      obtain ⟨u, c, v, e₁, e₂, e₃, e₄⟩ := exists_split_of_cuts hy
      refine ⟨a :: u, c, v, by simp [e₁], by simp [e₂], e₃, ?_⟩
      obtain ⟨t, ht⟩ : ∃ t, u ++ [c] = b :: t := by
        rcases u with _ | ⟨z, u⟩
        · exact ⟨[], by simpa using (List.cons.inj e₂).1.symm⟩
        · exact ⟨u ++ [c], by simpa using (List.cons.inj e₂).1.symm⟩
      rw [List.cons_append, ht, cuts, List.length_append, List.length_map, ← ht, e₄]
      split_ifs <;> rfl
    rw [cuts] at h
    by_cases hab : X a b
    · rcases i with _ | i
      · simp [hab] at h
        subst h
        exact ⟨[], a, w, rfl, rfl, hab, by simp [cuts]⟩
      · simp only [hab, if_true, List.singleton_append, List.getElem?_cons_succ] at h
        simpa [hab, Nat.add_comm] using rest i h
    · simp only [hab, if_false, List.nil_append] at h
      simpa [hab] using rest i h

/-- A path crosses less often than it has vertices. -/
theorem length_cuts_le : ∀ w : List V, (cuts X w).length ≤ w.length - 1
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: w => by
    have := length_cuts_le (b :: w)
    rw [cuts, List.length_append, List.length_map]
    simp only [List.length_cons] at this ⊢
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- A path has as many crossings backwards. -/
theorem length_cuts_reverse (hsymm : ∀ a b, X a b → X b a) :
    ∀ w : List V, (cuts X w.reverse).length = (cuts X w).length
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    have ih := length_cuts_reverse hsymm (b :: w)
    rw [List.reverse_cons] at ih
    rw [show (a :: b :: w).reverse = w.reverse ++ b :: [a] by simp, length_cuts_append, ih]
    by_cases hab : X a b
    · simp [hab, hsymm _ _ hab, cuts, Nat.add_comm]
    · simp [hab, show ¬ X b a from fun e => hab (hsymm _ _ e), cuts]

/-- **The crossings backwards** come in the opposite order. -/
theorem getElem?_cuts_reverse (hsymm : ∀ a b, X a b → X b a) {u v : List V} {a b : V}
    (hab : X a b) :
    (cuts X (u ++ a :: b :: v).reverse)[(cuts X (u ++ a :: b :: v)).length - 1 -
      (cuts X (u ++ [a])).length]? = some (v.reverse ++ [b], a) := by
  have h₁ := cuts_split (u := v.reverse) (v := u.reverse) (hsymm _ _ hab)
  have e : (u ++ a :: b :: v).reverse = v.reverse ++ b :: a :: u.reverse := by simp
  have h₂ : (cuts X (u ++ a :: b :: v)).length - 1 - (cuts X (u ++ [a])).length =
      (cuts X (v.reverse ++ [b])).length := by
    rw [show v.reverse ++ [b] = (b :: v).reverse by simp, length_cuts_reverse hsymm, cuts_split hab]
    simp only [List.length_append, List.length_cons, List.length_map]
    omega
  rw [e, h₂, h₁, List.getElem?_append_right le_rfl]
  simp

/-- The path up to its first crossing. -/
theorem exists_first_cut : ∀ {w : List V} {c : V}, w.head? = some c →
    (cuts X w = [] ∧ IsFlat X w) ∨ ∃ seg b, (cuts X w)[0]? = some (seg, b) ∧ IsFlat X seg ∧
      seg.head? = some c ∧ seg <+: w
  | [], _, h => by simp at h
  | [a], c, _ => Or.inl ⟨rfl, List.isChain_singleton a⟩
  | a :: b :: w, c, h => by
    obtain rfl : a = c := by simpa using h
    by_cases hab : X a b
    · exact Or.inr ⟨[a], b, by simp [cuts, hab], List.isChain_singleton a, rfl,
        List.prefix_append [a] (b :: w)⟩
    rcases exists_first_cut (w := b :: w) rfl with ⟨h₀, h₁⟩ | ⟨seg, b', h₀, h₁, h₂, h₃⟩
    · exact Or.inl ⟨by simp [cuts, hab, h₀], List.isChain_cons_cons.2 ⟨hab, h₁⟩⟩
    · refine Or.inr ⟨a :: seg, b', by simp [cuts, hab, List.getElem?_map, h₀], ?_, rfl,
        List.cons_prefix_cons.2 ⟨rfl, h₃⟩⟩
      obtain ⟨t, rfl⟩ := exists_eq_cons h₂
      exact List.isChain_cons_cons.2 ⟨hab, h₁⟩

/-- **The flat stretches.**  Between the crossings with numbers `i - 1` and `i`, the ends of the
path standing in for missing ones, the path is flat. -/
theorem exists_segment {w : List V} {c : V} (hc : w.head? = some c) {i : ℕ}
    (hi : i ≤ (cuts X w).length) :
    ∃ Pt seg Ph, IsFlat X seg ∧ seg <:+: w ∧ Pt.getLast? = seg.head? ∧
      Pt ++ seg.tail = Ph ∧ Ph <+: w ∧
      ((i = 0 ∧ Pt = [c]) ∨ (0 < i ∧ ∃ x, (cuts X w)[i - 1]? = some x ∧ Pt = x.1 ++ [x.2])) ∧
      ((i = (cuts X w).length ∧ Ph = w) ∨
        (i < (cuts X w).length ∧ ∃ b, (cuts X w)[i]? = some (Ph, b))) := by
  rcases i with _ | i
  · obtain ⟨t, rfl⟩ := exists_eq_cons hc
    rcases exists_first_cut (X := X) hc with ⟨h₀, h₁⟩ | ⟨seg, b, h₀, h₁, h₂, h₃⟩
    · exact ⟨[c], c :: t, c :: t, h₁, List.infix_rfl, rfl, rfl, List.prefix_rfl, Or.inl ⟨rfl, rfl⟩,
        Or.inl ⟨by simp [h₀], rfl⟩⟩
    · obtain ⟨s, rfl⟩ := exists_eq_cons h₂
      exact ⟨[c], c :: s, c :: s, h₁, h₃.isInfix, rfl, rfl, h₃, Or.inl ⟨rfl, rfl⟩,
        Or.inr ⟨(List.getElem?_eq_some_iff.1 h₀).1, b, h₀⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, (cuts X w)[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨u, a, v, e₁, e₂, e₃, e₄⟩ := exists_split_of_cuts hx
  subst e₂
  have hcuts := cuts_split (u := u) (v := v) e₃
  have hlen : (cuts X (u ++ a :: x.2 :: v)).length = i + 1 + (cuts X (x.2 :: v)).length := by
    rw [hcuts]
    simp only [List.length_append, List.length_cons, List.length_map, e₄]
    omega
  have htail : Or (i + 1 = 0 ∧ x.1 ++ [x.2] = [c]) (0 < i + 1 ∧
      ∃ y, (cuts X (u ++ a :: x.2 :: v))[i + 1 - 1]? = some y ∧ x.1 ++ [x.2] = y.1 ++ [y.2]) :=
    Or.inr ⟨Nat.succ_pos i, x, by simpa using hx, rfl⟩
  have hinf : x.2 :: v <:+: u ++ a :: x.2 :: v :=
    ⟨u ++ [a], [], by simp⟩
  rcases exists_first_cut (X := X) (w := x.2 :: v) rfl with ⟨h₀, h₁⟩ | ⟨seg, b, h₀, h₁, h₂, h₃⟩
  · exact ⟨x.1 ++ [x.2], x.2 :: v, u ++ a :: x.2 :: v, h₁, hinf, by simp, by simp [e₁],
      List.prefix_rfl, htail, Or.inl ⟨by simp [hlen, h₀], rfl⟩⟩
  · obtain ⟨s, rfl⟩ := exists_eq_cons h₂
    refine ⟨x.1 ++ [x.2], x.2 :: s, u ++ a :: x.2 :: s, h₁, h₃.isInfix.trans hinf, by simp,
      by simp [e₁], ?_, htail, Or.inr ⟨?_, b, ?_⟩⟩
    · obtain ⟨t, ht⟩ := h₃
      exact ⟨t, by rw [← ht]; simp⟩
    · have := (List.getElem?_eq_some_iff.1 h₀).1
      omega
    · rw [hcuts, List.getElem?_append_right (by omega)]
      simp [e₄, List.getElem?_map, h₀]

end LowDimensionalTopology.Tower
