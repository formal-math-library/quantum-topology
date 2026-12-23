import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Independence

/-!
# The strand moved by a cycle word

A cycle word of length `d` ending on strand `n` takes the strand in position `n - d` to position
`n`; it meets two red strands exactly when it moves a red strand past another one.

## Main statements

* `Canon.Stendhal.cycleTriple_split`: the triple on top of a cycle word.
* `Canon.Stendhal.crossesRed_iff`: when a cycle word meets two red strands.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)
open IsCrossingFamily (strandSpan cycleProd reverseFamily)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}

/-- Exchanging the last strand of the first part with the first one of the second. -/
lemma swap_split (z : Triple ν ℓ) {A B C : List (Option I)} {p b : Option I} {a : ℕ}
    (hz : z.1 = A ++ p :: b :: B ++ C) (ha : a = A.length) :
    (z.swap a).1 = (A ++ [b]) ++ p :: B ++ C := by
  rw [Triple.swap_val_append (l₂ := B ++ C) (by simpa using hz) ha]
  simp

/-- The cycle word moves the strand `p` over the strands `B` to position `n`. -/
lemma cycleTriple_split {n : ℕ} : ∀ (d : ℕ) (z : Triple ν ℓ) (A B C : List (Option I))
    (p : Option I), z.1 = A ++ p :: B ++ C → B.length = d → A.length + d = n →
      (cycleTriple n d z).1 = A ++ B ++ p :: C
  | 0, z, A, B, C, p, hz, hB, _ => by
    obtain rfl := List.length_eq_zero_iff.1 hB
    simpa [cycleTriple] using hz
  | d + 1, z, A, [], C, p, _, hB, _ => by simp at hB
  | d + 1, z, A, b :: B, C, p, hz, hB, hn => by
    have hB' : B.length = d := by simpa using hB
    rw [cycleTriple, cycleTriple_split d _ (A ++ [b]) B C p
      (swap_split z hz (by omega)) hB' (by simp; omega)]
    simp

/-- The cycle word meets two red strands when it moves a red strand over a red one. -/
lemma crossesRed_iff {n : ℕ} (hn : n < KLR.size ν + ℓ) :
    ∀ (d : ℕ) (z : Triple ν ℓ) (A B C : List (Option I)) (p : Option I),
      z.1 = A ++ p :: B ++ C → B.length = d → A.length + d = n →
        (CrossesRed n d z ↔ p = none ∧ none ∈ B)
  | 0, z, A, B, C, p, _, hB, _ => by
    obtain rfl := List.length_eq_zero_iff.1 hB
    simp [CrossesRed]
  | d + 1, z, A, [], C, p, _, hB, _ => by simp at hB
  | d + 1, z, A, b :: B, C, p, hz, hB, hd => by
    have hB' : B.length = d := by simpa using hB
    have ha : n - 1 - d = A.length := by omega
    rw [CrossesRed, crossesRed_iff hn d _ (A ++ [b]) B C p
      (swap_split z hz ha) hB' (by simp; omega)]
    simp only [hz, ha, List.append_assoc, List.cons_append, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_append_right (Nat.le_succ A.length), Nat.succ_sub le_rfl, Nat.sub_self,
      List.getElem?_cons_succ, List.mem_cons, show ¬KLR.size ν + ℓ ≤ A.length + 1 by omega,
      false_or, Option.some.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [⟨h1, .inl h2.symm⟩, ⟨h1, .inr h2⟩]
    · rintro ⟨h1, h2 | h2⟩
      exacts [.inl ⟨h1, h2.symm⟩, .inr ⟨h1, h2⟩]

/-- Reading a triple at a position. -/
lemma Triple.exists_split₁ (z : Triple ν ℓ) {a : ℕ} (h : a < KLR.size ν + ℓ) :
    ∃ A C p, z.1 = A ++ p :: C ∧ A.length = a := by
  have h' : a < z.1.length := by simpa using h
  exact ⟨z.1.take a, z.1.drop (a + 1), z.1[a], by
    rw [← List.drop_eq_getElem_cons h', List.take_append_drop], by simp; omega⟩

/-- On all the strands, the cycle word takes the strand in position `n - d` to the end. -/
lemma exists_split_cycleTriple {n d : ℕ} (hn : KLR.size ν + ℓ = n + 1) (hd : d ≤ n)
    (z : Triple ν ℓ) : ∃ A B p, z.1 = A ++ p :: B ∧ A.length + d = n ∧ B.length = d ∧
      (cycleTriple n d z).1 = A ++ B ++ [p] ∧ (CrossesRed n d z ↔ p = none ∧ none ∈ B) := by
  obtain ⟨A, B, p, hz, hA⟩ := z.exists_split₁ (a := n - d) (by omega)
  have hB : B.length = d := by
    have := congrArg List.length hz
    simp at this
    omega
  exact ⟨A, B, p, hz, by omega, hB, by
    simpa using cycleTriple_split d z A B [] p (by simpa using hz) hB (by omega),
    crossesRed_iff (by omega) d z A B [] p (by simpa using hz) hB (by omega)⟩

variable (P lam) in
/-- A cycle word of the first strand takes the strand in position `d` to the front. -/
lemma exists_firstCycle_mul_e {n d : ℕ} (hd : d ≤ n) :
    ∀ (z : Triple ν ℓ) (A C : List (Option I)) (p : Option I), z.1 = A ++ p :: C →
      A.length = d → ∃ z' : Triple ν ℓ, z'.1 = p :: A ++ C ∧
        cycleProd (tauFromRight P lam ν n) n d * e P lam z =
          e P lam z' * cycleProd (tauFromRight P lam ν n) n d := by
  induction d with
  | zero =>
    intro z A C p hz hA
    obtain rfl := List.length_eq_zero_iff.1 hA
    exact ⟨z, by simpa using hz, by simp [cycleProd]⟩
  | succ d ih =>
    intro z A C p hz hA
    obtain ⟨A, b, rfl⟩ : ∃ A' b, A = A' ++ [b] := by
      rcases A.eq_nil_or_concat with rfl | ⟨A', b, rfl⟩
      · simp at hA
      · exact ⟨A', b, by simp⟩
    have hA' : A.length = d := by simpa using hA
    have hsw : (z.swap d).1 = A ++ p :: b :: C :=
      Triple.swap_val_append (by simpa using hz) hA'.symm
    obtain ⟨z', hz', he⟩ := ih (by omega) (z.swap d) A (b :: C) p hsw hA'
    refine ⟨z', by simpa using hz', ?_⟩
    have hT : tauFromRight P lam ν n (n - 1 - d) = tau P lam ν d := by
      rw [tauFromRight, reverseFamily, if_pos (by omega), show n - 1 - (n - 1 - d) = d by omega]
    rw [cycleProd, hT, mul_assoc, StendhalAlgebra.tau_mul_e, ← mul_assoc, he, mul_assoc]

/-- A crossing commutes with the idempotents of a family of triples closed under it. -/
lemma commute_tau_sum {a : ℕ} {S : Triple ν ℓ → Prop} [DecidablePred S]
    (hS : ∀ z, S z → S (z.swap a)) :
    Commute (tau P lam ν a) (∑ z, if S z then e P lam z else 0) := by
  rw [commute_iff_eq, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_bijective (fun z : Triple ν ℓ => z.swap a)
    (Function.Involutive.bijective fun z : Triple ν ℓ => Triple.swap_swap z a) _ _ fun z => ?_
  by_cases h : S z
  · rw [if_pos h, if_pos (hS z h), StendhalAlgebra.tau_mul_e]
  · rw [if_neg h, if_neg fun h' => h (by simpa using hS _ h'), mul_zero, zero_mul]

/-- A dot commutes with the idempotents of any family of triples. -/
lemma commute_x_sum (a : ℕ) (S : Triple ν ℓ → Prop) [DecidablePred S] :
    Commute (x P lam ν a) (∑ z, if S z then e P lam z else 0) :=
  Commute.sum_right _ _ _ fun z _ => by
    split_ifs
    exacts [StendhalAlgebra.x_mul_e P lam a z, Commute.zero_right _]

/-- The idempotent of a family of triples, on one triple. -/
lemma sum_ite_mul_e (S : Triple ν ℓ → Prop) [DecidablePred S] (w : Triple ν ℓ) :
    (∑ z, if S z then e P lam z else 0) * e P lam w = if S w then e P lam w else 0 := by
  rw [Finset.sum_mul, Finset.sum_eq_single w]
  · split_ifs <;> simp [StendhalAlgebra.e_mul_self]
  · intro z _ h
    split_ifs <;> simp [StendhalAlgebra.e_mul_of_ne P lam h]
  · simp

/-- The idempotent of a family of triples, on one triple. -/
lemma e_mul_sum_ite (S : Triple ν ℓ → Prop) [DecidablePred S] (w : Triple ν ℓ) :
    e P lam w * (∑ z, if S z then e P lam z else 0) = if S w then e P lam w else 0 := by
  rw [Finset.mul_sum, Finset.sum_eq_single w]
  · split_ifs <;> simp [StendhalAlgebra.e_mul_self]
  · intro z _ h
    split_ifs <;> simp [StendhalAlgebra.e_mul_of_ne P lam (Ne.symm h)]
  · simp

/-- The strands generated by dots and some crossings commute with the idempotent of a family of
triples closed under those crossings. -/
lemma commute_strandSpan_sum {T : ℕ → StendhalAlgebra P lam ν} {n : ℕ} {S : Triple ν ℓ → Prop}
    [DecidablePred S]
    (hT : ∀ j, j + 1 < n → ∃ a, T j = tau P lam ν a ∧ ∀ z, S z → S (z.swap a))
    {r : StendhalAlgebra P lam ν} (hr : r ∈ strandSpan (dotAlgebra P lam ν) T n) :
    Commute r (∑ z, if S z then e P lam z else 0) := by
  induction hr using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨j, hj, rfl⟩
    · induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨a, rfl⟩ | ⟨w, rfl⟩
        · exact commute_x_sum a S
        · rw [commute_iff_eq, e_mul_sum_ite, sum_ite_mul_e]
      | algebraMap c => exact Algebra.commutes c _
      | add p q _ _ hp hq => exact hp.add_left hq
      | mul p q _ _ hp hq => exact hp.mul_left hq
    · obtain ⟨a, ha, hS⟩ := hT j hj
      rw [ha]
      exact commute_tau_sum hS
  | algebraMap c => exact Algebra.commutes c _
  | add p q _ _ hp hq => exact hp.add_left hq
  | mul p q _ _ hp hq => exact hp.mul_left hq

/-- A crossing below the last strand keeps it. -/
lemma getLast?_swap {z : Triple ν ℓ} {a : ℕ} (h : a + 2 < KLR.size ν + ℓ) :
    (z.swap a).1.getLast? = z.1.getLast? := by
  obtain ⟨l₁, l₂, p, q, hz, ha⟩ := z.exists_split₂ (a := a) (by omega)
  obtain ⟨r, l, rfl⟩ := List.exists_cons_of_ne_nil (l := l₂) fun h0 => by
    have := z.length_eq
    rw [hz, h0] at this
    simp at this
    omega
  rw [Triple.swap_val_append hz ha, hz]
  simp [List.getLast?_append]

/-- A crossing above the first strand keeps it. -/
lemma head?_swap {z : Triple ν ℓ} {a : ℕ} (h : 0 < a) : (z.swap a).1.head? = z.1.head? := by
  show (KLR.swapAt z.1 a).head? = _
  rcases z.1 with _ | ⟨p, l⟩
  · cases a <;> rfl
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    cases l <;> rfl

end Canon.Stendhal

end
