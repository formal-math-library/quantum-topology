import Canon.Other.Proofs.Lemmas.Braid.Traced.Relations
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Splice
import Canon.Other.Proofs.Lemmas.FiniteType.BraidSymbol.ChordValue
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.ClosureCycle
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSymm

/-!
# Knots as closures of pure braids followed by a cycle

The braid `δ` in which one strand goes over all the others has one cycle, and conjugation by it
moves a braid by one place. Every knot closes a pure braid followed by such a braid.

## Main results

* `Canon.BraidGroup.shift_mul_cycleBraid`
* `Canon.BraidGroup.exists_knot_isClosure`
* `Canon.BraidGroup.exists_isClosure_cycleBraid`
* `Canon.BraidGroup.isClosure_cycleBraid_shift`
* `Canon.BraidGroup.isClosure_cycleBraid_sum`
-/

namespace Canon.BraidGroup

open TracedBraid (path gen widen)

/-- The braid `σ (n-2) ⋯ σ 1 σ 0`, whose permutation is one cycle. -/
def cycleBraid (n : ℕ) : BraidGroup n := path n 0 (n - 1)

variable {n : ℕ}

/-- Conjugation by the cycle moves a braid by one place. -/
theorem mul_cycleBraid (x : BraidGroup n) :
    inclusion n.le_succ x * cycleBraid (n + 1) =
      cycleBraid (n + 1) * shift 1 (by omega) x := by
  rw [TracedBraid.shift_eq_conj, ← mul_assoc, ← mul_assoc]
  simp [cycleBraid, widen]

/-- The cycle moves a shifted braid one place further. -/
theorem shift_mul_cycleBraid {i m : ℕ} (h : i + 1 + m ≤ n) (x : BraidGroup m) :
    shift i (show i + m ≤ n by omega) x * cycleBraid n =
      cycleBraid n * shift (i + 1) h x := by
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [← inclusion_shift_eq (show i + m ≤ n by omega) (Nat.le_succ n) x, mul_cycleBraid,
    shift_one_shift]

/-- The cycle on one strand more is a stabilisation of the cycle. -/
theorem cycleBraid_succ_succ (n : ℕ) :
    cycleBraid (n + 2) = σ ⟨n, by omega⟩ * inclusion (Nat.le_succ _) (cycleBraid (n + 1)) := by
  simp only [cycleBraid, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
  rw [TracedBraid.path_succ (Nat.zero_le n), TracedBraid.gen_of_lt (by omega),
    ← TracedBraid.widen_path (Or.inl (Nat.lt_succ_self n))]
  rfl

/-- A braid followed by the cycle closes as the braid followed by the longer cycle does. -/
theorem markovEquivalent_cycleBraid_succ (x : BraidGroup (n + 1)) :
    MarkovEquivalent (x * cycleBraid (n + 1))
      (inclusion (n + 1).le_succ x * cycleBraid (n + 2)) := by
  refine .trans _ ⟨_, cycleBraid (n + 1) * x⟩ _ (.rel _ _ ?_) (.trans _
    ⟨_, stabilization n.succ_pos (cycleBraid (n + 1) * x) true⟩ _
      (.rel _ _ (.stabilization _ _ _)) (.rel _ _ ?_))
  · simpa [mul_assoc] using MarkovMove.conjugation x (x * cycleBraid (n + 1))
  · have h := MarkovMove.conjugation (inclusion (n + 1).le_succ (cycleBraid (n + 1)))
      (stabilization n.succ_pos (cycleBraid (n + 1) * x) true)
    rw [cycleBraid_succ_succ]
    simpa [stabilization, mul_assoc] using h

/-- The closure of the cycle is one knot for all numbers of strands. -/
theorem exists_isClosure_one_cycleBraid :
    ∃ O : Knot, ∀ n, IsClosure (cycleBraid (n + 1)) O.1 := by
  obtain ⟨L, hL⟩ := exists_link_isClosure (cycleBraid 1)
  have hone : L.numComponents = 1 := by
    obtain ⟨w, hw, hr⟩ := id hL
    rw [← hr.numComponents_eq, BraidWord.numComponents_closureDiagram, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Quotient.inductionOn₂ a b fun i j =>
      Quotient.sound (Subsingleton.elim i j ▸ Equiv.Perm.SameCycle.refl _ i)⟩,
      ⟨Quotient.mk _ 0⟩⟩
  refine ⟨⟨L, hone⟩, fun n => ?_⟩
  induction n with
  | zero => exact hL
  | succ n ih =>
    simpa using ih.of_markovEquivalent
      (show MarkovEquivalent _ _ from by simpa using markovEquivalent_cycleBraid_succ 1)

theorem sameCycle_cycleBraid (n : ℕ) (i j : Fin (n + 1)) :
    (toPerm (cycleBraid (n + 1))).SameCycle i j := by
  obtain ⟨O, hO⟩ := exists_isClosure_one_cycleBraid
  exact (hO n).sameCycle.2 i j

/-- A braid with one cycle closes to a knot. -/
theorem exists_knot_isClosure (hn : 0 < n) {β : BraidGroup n}
    (h : ∀ i j, (toPerm β).SameCycle i j) : ∃ K : Knot, IsClosure β K.1 := by
  obtain ⟨L, hL⟩ := exists_link_isClosure β
  obtain ⟨w, rfl, hr⟩ := id hL
  refine ⟨⟨L, ?_⟩, hL⟩
  show L.numComponents = 1
  rw [← hr.numComponents_eq, BraidWord.numComponents_closureDiagram, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Quotient.inductionOn₂ a b fun i j => Quotient.sound (h i j)⟩,
    ⟨Quotient.mk _ ⟨0, hn⟩⟩⟩

theorem toPerm_mul_cycleBraid {p : BraidGroup n} (hp : p ∈ pureBraidGroup n) :
    toPerm (p * cycleBraid n) = toPerm (cycleBraid n) := by
  rw [map_mul, show toPerm p = 1 from hp, one_mul]

theorem exists_knot_cycleBraid {p : BraidGroup (n + 1)} (hp : p ∈ pureBraidGroup (n + 1)) :
    ∃ K : Knot, IsClosure (p * cycleBraid (n + 1)) K.1 :=
  exists_knot_isClosure n.succ_pos fun i j => by
    rw [toPerm_mul_cycleBraid hp]
    exact sameCycle_cycleBraid n i j

/-- A braid with one cycle is conjugate to a pure braid followed by the cycle. -/
theorem exists_conj_mem_pure {β : BraidGroup (n + 1)} (h : ∀ i j, (toPerm β).SameCycle i j) :
    ∃ a : BraidGroup (n + 1), a⁻¹ * β * a * (cycleBraid (n + 1))⁻¹ ∈ pureBraidGroup (n + 1) := by
  have hc : IsConj (toPerm β) (toPerm (cycleBraid (n + 1))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show toPerm β = toPerm (cycleBraid 1) from Equiv.ext fun _ => Fin.ext (by omega)]
    · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      have moved : ∀ {f : Equiv.Perm (Fin (n + 1))}, (∀ i j, f.SameCycle i j) →
          (∀ x, f x ≠ x) := fun {f} hf x hx => by
        obtain ⟨y, hy⟩ := exists_ne x (α := Fin (n + 1))
        exact hy ((hf x y).eq_of_left hx).symm
      have cyc : ∀ {f : Equiv.Perm (Fin (n + 1))}, (∀ i j, f.SameCycle i j) →
          f.IsCycle ∧ f.support = Finset.univ := fun {f} hf =>
        ⟨⟨0, moved hf 0, fun y _ => hf 0 y⟩,
          Finset.eq_univ_iff_forall.2 fun x => Equiv.Perm.mem_support.2 (moved hf x)⟩
      exact (cyc h).1.isConj (cyc (sameCycle_cycleBraid n)).1
        (by rw [(cyc h).2, (cyc (sameCycle_cycleBraid n)).2])
  obtain ⟨g, hg⟩ := isConj_iff.1 hc
  obtain ⟨a, ha⟩ := exists_toPerm_eq g⁻¹
  exact ⟨a, by rw [pureBraidGroup, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
    ha, inv_inv, hg, mul_inv_cancel]⟩

/-- Every knot closes a pure braid followed by the cycle. -/
theorem exists_isClosure_cycleBraid (K : Knot) :
    ∃ (n : ℕ) (p : BraidGroup (n + 1)), p ∈ pureBraidGroup (n + 1) ∧
      IsClosure (p * cycleBraid (n + 1)) K.1 := by
  obtain ⟨N, β, hβ⟩ := K.1.exists_closure
  obtain ⟨hN, hc⟩ := hβ.sameCycle
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨a, ha⟩ := exists_conj_mem_pure hc
  exact ⟨n, _, ha, by simpa using hβ.conj a⟩

/-- A braid moved by one place closes with the cycle to the same knot. -/
theorem isClosure_cycleBraid_shift {x : BraidGroup (n + 1)} {L : Link}
    (h : IsClosure (x * cycleBraid (n + 1)) L) :
    IsClosure (shift 1 (show 1 + (n + 1) ≤ n + 2 by omega) x * cycleBraid (n + 2)) L := by
  have h' := h.of_markovEquivalent (markovEquivalent_cycleBraid_succ x)
  rw [mul_cycleBraid x] at h'
  simpa [mul_assoc] using h'.conj (cycleBraid (n + 1 + 1))

/-- Braids on two blocks close with the cycle to the connected sum. -/
theorem isClosure_cycleBraid_sum {m : ℕ} {x : BraidGroup (n + 1)} {y : BraidGroup (m + 1)}
    {K₁ K₂ K : Knot} (h₁ : IsClosure (x * cycleBraid (n + 1)) K₁.1)
    (h₂ : IsClosure (y * cycleBraid (m + 1)) K₂.1) (h : K₁.IsConnectedSum K₂ K) :
    IsClosure (inclusion (show n + 1 ≤ n + m + 2 by omega) x *
      shift (n + 1) (show n + 1 + (m + 1) ≤ n + m + 2 by omega) y *
        cycleBraid (n + m + 2)) K.1 := by
  have h₁' : IsClosure (cycleBraid (n + 1) * x) K₁.1 := by
    simpa [mul_assoc] using h₁.conj x
  obtain ⟨N, hN⟩ : ∃ N, N = m + 1 + 1 + n := ⟨_, rfl⟩
  have hs := isClosure_splice (isClosure_cycleBraid_shift h₂) h₁' (Link.IsConnectedSum.comm h)
  obtain rfl : N = n + m + 2 := by omega
  have key : ∀ {k : ℕ} (e : k = n + m + 2) {A : BraidGroup k} {B : BraidGroup (n + m + 2)}
      (_ : inclusion e.le A = B), IsClosure A K.1 → IsClosure B K.1 := by
    intro k e A B hAB hA
    subst e
    rw [BraidGroup.inclusion_le_refl] at hAB
    exact hAB ▸ hA
  have hs' := (key (show m + 1 + 1 + n = n + m + 2 by omega) rfl hs)
  simp only [map_mul, inclusion_inclusion, inclusion_shift_eq] at hs'
  refine (hs'.of_markovEquivalent ?_)
  refine .rel _ _ ?_
  have e₁ : inclusion (show n + 1 ≤ n + m + 2 by omega) (cycleBraid (n + 1)) =
      path (n + m + 2) 0 n := TracedBraid.inclusion_path _ (Or.inl n.lt_succ_self)
  have e₂ : shift n (show n + (m + 2) ≤ n + m + 2 by omega) (cycleBraid (m + 2)) =
      path (n + m + 2) n (n + m + 1) :=
    (TracedBraid.shift_path (show n + (m + 2) ≤ n + m + 2 by omega)
      (show m + 2 - 1 < m + 2 by omega)).trans (by simp [Nat.add_assoc])
  have e₃ : cycleBraid (n + m + 2) =
      path (n + m + 2) n (n + m + 1) * path (n + m + 2) 0 n :=
    (TracedBraid.path_mul_path_of_le (Nat.zero_le n) (by omega)).symm
  convert MarkovMove.conjugation
    (inclusion (show n + 1 ≤ n + m + 2 by omega) (cycleBraid (n + 1))) _ using 2
  rw [shift_shift_one, e₃, e₁, e₂]
  group

end Canon.BraidGroup
