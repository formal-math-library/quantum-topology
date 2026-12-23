/-
Closed chains of arcs from the cycles of a permutation of sides.
-/
import Canon.Lemmas.Surface.ArcChain

/-!
# Closed chains along the cycles of a permutation

Let a family of arcs be given, indexed by a type `A` of sides, together with a permutation `ν`
of the sides such that every arc ends where the arc of the next side begins, and such that two
different arcs have no other point in common.  Then the arcs of the sides of one cycle of `ν`, in
the order of the cycle, form a closed chain, provided that the cycle has at least two sides.  The
conditions are asked only for the sides of a set that `ν` preserves.

## Main results

* `Surface.isClosedChain_ofFn_pow`: the closed chain of the cycle through a side.
-/

open Set Function

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] {A : Type*}

/-- **The closed chain of a cycle.**  Let `ν` be a permutation of a type of sides which preserves
a set `p` of sides, and let every side `a` of `p` carry an injective arc `arc a` which ends where
`arc (ν a)` begins, two arcs of different sides of `p` having no other point in common.  If the
side `a₀` of `p` returns to itself after exactly `m ≥ 2` steps of `ν`, the arcs of `a₀`, `ν a₀`,
..., `ν ^ (m - 1) a₀` form a closed chain. -/
theorem isClosedChain_ofFn_pow (ν : Equiv.Perm A) (arc : A → C(unitInterval, X)) (p : A → Prop)
    (hp : ∀ a, p a → p (ν a)) (hinj : ∀ a, p a → Injective (arc a))
    (hnext : ∀ a, p a → arc a 1 = arc (ν a) 0)
    (hsep : ∀ (a b : A) (s t : unitInterval), p a → p b → a ≠ b → arc a s = arc b t →
      (b = ν a ∧ s = 1 ∧ t = 0) ∨ (a = ν b ∧ s = 0 ∧ t = 1))
    (a₀ : A) (ha₀ : p a₀) {m : ℕ} (hm : 2 ≤ m) (hcyc : (ν ^ m) a₀ = a₀)
    (hmin : ∀ k, 0 < k → k < m → (ν ^ k) a₀ ≠ a₀) :
    IsClosedChain (List.ofFn fun k : Fin m => arc ((ν ^ (k : ℕ)) a₀)) := by
  have hpk : ∀ k : ℕ, p ((ν ^ k) a₀) := by
    intro k
    induction k with
    | zero => simpa using ha₀
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hp _ ih
  have hlen : (List.ofFn fun k : Fin m => arc ((ν ^ (k : ℕ)) a₀)).length = m := List.length_ofFn
  have hget : ∀ (i : ℕ) (hi : i < (List.ofFn fun k : Fin m => arc ((ν ^ (k : ℕ)) a₀)).length),
      (List.ofFn fun k : Fin m => arc ((ν ^ (k : ℕ)) a₀))[i] = arc ((ν ^ i) a₀) := by
    intro i hi
    rw [List.getElem_ofFn]
  -- the sides of the cycle are distinct
  have hne : ∀ i j : ℕ, i < m → j < m → i ≠ j → (ν ^ i) a₀ ≠ (ν ^ j) a₀ := by
    have key : ∀ i j : ℕ, i < j → j < m → (ν ^ i) a₀ ≠ (ν ^ j) a₀ := by
      intro i j hij hj h
      have h2 : (ν ^ (j - i)) a₀ = a₀ := by
        have h3 : (ν ^ j) a₀ = (ν ^ i) ((ν ^ (j - i)) a₀) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
        rw [h3] at h
        exact ((ν ^ i).injective h).symm
      exact hmin (j - i) (by omega) (by omega) h2
    intro i j hi hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hj
    · exact (key j i h hi).symm
  -- the side after the side number `i`
  have hsucc : ∀ i : ℕ, i < m → (ν ^ ((i + 1) % m)) a₀ = ν ((ν ^ i) a₀) := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h, pow_succ', Equiv.Perm.mul_apply]
    · have e : i + 1 = m := by omega
      rw [e, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
        e, hcyc]
  refine ⟨by rw [hlen]; exact hm, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hc
    exact hinj _ (hpk _)
  · intro i hi
    have hi' : i < m := by rwa [hlen] at hi
    rw [hget i hi, hget]
    simp only [hlen]
    rw [hsucc i hi']
    exact hnext _ (hpk _)
  · intro i j hi hj s t hij hst
    have hi' : i < m := by rwa [hlen] at hi
    have hj' : j < m := by rwa [hlen] at hj
    rw [hget i hi, hget j hj] at hst
    simp only [hlen]
    rcases hsep _ _ s t (hpk i) (hpk j) (hne i j hi' hj' hij) hst with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨?_, h2, h3⟩
      by_contra hcon
      have hlt : (i + 1) % m < m := Nat.mod_lt _ (by omega)
      exact hne j ((i + 1) % m) hj' hlt hcon (by rw [hsucc i hi', h1])
    · refine Or.inr ⟨?_, h2, h3⟩
      by_contra hcon
      have hlt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      exact hne i ((j + 1) % m) hi' hlt hcon (by rw [hsucc j hj', h1])

end Surface
