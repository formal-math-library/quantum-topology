import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Bands

/-!
# Labelled closures with the labels in blocks

The positions of a labelled closure can be listed component by component, in any order of the
components, so that the permutation of the braid moves each of them one place within its list.
Conjugation then gives a labelled closure in which the positions of one label are neighbours.

## Main results

* `Equiv.Perm.exists_cycle_enumeration`
* `Canon.BraidGroup.IsLabelledClosure.exists_conj_toPerm`: a conjugate with any enumeration of
  the positions.
-/

/-- When the fibres of a map onto `n` points are the cycles of a permutation, they can be listed
along the permutation, in any order of the points. -/
theorem Equiv.Perm.exists_cycle_enumeration {α ι : Type*} [Finite α] {π : Equiv.Perm α}
    {l : α → ι} (hl : ∀ p q, l p = l q ↔ π.SameCycle p q) (hs : Function.Surjective l) {n : ℕ}
    (e : Fin n ≃ ι) :
    ∃ (k : Fin n → ℕ) (b : (Σ i, Fin (k i + 1)) ≃ α),
      (∀ x, l (b x) = e x.1) ∧ ∀ x, π (b x) = b ⟨x.1, x.2 + 1⟩ := by
  classical
  have := Fintype.ofFinite α
  choose x hx using fun i => hs (e i)
  set s : Fin n → Finset α := fun i => Finset.univ.filter fun p => l p = e i with hsdef
  have hmem : ∀ i p, p ∈ s i ↔ l p = e i := fun i p => by simp [hsdef]
  have hπ : ∀ p, l (π p) = l p := fun p => (hl _ _).2 (Equiv.Perm.sameCycle_apply_left.2
    (Equiv.Perm.SameCycle.refl _ _))
  have hcyc : ∀ i, π.IsCycleOn (s i : Set α) := fun i => by
    refine ⟨⟨fun p hp => ?_, π.injective.injOn, fun p hp => ⟨π.symm p, ?_, π.apply_symm_apply p⟩⟩,
      fun p hp q hq => (hl p q).1 ?_⟩
    · simpa [hmem, hπ] using hp
    · simpa [hmem, ← hπ (π.symm p)] using hp
    · simp only [Finset.mem_coe, hmem] at hp hq
      rw [hp, hq]
  have hxs : ∀ i, x i ∈ s i := fun i => (hmem _ _).2 (hx i)
  let k : Fin n → ℕ := fun i => (s i).card - 1
  have hk : ∀ i, k i + 1 = (s i).card := fun i => by
    have := Finset.card_pos.2 ⟨x i, hxs i⟩
    show (s i).card - 1 + 1 = _
    omega
  let f : (Σ i, Fin (k i + 1)) → α := fun y => (π ^ (y.2 : ℕ)) (x y.1)
  have hlf : ∀ y, l (f y) = e y.1 := fun y => by
    rw [← hx y.1]
    exact (hl _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have hbij : Function.Bijective f := by
    refine ⟨fun y z h => ?_, fun p => ?_⟩
    · obtain ⟨i, j⟩ := y
      obtain ⟨i', j'⟩ := z
      have hi : i = i' := e.injective ((hlf ⟨i, j⟩).symm.trans ((congrArg l h).trans (hlf _)))
      subst hi
      have hj : (j : ℕ) = j' := by
        have := ((hcyc i).pow_apply_eq_pow_apply (hxs i)).1 h
        rw [← hk i] at this
        rwa [Nat.ModEq, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at this
      exact congrArg (Sigma.mk i) (Fin.ext hj)
    · obtain ⟨i, hi⟩ := e.surjective (l p)
      obtain ⟨j, hj, rfl⟩ := (hcyc i).exists_pow_eq (hxs i) ((hmem _ _).2 hi.symm)
      exact ⟨⟨i, j, hk i ▸ hj⟩, rfl⟩
  refine ⟨k, Equiv.ofBijective f hbij, hlf, fun y => ?_⟩
  show π (f y) = f ⟨y.1, y.2 + 1⟩
  have h : π (f y) = (π ^ ((y.2 : ℕ) + 1)) (x y.1) := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  refine h.trans (((hcyc y.1).pow_apply_eq_pow_apply (hxs y.1)).2 ?_)
  rw [← hk y.1, Fin.val_add, Fin.val_one']
  simpa using (Nat.mod_modEq ((y.2 : ℕ) + 1) (k y.1 + 1)).symm

namespace Canon.BraidGroup

variable {m : ℕ} {β : BraidGroup m} {F : SpatialFramedLink} {l : Fin m → Fin F.numComponents}

/-- A labelled closure is one of a conjugate braid whose permutation is conjugate by any
permutation of the positions, the labels moved along. -/
theorem IsLabelledClosure.exists_conj_toPerm (h : IsLabelledClosure β F l)
    (c : Equiv.Perm (Fin m)) :
    ∃ β' : BraidGroup m, IsLabelledClosure β' F (l ∘ c) ∧
      ∀ p, c (toPerm β' p) = toPerm β (c p) := by
  obtain ⟨u, hu⟩ := exists_toPerm_apply le_rfl c c.injective
  obtain rfl : toPerm u = c := Equiv.ext fun p => by simpa using hu p
  exact ⟨_, h.conj u, fun p => by simp⟩

end Canon.BraidGroup
