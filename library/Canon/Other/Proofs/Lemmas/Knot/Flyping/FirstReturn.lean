import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Subdivision

/-!
# First returns after a change at the placed points or on one side

A permutation moved by a permutation of the placed points has the first return moved in the same
way. Running backwards on a union of orbits runs the first return backwards there.
-/

open Function

namespace Canon.Flyping

variable {P X : Type} {ρ : Equiv.Perm P} {f : X → P} {σ : Equiv.Perm X}

/-- The permutation that runs backwards on a side made of whole orbits. -/
def switchPerm (ρ : Equiv.Perm P) (g : P → Bool) (h : ∀ p, g (ρ p) = g p) : Equiv.Perm P where
  toFun p := if g p then ρ.symm p else ρ p
  invFun p := if g p then ρ p else ρ.symm p
  left_inv p := by
    have hs : g (ρ.symm p) = g p := by rw [← h (ρ.symm p), ρ.apply_symm_apply]
    cases hp : g p <;> simp [hp, h, hs]
  right_inv p := by
    have hs : g (ρ.symm p) = g p := by rw [← h (ρ.symm p), ρ.apply_symm_apply]
    cases hp : g p <;> simp [hp, h, hs]

theorem switchPerm_apply (g : P → Bool) (h : ∀ p, g (ρ p) = g p) (p : P) :
    switchPerm ρ g h p = if g p then ρ.symm p else ρ p := rfl

theorem apply_switchPerm (g : P → Bool) (h : ∀ p, g (ρ p) = g p) (p : P) :
    g (switchPerm ρ g h p) = g p := by
  rw [switchPerm_apply]
  split
  · rw [← h (ρ.symm p), ρ.apply_symm_apply]
  · exact h p

/-- A function kept by a permutation is kept by its first returns. -/
theorem apply_isFirstReturn {β : Type*} (hf : IsFirstReturn ρ f σ) {g : P → β}
    (h : ∀ p, g (ρ p) = g p) (x : X) : g (f (σ x)) = g (f x) := by
  obtain ⟨k, -, hk, -⟩ := hf.exists_iterate x
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', h, ih]

/-- Moving the placed points first moves the first return first. -/
theorem isFirstReturn_trans (hf : IsFirstReturn ρ f σ) {β : Equiv.Perm X} {β' : Equiv.Perm P}
    (hb : ∀ x, β' (f x) = f (β x)) (hfix : ∀ p ∉ Set.range f, β' p = p) :
    IsFirstReturn (β'.trans ρ) f (β.trans σ) := by
  refine ⟨hf.injective, fun x => ?_⟩
  obtain ⟨k, hk, hk', hj⟩ := hf.exists_iterate (β x)
  have key : ∀ j, j < k → (β'.trans ρ)^[j + 1] (f x) = ρ^[j + 1] (f (β x)) := fun j hjk => by
    induction j with
    | zero => simp [hb]
    | succ j ih =>
      rw [iterate_succ_apply', ih (by omega), Equiv.trans_apply,
        hfix _ (hj _ (by omega) (by omega))]
      exact (iterate_succ_apply' _ _ _).symm
  refine ⟨k, hk, ?_, fun j hj0 hjk => ?_⟩
  · rw [← Nat.sub_add_cancel hk, key _ (by omega), Nat.sub_add_cancel hk, hk']
    rfl
  · rw [← Nat.sub_add_cancel hj0, key _ (by omega), Nat.sub_add_cancel hj0]
    exact hj j hj0 hjk

/-- Backwards the first return is the inverse one. -/
theorem isFirstReturn_symm (hf : IsFirstReturn ρ f σ) : IsFirstReturn ρ.symm f σ.symm := by
  refine ⟨hf.injective, fun x => ?_⟩
  obtain ⟨k, hk, hk', hj⟩ := hf.exists_iterate (σ.symm x)
  rw [σ.apply_symm_apply] at hk'
  have back : ∀ j ≤ k, ρ.symm^[j] (f x) = ρ^[k - j] (f (σ.symm x)) := fun j hjk => by
    rw [← hk', ← Nat.add_sub_cancel' hjk, iterate_add_apply, Nat.add_sub_cancel_left]
    exact LeftInverse.iterate ρ.symm_apply_apply j _
  exact ⟨k, hk, by rw [back k le_rfl, Nat.sub_self]; rfl, fun j hj0 hjk => by
    rw [back j hjk.le]; exact hj _ (by omega) (by omega)⟩

/-- An involution that fixes the placed points and conjugates the permutation leaves the first
return as it is. -/
theorem isFirstReturn_conj (hf : IsFirstReturn ρ f σ) {γ : Equiv.Perm P} (hγ : ∀ p, γ (γ p) = p)
    (hfix : ∀ x, γ (f x) = f x) : IsFirstReturn (γ.trans (ρ.trans γ)) f σ := by
  refine ⟨hf.injective, fun x => ?_⟩
  obtain ⟨k, hk, hk', hj⟩ := hf.exists_iterate x
  have key : ∀ j, (γ.trans (ρ.trans γ))^[j] (f x) = γ (ρ^[j] (f x)) := fun j => by
    induction j with
    | zero => exact (hfix x).symm
    | succ j ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; simp [hγ]
  exact ⟨k, hk, by rw [key, hk', hfix], fun j hj0 hjk ⟨y, hy⟩ =>
    hj j hj0 hjk ⟨y, by rw [← hfix y, hy, key, hγ]⟩⟩

/-- Two permutations that agree on a side made of whole orbits, and have first returns that agree
there. -/
theorem isFirstReturn_congr {ρ₀ ρ₁ ρ' : Equiv.Perm P} {σ₀ σ₁ σ' : Equiv.Perm X} {g : P → Bool}
    (h₀ : IsFirstReturn ρ₀ f σ₀) (h₁ : IsFirstReturn ρ₁ f σ₁) (hg : ∀ p, g (ρ' p) = g p)
    (hρ : ∀ p, ρ' p = if g p then ρ₁ p else ρ₀ p)
    (hσ : ∀ x, σ' x = if g (f x) then σ₁ x else σ₀ x) : IsFirstReturn ρ' f σ' := by
  refine ⟨h₀.injective, fun x => ?_⟩
  have hside : ∀ j, g (ρ'^[j] (f x)) = g (f x) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', hg, ih]
  rw [hσ x]
  cases hx : g (f x)
  · have key : ∀ j, ρ'^[j] (f x) = ρ₀^[j] (f x) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply', hρ, hside, hx, ih, iterate_succ_apply']; simp
    simpa [key] using h₀.exists_iterate x
  · have key : ∀ j, ρ'^[j] (f x) = ρ₁^[j] (f x) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply', hρ, hside, hx, ih, iterate_succ_apply']; simp
    simpa [key] using h₁.exists_iterate x

end Canon.Flyping
