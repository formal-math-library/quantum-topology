import Canon.Other.Proofs.Floer.Grid.Basic

/-!
# Counting components of grid diagrams

Relabelling the columns, reversing the components, or threading one further column into a
component does not change the number of components.
-/

namespace Canon

open Equiv

namespace GridDiagram

variable {n : ℕ} {G G' : GridDiagram n}

/-- A grid diagram has at least two columns. -/
theorem two_le (G : GridDiagram n) : 2 ≤ n := by
  by_contra h
  obtain rfl : n = 1 := by have := G.pos; omega
  exact G.O_ne_X 0 (Subsingleton.elim _ _)

@[simp]
theorem X_componentPerm (G : GridDiagram n) (i : Fin n) : G.X (G.componentPerm i) = G.O i :=
  G.X.apply_symm_apply _

/-- The successor of a column lies in the same component. -/
theorem component_componentPerm (G : GridDiagram n) (i : Fin n) :
    G.component (G.componentPerm i) = G.component i :=
  G.component_eq_iff.2 (Perm.SameCycle.refl _ _).apply_left

/-- A relabelling of columns that carries the successor map of `G` to that of `G'` carries the
components to the components. -/
theorem componentPerm_semiconj_card {π : Fin n ≃ Fin n}
    (h : ∀ i, π (G.componentPerm i) = G'.componentPerm (π i)) :
    Nat.card G'.Component = Nat.card G.Component := by
  have hconj : G'.componentPerm = π * G.componentPerm * π⁻¹ := by
    ext i
    simp [h, Perm.inv_def]
  refine (Nat.card_congr (Quotient.congr π fun i j ↦ ?_)).symm
  show G.componentPerm.SameCycle i j ↔ G'.componentPerm.SameCycle (π i) (π j)
  rw [hconj, Perm.sameCycle_conj]
  simp [Perm.inv_def]

/-- A relabelling of columns that carries the successor map of `G` to the inverse of that of `G'`
carries the components to the components, reversed. -/
theorem componentPerm_antiSemiconj_card {π : Perm (Fin n)}
    (h : G'.componentPerm = π * G.componentPerm⁻¹ * π⁻¹) :
    Nat.card G'.Component = Nat.card G.Component := by
  refine (Nat.card_congr (Quotient.congr π fun i j ↦ ?_)).symm
  show G.componentPerm.SameCycle i j ↔ G'.componentPerm.SameCycle (π i) (π j)
  rw [h, Perm.sameCycle_conj, Perm.sameCycle_inv]
  simp [Perm.inv_def]

/-- If `H` follows `G` except that it visits a new column `c` just after column `e`, then it has
as many components as `G`. -/
theorem card_component_of_threading {H : GridDiagram (n + 1)} (c : Fin (n + 1)) (e : Fin n)
    (step : ∀ i, i ≠ e → H.componentPerm (c.succAbove i) = c.succAbove (G.componentPerm i))
    (enter : H.componentPerm (c.succAbove e) = c)
    (leave : H.componentPerm c = c.succAbove (G.componentPerm e)) :
    Nat.card H.Component = Nat.card G.Component := by
  have lift (i : Fin n) :
      H.componentPerm.SameCycle (c.succAbove i) (c.succAbove (G.componentPerm i)) := by
    by_cases hi : i = e
    · subst hi
      exact ⟨2, by rw [zpow_two, Perm.mul_apply, enter, leave]⟩
    · rw [← step i hi]
      exact ⟨1, by simp⟩
  let down : Fin (n + 1) → Fin n :=
    fun x ↦ c.succAboveCases (α := fun _ ↦ Fin n) (G.componentPerm e) id x
  have down_c : down c = G.componentPerm e := by simp [down]
  have down_i (i : Fin n) : down (c.succAbove i) = i := by simp [down]
  have drop (x : Fin (n + 1)) :
      G.componentPerm.SameCycle (down x) (down (H.componentPerm x)) := by
    rcases Fin.eq_self_or_eq_succAbove c x with rfl | ⟨i, rfl⟩
    · rw [leave, down_i, down_c]
    · by_cases hi : i = e
      · subst hi
        rw [enter, down_i, down_c]
        exact ⟨1, by simp⟩
      · rw [step i hi, down_i, down_i]
        exact ⟨1, by simp⟩
  have extend {m k : ℕ} {σ : Perm (Fin m)} {τ : Perm (Fin k)} {f : Fin m → Fin k}
      (hf : ∀ x, τ.SameCycle (f x) (f (σ x))) {x y : Fin m} (hxy : σ.SameCycle x y) :
      τ.SameCycle (f x) (f y) := by
    obtain ⟨t, rfl⟩ := hxy.exists_nat_pow_eq
    induction t with
    | zero => simpa using Perm.SameCycle.refl τ (f x)
    | succ t ih =>
      refine (ih ⟨t, by simp⟩).trans ?_
      rw [pow_succ']
      exact hf _
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.map (sa := Equiv.Perm.SameCycle.setoid G.componentPerm)
      (sb := Equiv.Perm.SameCycle.setoid H.componentPerm) c.succAbove
      (fun x y hxy ↦ extend (f := c.succAbove) lift hxy)) ⟨?_, ?_⟩)).symm
  · rintro ⟨i⟩ ⟨k⟩ hik
    apply Quotient.sound
    have := extend drop (Quotient.exact hik)
    rwa [down_i, down_i] at this
  · rintro ⟨x⟩
    rcases Fin.eq_self_or_eq_succAbove c x with rfl | ⟨i, rfl⟩
    · exact ⟨G.component (G.componentPerm e), Quotient.sound (by
        show H.componentPerm.SameCycle _ _
        rw [← leave]
        exact (Perm.SameCycle.refl _ _).symm.trans ⟨-1, by simp⟩)⟩
    · exact ⟨G.component i, rfl⟩

end GridDiagram

end Canon
