import Canon.Lemmas.StateCircles.Basic

/-!
# Rewiring the arcs of a diagram at marked darts

A diagram is recorded by its darts `H` and the involution `α` exchanging the two ends of every
arc.  Cutting some arcs open leaves marked darts `att p`, one for each free end `p`; a pairing
`κ` of the free ends closes the diagram up again in a new way.  `StateCircles.rewire α att κ`
is the resulting involution: it joins `att p` to `att (κ p)` and is `α` on the other darts.

* `StateCircles.rewire`: the rewired arcs.
* `StateCircles.rewire_rewire`, `StateCircles.rewire_ne`: they are again an involution without
  fixed points.
* `StateCircles.IsSmoothingPair.rewire`: the two smoothings are smoothings of the rewired diagram.
-/

namespace StateCircles

variable {H P C : Type*}

open Classical in
/-- The arcs `α` of a diagram, rewired at the marked darts `att p`: the dart `att p` is joined to
`att (κ p)`, every other dart `x` to `α x`. -/
noncomputable def rewire (α : H → H) (att : P → H) (κ : P → P) (x : H) : H :=
  if h : ∃ p, att p = x then att (κ h.choose) else α x

theorem rewire_att (α : H → H) {att : P → H} (hatt : Function.Injective att) (κ : P → P) (p : P) :
    rewire α att κ (att p) = att (κ p) := by
  have h : ∃ q, att q = att p := ⟨p, rfl⟩
  unfold rewire
  rw [dif_pos h, hatt h.choose_spec]

theorem rewire_of_forall_ne (α : H → H) {att : P → H} (κ : P → P) {x : H}
    (hx : ∀ p, att p ≠ x) : rewire α att κ x = α x := by
  unfold rewire
  rw [dif_neg fun ⟨p, hp⟩ => hx p hp]

/-- Rewiring along the pairing that the arcs themselves induce on the marked darts changes
nothing. -/
theorem rewire_eq_self (α : H → H) {att : P → H} (hatt : Function.Injective att) {κ : P → P}
    (hκ : ∀ p, α (att p) = att (κ p)) : rewire α att κ = α := by
  funext x
  by_cases h : ∃ p, att p = x
  · obtain ⟨p, rfl⟩ := h
    rw [rewire_att α hatt, hκ]
  · exact rewire_of_forall_ne α κ fun p hp => h ⟨p, hp⟩

/-- Renaming the free ends by an involution `σ` conjugates the pairing. -/
theorem rewire_comp_involution (α : H → H) {att : P → H} (hatt : Function.Injective att)
    {σ : P → P} (hσ : ∀ p, σ (σ p) = p) (κ : P → P) :
    rewire α (att ∘ σ) κ = rewire α att (σ ∘ κ ∘ σ) := by
  have hσi : Function.Injective σ := fun p q e => by rw [← hσ p, ← hσ q, e]
  funext x
  by_cases hx : ∃ p, att p = x
  · obtain ⟨p, rfl⟩ := hx
    have e : att p = (att ∘ σ) (σ p) := by
      show att p = att (σ (σ p))
      rw [hσ]
    rw [rewire_att α hatt]
    conv_lhs => rw [e]
    rw [rewire_att α (hatt.comp hσi)]
    rfl
  · rw [rewire_of_forall_ne α (att := att) _ fun p hp => hx ⟨p, hp⟩,
      rewire_of_forall_ne α (att := att ∘ σ) κ fun p hp => hx ⟨σ p, hp⟩]

section Involution

variable {α : H → H} {att : P → H} {κ : P → P}

theorem rewire_rewire (hα : ∀ x, α (α x) = x) (hatt : Function.Injective att)
    (hcl : ∀ p, ∃ q, α (att p) = att q) (hκ : ∀ p, κ (κ p) = p) (x : H) :
    rewire α att κ (rewire α att κ x) = x := by
  by_cases h : ∃ p, att p = x
  · obtain ⟨p, rfl⟩ := h
    rw [rewire_att α hatt, rewire_att α hatt, hκ]
  · have h1 : ∀ p, att p ≠ x := fun p hp => h ⟨p, hp⟩
    have h2 : ∀ p, att p ≠ α x := by
      intro p hp
      obtain ⟨q, hq⟩ := hcl p
      rw [hp, hα] at hq
      exact h1 q hq.symm
    rw [rewire_of_forall_ne α κ h1, rewire_of_forall_ne α κ h2, hα]

theorem rewire_ne (hα : ∀ x, α x ≠ x) (hatt : Function.Injective att) (hκ : ∀ p, κ p ≠ p)
    (x : H) : rewire α att κ x ≠ x := by
  by_cases h : ∃ p, att p = x
  · obtain ⟨p, rfl⟩ := h
    rw [rewire_att α hatt]
    exact fun e => hκ p (hatt e)
  · rw [rewire_of_forall_ne α κ fun p hp => h ⟨p, hp⟩]
    exact hα x

/-- The two smoothings of a diagram are smoothings of the diagram with its arcs rewired. -/
theorem IsSmoothingPair.rewire {a b : H → H} {cr : H → C} (hS : IsSmoothingPair α a b cr)
    (hatt : Function.Injective att) (hcl : ∀ p, ∃ q, α (att p) = att q) (hκ : ∀ p, κ (κ p) = p)
    (hκne : ∀ p, κ p ≠ p) : IsSmoothingPair (StateCircles.rewire α att κ) a b cr where
  α_α := rewire_rewire hS.α_α hatt hcl hκ
  α_ne := rewire_ne hS.α_ne hatt hκne
  a_a := hS.a_a
  a_ne := hS.a_ne
  b_b := hS.b_b
  b_ne := hS.b_ne
  a_b := hS.a_b
  cr_a := hS.cr_a
  cr_b := hS.cr_b
  fibre := hS.fibre

end Involution

end StateCircles
