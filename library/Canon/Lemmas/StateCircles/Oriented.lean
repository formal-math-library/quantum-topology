import Canon.Lemmas.StateCircles.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Circles of an oriented smoothing, followed in one direction

When a two-colouring `col` of the darts changes along every edge and along every smoothing arc,
each closed curve of the smoothing has a direction: it leaves a crossing at a dart of a chosen
colour `v`.  The permutation of those darts that runs along the edge and then along the smoothing arc
then has exactly one cycle for each closed curve.  This is the dictionary between the boundary
circles of a ribbon graph, as cycles of a permutation of half-edges, and the state circles of a
link diagram.

* `StateCircles.sameCycle_iff_circleSetoid`: cycles of the directed permutation against circles.
* `StateCircles.card_sameCycle_eq_numCircles`: their numbers agree.
-/

namespace StateCircles

variable {H : Type*} [Finite H]

/-- Two darts of colour `v` lie in one cycle of *edge, then smoothing arc* exactly when they
lie on one closed curve of the smoothing, for a colouring that changes along both. -/
theorem sameCycle_iff_circleSetoid {α τ : H → H} {col : H → Bool} {v : Bool}
    (hα : ∀ d, α (α d) = d) (hcα : ∀ d, col (α d) = !col d) (hcτ : ∀ d, col (τ d) = !col d)
    (hτ : ∀ d, τ (τ d) = d) (σ : Equiv.Perm {d // col d = v})
    (hσ : ∀ d, (σ d).1 = τ (α d.1)) (x y : {d // col d = v}) :
    σ.SameCycle x y ↔ circleSetoid α τ x.1 y.1 := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Setoid.refl' _ _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hσ]
      exact Setoid.trans' _ ih (Setoid.trans' _ (circleSetoid_apply_left α τ _)
        (circleSetoid_apply_right α τ _))
  · intro h
    have hne : ∀ d, ¬ col d = v ↔ (!col d) = v := fun d => by cases col d <;> cases v <;> simp
    let f : H → {d // col d = v} := fun d =>
      if hd : col d = v then ⟨d, hd⟩ else ⟨α d, by rw [hcα]; exact (hne d).1 hd⟩
    have hf : ∀ a b, circleSetoid α τ a b → σ.SameCycle (f a) (f b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · suffices f (α a) = f a by rw [this]
          apply Subtype.ext
          by_cases ha : col a = v
          · have h' : ¬ col (α a) = v := by rw [hne, hcα, Bool.not_not]; exact ha
            simp [f, ha, h', hα]
          · have h' : col (α a) = v := by rw [hcα]; exact (hne a).1 ha
            simp [f, ha, h']
        · by_cases ha : col a = v
          · have hfa : f a = ⟨a, ha⟩ := dif_pos ha
            have h' : ¬ col (τ a) = v := by rw [hne, hcτ, Bool.not_not]; exact ha
            have : σ (f (τ a)) = f a := by
              apply Subtype.ext
              rw [hσ, hfa]
              simp [f, h', hα, hτ]
            rw [← this]
            exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)
          · have : σ (f a) = f (τ a) := by
              apply Subtype.ext
              rw [hσ]
              have h' : col (τ a) = v := by rw [hcτ]; exact (hne a).1 ha
              simp [f, ha, h', hα]
            rw [← this]
            exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
      | refl a => exact Equiv.Perm.SameCycle.refl _ _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have key := hf _ _ h
    simpa [f, x.2, y.2] using key

/-- The closed curves of a smoothing with a colouring that changes along edges and smoothing
arcs are as many as the cycles of *edge, then smoothing arc* on the darts of colour `v`. -/
theorem card_sameCycle_eq_numCircles {α τ : H → H} {col : H → Bool} {v : Bool}
    (hα : ∀ d, α (α d) = d) (hcα : ∀ d, col (α d) = !col d) (hcτ : ∀ d, col (τ d) = !col d)
    (hτ : ∀ d, τ (τ d) = d) (σ : Equiv.Perm {d // col d = v})
    (hσ : ∀ d, (σ d).1 = τ (α d.1)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = numCircles α τ := by
  refine Nat.card_eq_of_bijective (Quotient.map' (fun d => d.1) fun a b h =>
    (sameCycle_iff_circleSetoid hα hcα hcτ hτ σ hσ a b).1 h) ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn' with
    | h a =>
    induction q using Quotient.inductionOn' with
    | h b =>
      intro h
      exact Quotient.sound'
        ((sameCycle_iff_circleSetoid hα hcα hcτ hτ σ hσ a b).2 (Quotient.exact' h))
  · intro q
    induction q using Quotient.inductionOn' with
    | h a =>
      by_cases ha : col a = v
      · exact ⟨Quotient.mk'' ⟨a, ha⟩, rfl⟩
      · exact ⟨Quotient.mk'' ⟨α a, by
          rw [hcα]; revert ha; cases col a <;> cases v <;> simp⟩,
          Quotient.sound' (Setoid.symm' _ (circleSetoid_apply_left α τ a))⟩

end StateCircles
