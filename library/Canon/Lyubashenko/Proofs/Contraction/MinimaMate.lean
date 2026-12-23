import Canon.Lyubashenko.Proofs.Contraction.InterchangeMate
import Canon.Lyubashenko.Proofs.Contraction.InterchangeCup

/-!
# Two remote minima pair the ends alike in either order

The arcs through two minima are followed in either order with one result.

## Main results

* `Lyubashenko.Contraction.mate_cup_cup`, `Lyubashenko.Contraction.sim_cupShift`.
-/

namespace Lyubashenko.Contraction

/-- Two minima may be crossed in either order. -/
theorem jump_jump {m : ℕ → ℕ} {E : List Bool} (hm : IsArcPairing m E) {i q x : ℕ}
    (h : i + 1 < q) (hq : q + 1 < E.length) (hx : x < E.length)
    (hxi : x ≠ i ∧ x ≠ i + 1 ∧ x ≠ q ∧ x ≠ q + 1) :
    jump (jump m q) i x = jump (jump m i) q x := by
  have := hm.inv i (by omega)
  have := hm.inv (i + 1) (by omega)
  have := hm.inv q (by omega)
  have := hm.inv (q + 1) hq
  have := hm.inv x hx
  have := hm.ne (n := i) (by omega)
  have := hm.ne (n := i + 1) (by omega)
  have := hm.ne (n := q) (by omega)
  have := hm.ne hq
  have := hm.ne hx
  simp only [jump]
  grind

/-- Two remote minima. -/
theorem mate_cup_cup {a : List Ev} {E : List Bool} (hm : IsArcPairing (mate a) E) {i q n : ℕ}
    (d e : Bool) (h : i ≤ q) (hq : q + 2 + 1 < E.length) (hn : ins2 i (ins2 q n) < E.length) :
    mate (.cup i d :: .cup (q + 2) e :: a) n = mate (.cup q e :: .cup i d :: a) n := by
  have hxi : ins2 i (ins2 q n) ≠ i ∧ ins2 i (ins2 q n) ≠ i + 1 ∧
      ins2 i (ins2 q n) ≠ q + 2 ∧ ins2 i (ins2 q n) ≠ q + 2 + 1 :=
    ⟨(ins2_ne _ _).1, (ins2_ne _ _).2, ins2_ins2 h n ▸ ins2_ne (q + 2) (ins2 i n)⟩
  -- the pairing with one minimum crossed, in the places of the line with both
  have key : ∀ (p : ℕ) (c : Bool) (y : ℕ), ins2 p y < E.length → p + 1 < E.length →
      ins2 p (mate (.cup p c :: a) y) = jump (mate a) p (ins2 p y) := fun p c y hy hp => by
    obtain ⟨j0, j1, -⟩ := hm.jump_ne hp hy (ins2_ne _ _).1 (ins2_ne _ _).2
    rw [mate_cup, ins2_del2 j0 j1]
  obtain ⟨i₀, i₁⟩ : ins2 (q + 2) i = i ∧ ins2 (q + 2) (i + 1) = i + 1 :=
    ins2_far (.inl ⟨by omega, rfl⟩)
  obtain ⟨q₀, q₁⟩ : ins2 i q = q + 2 ∧ ins2 i (q + 1) = q + 2 + 1 := ins2_far (.inr ⟨h, rfl⟩)
  have hc {p y z : ℕ} (hz : ins2 p y = z) (x : ℕ) : ins2 p x = z ↔ x = y := by
    subst hz
    exact (ins2_injective p).eq_iff
  have hA : ins2 (q + 2) (jump (mate (.cup (q + 2) e :: a)) i (ins2 i n)) =
      jump (jump (mate a) (q + 2)) i (ins2 i (ins2 q n)) := by
    simp only [jump.eq_def _ i]
    rw [← ins2_ins2 h, ← key _ e _ (by rw [ins2_ins2 h]; exact hn) hq]
    have ki := key (q + 2) e i (by omega) hq
    have ki' := key (q + 2) e (i + 1) (by omega) hq
    rw [i₀] at ki
    rw [i₁] at ki'
    rw [← ki, ← ki']
    simp only [hc i₀, hc i₁]
    split_ifs <;> rfl
  have hB : ins2 i (jump (mate (.cup i d :: a)) q (ins2 q n)) =
      jump (jump (mate a) i) (q + 2) (ins2 i (ins2 q n)) := by
    simp only [jump.eq_def _ q, jump.eq_def _ (q + 2)]
    rw [← key _ d _ hn (by omega)]
    have kq := key i d q (by omega) (by omega)
    have kq' := key i d (q + 1) (by omega) (by omega)
    rw [q₀] at kq
    rw [q₁] at kq'
    rw [← kq, ← kq']
    simp only [hc q₀, hc q₁]
    split_ifs <;> rfl
  have hz := hA.trans ((jump_jump hm (by omega) hq hn hxi).trans hB.symm)
  rw [mate_cup, mate_cup]
  revert hz
  generalize jump (mate (.cup (q + 2) e :: a)) i (ins2 i n) = u
  generalize jump (mate (.cup i d :: a)) q (ins2 q n) = v
  intro hz
  have h₀ : u ≠ i := fun hu => (ins2_ne i v).1 (by rw [← hz, hu, i₀])
  have h₁ : u ≠ i + 1 := fun hu => (ins2_ne i v).2 (by rw [← hz, hu, i₁])
  rw [← ins2_del2 h₀ h₁, ins2_ins2 h] at hz
  rw [← ins2_injective i hz, del2_ins2]

end Lyubashenko.Contraction
