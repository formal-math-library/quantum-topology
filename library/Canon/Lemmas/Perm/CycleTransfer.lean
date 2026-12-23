import Canon.Lemmas.Perm.SwapCycles
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod

/-!
# Comparing the cycles of two permutations

Two tools for counting cycles.

* `Equiv.Perm.sameCycle_iff_of_semiconj`, `Equiv.Perm.card_cycles_eq_of_semiconj`: if a map `Φ`
  sends every step of `f` into a cycle of `g`, a map `ι` sends every step of `g` into a cycle of
  `f`, and both composites stay in the cycle of their argument, then `Φ` induces a bijection from
  the cycles of `f` to the cycles of `g`.  This covers the situation where `g` is the first
  return map of `f` to a subset that every cycle of `f` meets.
* `Equiv.Perm.card_cycles_prodCongr_refl`: the permutation `g × id` of `Y × F` has
  `|F|` times as many cycles as `g`.
-/

namespace Equiv.Perm

variable {X Y : Type*}

/-- Suppose that `Φ` maps each step `x ↦ f x` into one cycle of `g`, that `ι` maps each step
`y ↦ g y` into one cycle of `f`, and that `ι (Φ x)` lies on the cycle of `x`.  Then two points lie
on one cycle of `f` exactly when their images under `Φ` lie on one cycle of `g`. -/
theorem sameCycle_iff_of_semiconj (f : Perm X) (g : Perm Y) (Φ : X → Y) (ι : Y → X)
    (h1 : ∀ x, g.SameCycle (Φ x) (Φ (f x))) (h2 : ∀ y, f.SameCycle (ι y) (ι (g y)))
    (h4 : ∀ x, f.SameCycle x (ι (Φ x))) (x x' : X) :
    f.SameCycle x x' ↔ g.SameCycle (Φ x) (Φ x') := by
  constructor
  · intro h
    exact SameCycle.rel_of_forall_rel_apply (r := fun u v => g.SameCycle (Φ u) (Φ v))
      ⟨fun u => SameCycle.refl g (Φ u), fun h => h.symm, fun h h' => h.trans h'⟩ h1 h
  · intro h
    have h' : f.SameCycle (ι (Φ x)) (ι (Φ x')) :=
      SameCycle.rel_of_forall_rel_apply (r := fun u v => f.SameCycle (ι u) (ι v))
        ⟨fun u => SameCycle.refl f (ι u), fun h => h.symm, fun h h' => h.trans h'⟩ h2 h
    exact (h4 x).trans (h'.trans (h4 x').symm)

/-- Under the hypotheses of `sameCycle_iff_of_semiconj`, if moreover `Φ (ι y)` lies on the cycle
of `y`, then `f` and `g` have the same number of cycles. -/
theorem card_cycles_eq_of_semiconj (f : Perm X) (g : Perm Y) (Φ : X → Y) (ι : Y → X)
    (h1 : ∀ x, g.SameCycle (Φ x) (Φ (f x))) (h2 : ∀ y, f.SameCycle (ι y) (ι (g y)))
    (h3 : ∀ y, g.SameCycle (Φ (ι y)) y) (h4 : ∀ x, f.SameCycle x (ι (Φ x))) :
    Nat.card (Quotient (SameCycle.setoid f)) = Nat.card (Quotient (SameCycle.setoid g)) := by
  have key := sameCycle_iff_of_semiconj f g Φ ι h1 h2 h4
  let F : Quotient (SameCycle.setoid f) → Quotient (SameCycle.setoid g) :=
    Quotient.map Φ fun x x' h => (key x x').mp h
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro p q
    induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ x' =>
        intro h
        exact Quotient.sound ((key x x').mpr (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with
    | _ y => exact ⟨Quotient.mk _ (ι y), Quotient.sound (h3 y)⟩

/-- Powers of `g × id` act on the first coordinate only. -/
theorem prodCongr_refl_zpow_apply {F : Type*} (g : Perm Y) (k : ℤ) (p : Y × F) :
    ((g.prodCongr (Equiv.refl F)) ^ k) p = ((g ^ k) p.1, p.2) := by
  have hmul : ∀ k : ℕ, ∀ p : Y × F, ((g.prodCongr (Equiv.refl F)) ^ k) p = ((g ^ k) p.1, p.2) := by
    intro k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      rw [pow_succ, Perm.mul_apply, pow_succ, Perm.mul_apply]
      rw [ih]
      rfl
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using hmul n p
  · rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, hmul n]
    simp

/-- Two points lie on one cycle of `g × id` exactly when their first coordinates lie on one
cycle of `g` and their second coordinates agree. -/
theorem sameCycle_prodCongr_refl {F : Type*} (g : Perm Y) (p q : Y × F) :
    SameCycle (g.prodCongr (Equiv.refl F)) p q ↔ g.SameCycle p.1 q.1 ∧ p.2 = q.2 := by
  constructor
  · rintro ⟨k, hk⟩
    rw [prodCongr_refl_zpow_apply] at hk
    exact ⟨⟨k, (Prod.ext_iff.mp hk).1⟩, (Prod.ext_iff.mp hk).2⟩
  · rintro ⟨⟨k, hk⟩, h2⟩
    refine ⟨k, ?_⟩
    rw [prodCongr_refl_zpow_apply]
    exact Prod.ext hk h2

/-- The permutation `g × id` of `Y × F` has `|F|` times as many cycles as `g`. -/
theorem card_cycles_prodCongr_refl {F : Type*} [Finite Y] [Finite F] (g : Perm Y) :
    Nat.card (Quotient (SameCycle.setoid (g.prodCongr (Equiv.refl F)))) =
      Nat.card (Quotient (SameCycle.setoid g)) * Nat.card F := by
  rw [← Nat.card_prod]
  let G : Quotient (SameCycle.setoid (g.prodCongr (Equiv.refl F))) →
      Quotient (SameCycle.setoid g) × F :=
    Quotient.lift (fun p : Y × F => (Quotient.mk (SameCycle.setoid g) p.1, p.2)) fun p q h =>
      Prod.ext (Quotient.sound ((sameCycle_prodCongr_refl g p q).mp h).1)
        ((sameCycle_prodCongr_refl g p q).mp h).2
  refine Nat.card_congr (Equiv.ofBijective G ⟨?_, ?_⟩)
  · intro p q
    induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ x' =>
        intro h
        have h' : (Quotient.mk (SameCycle.setoid g) x.1, x.2) =
            (Quotient.mk (SameCycle.setoid g) x'.1, x'.2) := h
        have h1 : Quotient.mk (SameCycle.setoid g) x.1 = Quotient.mk (SameCycle.setoid g) x'.1 :=
          (Prod.ext_iff.mp h').1
        have h2 : x.2 = x'.2 := (Prod.ext_iff.mp h').2
        exact Quotient.sound ((sameCycle_prodCongr_refl g x x').mpr ⟨Quotient.exact h1, h2⟩)
  · rintro ⟨q, j⟩
    induction q using Quotient.inductionOn with
    | _ y => exact ⟨Quotient.mk _ (y, j), rfl⟩

end Equiv.Perm
