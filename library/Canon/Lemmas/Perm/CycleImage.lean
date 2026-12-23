import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Basic

/-!
# Cycles of a permutation carried along a bijection, and a count that can be evaluated

* `Equiv.Perm.sameCycle_equiv_iff`, `Equiv.Perm.card_cycles_eq_of_equiv`: a bijection that
  intertwines two permutations carries cycles to cycles, so the two have equally many cycles.
* `Equiv.Perm.card_cycles_eq_card_image`: on a finite type with decidable equality the number of
  cycles, fixed points included, is the number of distinct sets "the points on the cycle of `p`";
  for an explicit permutation of a small type this number is found by evaluation.
* `Equiv.Perm.apply_eq_iff_exists_pow_of_steps`: a permutation `g` is the first-return map of `f`
  along an injection `ι`, to the points that fail a condition `P`, as soon as for every point the
  number of steps of `f` to the next such point is given.
-/

namespace Equiv.Perm

/-- A bijection `φ` with `φ ∘ f = g ∘ φ` carries two points to points on one cycle of `g` exactly
if they lie on one cycle of `f`. -/
theorem sameCycle_equiv_iff {α β : Type*} (φ : α ≃ β) {f : Perm α} {g : Perm β}
    (h : ∀ a, φ (f a) = g (φ a)) (a b : α) : g.SameCycle (φ a) (φ b) ↔ f.SameCycle a b := by
  have key : ∀ i : ℤ, (g ^ i) (φ a) = φ ((f ^ i) a) := by
    have hg : g = φ.permCongr f := by
      ext x
      rw [Equiv.permCongr_apply, h, Equiv.apply_symm_apply]
    intro i
    have h2 : (φ.permCongr f) ^ i = φ.permCongr (f ^ i) :=
      (map_zpow (φ.permCongrHom) f i).symm
    rw [hg, h2, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  unfold SameCycle
  simp only [key, EmbeddingLike.apply_eq_iff_eq]

/-- Two permutations that a bijection intertwines have the same number of cycles, fixed points
included. -/
theorem card_cycles_eq_of_equiv {α β : Type*} (φ : α ≃ β) {f : Perm α} {g : Perm β}
    (h : ∀ a, φ (f a) = g (φ a)) :
    Nat.card (Quotient (SameCycle.setoid f)) = Nat.card (Quotient (SameCycle.setoid g)) :=
  Nat.card_congr (Quotient.congr φ fun a b => (sameCycle_equiv_iff φ h a b).symm)

/-- The number of cycles of a permutation of a finite type, fixed points included, is the number
of distinct sets of points that lie on one cycle. -/
theorem card_cycles_eq_card_image {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) :
    Nat.card (Quotient (SameCycle.setoid f)) =
      (Finset.univ.image fun p => Finset.univ.filter fun q => f.SameCycle p q).card := by
  let g : Quotient (SameCycle.setoid f) → Finset α :=
    Quotient.lift (fun p => Finset.univ.filter fun q => f.SameCycle p q) (by
      intro a b hab
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (SameCycle.symm hab).trans h, fun h => SameCycle.trans hab h⟩)
  have hg : Function.Injective g := by
    intro a b
    refine Quotient.inductionOn₂ a b fun p q h => ?_
    apply Quotient.sound
    have hq : q ∈ Finset.univ.filter fun r => f.SameCycle q r :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, SameCycle.refl f q⟩
    have h' : (Finset.univ.filter fun r => f.SameCycle p r) =
        Finset.univ.filter fun r => f.SameCycle q r := h
    rw [← h'] at hq
    exact (Finset.mem_filter.1 hq).2
  have hr : Set.range g =
      ↑(Finset.univ.image fun p => Finset.univ.filter fun q => f.SameCycle p q) := by
    ext s
    simp only [Set.mem_range, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    constructor
    · rintro ⟨a, rfl⟩
      refine Quotient.inductionOn a fun p => ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨Quotient.mk _ p, rfl⟩
  rw [Nat.card_congr (Equiv.ofInjective g hg), hr, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- A criterion for a first-return map that can be checked on examples.  Let `ι` be injective
with values that fail `P`, and let `k p ≥ 1` be such that `k p` steps of `f` lead from `ι p` to
`ι (g p)` through points that satisfy `P`.  Then `g p = q` holds exactly if some positive number
of steps of `f` leads from `ι p` to `ι q` through points that satisfy `P`. -/
theorem apply_eq_iff_exists_pow_of_steps {α β : Type*} (f : Perm α) (g : Perm β) (ι : β → α)
    (hι : Function.Injective ι) (P : α → Prop) (hP : ∀ b, ¬ P (ι b)) (k : β → ℕ)
    (hpos : ∀ p, 0 < k p) (hnext : ∀ p, (f ^ k p) (ι p) = ι (g p))
    (hskip : ∀ p, ∀ j < k p, 0 < j → P ((f ^ j) (ι p))) (p q : β) :
    g p = q ↔ ∃ n > 0, (f ^ n) (ι p) = ι q ∧ ∀ j, 0 < j → j < n → P ((f ^ j) (ι p)) := by
  constructor
  · rintro rfl
    exact ⟨k p, hpos p, hnext p, fun j hj0 hjk => hskip p j hjk hj0⟩
  · rintro ⟨n, hn0, hn, hmid⟩
    rcases Nat.lt_trichotomy n (k p) with h | h | h
    · exact absurd (hskip p n h hn0) (by rw [hn]; exact hP q)
    · subst h
      exact hι ((hnext p).symm.trans hn)
    · exact absurd (hmid (k p) (hpos p) h) (by rw [hnext p]; exact hP _)

end Equiv.Perm
