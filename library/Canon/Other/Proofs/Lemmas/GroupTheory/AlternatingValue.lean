import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Alternating values of a function on a group

For a function `f` to an additive group, the value at `g (x₁ - 1) ⋯ (xₛ - 1) y` of its linear
extension to the group algebra, with no reference to the group algebra.

## Main definitions

* `Canon.altValue`: the alternating value.

## Main results

* `Canon.altValue_swap`: exchanging neighbours costs a value with their commutator.
* `Canon.sum_powerset_altValue_eq_zero`: an alternating sum over the sets of switched names of a
  product of named elements vanishes with the alternating values of as great length.
-/

namespace Canon

open scoped commutatorElement

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A]

/-- The alternating sum of the values `f (g x y)`, `x` running over the products of sublists of
`xs`, the whole list with sign `+`. -/
def altValue (f : G → A) : G → List G → G → A
  | g, [], y => f (g * y)
  | g, x :: xs, y => altValue f (g * x) xs y - altValue f g xs y

variable {f f' : G → A}

theorem altValue_nil (g y : G) : altValue f g [] y = f (g * y) := rfl

theorem altValue_cons (g x : G) (xs : List G) (y : G) :
    altValue f g (x :: xs) y = altValue f (g * x) xs y - altValue f g xs y := rfl

/-- Values on a subgroup depend only on the function there. -/
theorem altValue_congr {H : Subgroup G} {y : G} (hy : y ∈ H) :
    ∀ {xs : List G} {g : G}, (∀ x ∈ xs, x ∈ H) → g ∈ H → (∀ h ∈ H, f h = f' h) →
      altValue f g xs y = altValue f' g xs y
  | [], _, _, hg, e => e _ (mul_mem hg hy)
  | x :: xs, g, hx, hg, e => by
    have hxs : ∀ z ∈ xs, z ∈ H := fun z hz => hx z (List.mem_cons_of_mem _ hz)
    rw [altValue_cons, altValue_cons,
      altValue_congr hy hxs (mul_mem hg (hx x List.mem_cons_self)) e, altValue_congr hy hxs hg e]

theorem altValue_add (g : G) : ∀ (xs : List G) (y : G),
    altValue (f + f') g xs y = altValue f g xs y + altValue f' g xs y
  | [], y => rfl
  | x :: xs, y => by
    simp only [altValue_cons, altValue_add (g * x) xs y, altValue_add g xs y]
    abel

/-- A constant has alternating value zero. -/
theorem altValue_const (a : A) (y : G) : ∀ {xs : List G} (g : G), xs ≠ [] →
    altValue (fun _ => a) g xs y = 0
  | [x], g, _ => sub_self a
  | x :: x' :: xs, g, _ => by
    rw [altValue_cons, altValue_const a y _ (List.cons_ne_nil _ _),
      altValue_const a y _ (List.cons_ne_nil _ _), sub_zero]

/-- A constant added on a subgroup does not matter. -/
theorem altValue_congr_add_const {H : Subgroup G} {xs : List G} {g y : G} (hne : xs ≠ [])
    (hx : ∀ x ∈ xs, x ∈ H) (hg : g ∈ H) (hy : y ∈ H) (a : A) (e : ∀ h ∈ H, f h = f' h + a) :
    altValue f g xs y = altValue f' g xs y := by
  rw [altValue_congr hy (f' := f' + fun _ => a) hx hg e, altValue_add, altValue_const a y g hne,
    add_zero]

theorem altValue_map {G' : Type*} [Group G'] (φ : G →* G') {f : G' → A} (y : G) :
    ∀ (xs : List G) (g : G),
      altValue f (φ g) (xs.map φ) (φ y) = altValue (fun h => f (φ h)) g xs y
  | [], g => by simp [altValue_nil]
  | x :: xs, g => by
    simp [altValue_cons, ← map_mul, altValue_map φ y xs]

theorem altValue_mul_left (t : G) (y : G) : ∀ (xs : List G) (g : G),
    altValue f (t * g) xs y = altValue (fun h => f (t * h)) g xs y
  | [], g => by simp [altValue_nil, mul_assoc]
  | x :: xs, g => by
    simp [altValue_cons, mul_assoc, ← altValue_mul_left t y xs]

theorem altValue_mul_right (y b : G) : ∀ (xs : List G) (g : G),
    altValue f g xs (y * b) = altValue (fun h => f (h * b)) g xs y
  | [], g => by simp [altValue_nil, mul_assoc]
  | x :: xs, g => by simp [altValue_cons, altValue_mul_right y b xs]

/-- A factor at the end of the prefix moves to the right as a conjugation. -/
theorem altValue_mul_conj (h : G) (y : G) : ∀ (xs : List G) (g : G),
    altValue f (g * h) xs y = altValue f g (xs.map fun x => h * x * h⁻¹) (h * y)
  | [], g => by simp [altValue_nil, mul_assoc]
  | x :: xs, g => by
    rw [List.map_cons, altValue_cons, altValue_cons, ← altValue_mul_conj h y xs g,
      ← altValue_mul_conj h y xs (g * (h * x * h⁻¹)), show g * (h * x * h⁻¹) * h = g * h * x by group]

/-- The last entry joins `y`. -/
theorem altValue_concat (x y : G) : ∀ (xs : List G) (g : G),
    altValue f g (xs ++ [x]) y = altValue f g xs (x * y) - altValue f g xs y
  | [], g => by simp [altValue_cons, altValue_nil, mul_assoc]
  | z :: xs, g => by
    simp only [List.cons_append, altValue_cons, altValue_concat x y xs]
    abel

/-- Exchanging neighbours costs a value with their commutator in the place of both. -/
theorem altValue_swap (b x y : G) (post : List G) : ∀ (pre : List G) (g : G),
    altValue f g (pre ++ b :: x :: post) y = altValue f g (pre ++ x :: b :: post) y +
      altValue f g (pre ++ ⁅b, x⁆ :: post.map fun z => x * b * z * (x * b)⁻¹) (x * b * y)
  | [], g => by
    simp only [List.nil_append, altValue_cons]
    rw [← altValue_mul_conj, ← altValue_mul_conj, show g * ⁅b, x⁆ * (x * b) = g * b * x by
      simp only [commutatorElement_def]; group, show g * (x * b) = g * x * b by group]
    abel
  | z :: pre, g => by
    simp only [List.cons_append, altValue_cons, altValue_swap b x y post pre]
    abel

/-- An entry in a subgroup that `f` does not see makes the value vanish. -/
theorem altValue_eq_zero_of_mem {H N : Subgroup G} [hN : N.Normal] {y : G} (hy : y ∈ H)
    (e : ∀ c ∈ N, ∀ h ∈ H, f (c * h) = f h) : ∀ {xs : List G} {g : G}, (∀ x ∈ xs, x ∈ H) →
      g ∈ H → (∃ x ∈ xs, x ∈ N) → altValue f g xs y = 0
  | [], _, _, _, h => by simp at h
  | x :: xs, g, hx, hg, h => by
    have hxs : ∀ z ∈ xs, z ∈ H := fun z hz => hx z (List.mem_cons_of_mem _ hz)
    obtain ⟨z, hz, hzN⟩ := h
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [altValue_cons, show g * z = g * z * g⁻¹ * g by group, altValue_mul_left,
        altValue_congr hy hxs hg (e _ (hN.conj_mem z hzN g)), sub_self]
    · rw [altValue_cons, altValue_eq_zero_of_mem hy e hxs (mul_mem hg (hx x List.mem_cons_self))
        ⟨z, hz, hzN⟩, altValue_eq_zero_of_mem hy e hxs hg ⟨z, hz, hzN⟩, sub_zero]

/-- Named factors are switched on by a set of names. If the alternating values at more than `n`
elements of `H` vanish, so does the alternating sum over the sets of more than `n` names. -/
theorem sum_powerset_altValue_eq_zero {ι : Type*} [DecidableEq ι] {H : Subgroup G} {n : ℕ}
    (hf : ∀ (xs : List G) (y : G), (∀ x ∈ xs, x ∈ H) → y ∈ H → n < xs.length →
      altValue f 1 xs y = 0)
    {L : List (G × ι)} (hL : ∀ p ∈ L, p.1 ∈ H) {P : Finset ι} (hP : n < P.card) {y : G}
    (hy : y ∈ H) :
    ∑ U ∈ P.powerset, (-1 : ℤ) ^ U.card •
      f (((L.filter fun p => decide (p.2 ∈ U)).map Prod.fst).prod * y) = 0 := by
  suffices h : ∀ (L : List (G × ι)), (∀ p ∈ L, p.1 ∈ H) → ∀ (P Q : Finset ι) (xs : List G),
      (∀ x ∈ xs, x ∈ H) → n < xs.length + P.card →
      ∑ U ∈ P.powerset, (-1 : ℤ) ^ U.card • altValue f 1 xs
        (((L.filter fun p => decide (p.2 ∈ U ∪ Q)).map Prod.fst).prod * y) = 0 by
    simpa [altValue_nil] using h L hL P ∅ [] (by simp) (by simpa using hP)
  clear hL L hP P
  intro L
  induction L with
  | nil =>
    intro _ P Q xs hxs hlen
    simp only [List.filter_nil, List.map_nil, List.prod_nil, one_mul, ← Finset.sum_smul,
      Finset.sum_powerset_neg_one_pow_card]
    split_ifs with hP
    · rw [one_smul, hf xs y hxs hy (by simpa [hP] using hlen)]
    · rw [zero_smul]
  | cons a L ih =>
    intro hL P Q xs hxs hlen
    obtain ⟨z, p⟩ := a
    have hz : z ∈ H := hL _ List.mem_cons_self
    replace ih := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hxz : ∀ x ∈ xs ++ [z], x ∈ H := by simpa [or_imp, forall_and, hz] using hxs
    have split : ∀ y', altValue f 1 xs (z * y') =
        altValue f 1 (xs ++ [z]) y' + altValue f 1 xs y' := fun y' => by
      rw [altValue_concat, sub_add_cancel]
    by_cases hQ : p ∈ Q
    · simp only [List.filter_cons, Finset.mem_union, hQ, or_true, decide_true, if_true,
        List.map_cons, List.prod_cons, mul_assoc, split, smul_add, Finset.sum_add_distrib]
      simp only [Finset.mem_union] at ih
      rw [ih P Q _ hxz (by simp; omega), ih P Q xs hxs hlen, add_zero]
    by_cases hp : p ∈ P
    · obtain ⟨R, hR, rfl⟩ : ∃ R, p ∉ R ∧ insert p R = P :=
        ⟨P.erase p, Finset.notMem_erase p P, Finset.insert_erase hp⟩
      have h₀ := ih (insert p R) Q xs hxs hlen
      have h₁ := ih R (insert p Q) _ hxz (by simp [Finset.card_insert_of_notMem hR] at hlen ⊢; omega)
      rw [Finset.card_insert_of_notMem hR] at hlen
      rw [Finset.sum_powerset_insert hR] at h₀ ⊢
      have e : ∀ U ∈ R.powerset, (-1 : ℤ) ^ (insert p U).card • altValue f 1 xs
          (((((z, p) :: L).filter fun q => decide (q.2 ∈ insert p U ∪ Q)).map Prod.fst).prod * y) =
            -((-1 : ℤ) ^ U.card • altValue f 1 (xs ++ [z])
              (((L.filter fun q => decide (q.2 ∈ U ∪ insert p Q)).map Prod.fst).prod * y)) +
            (-1 : ℤ) ^ (insert p U).card • altValue f 1 xs
              (((L.filter fun q => decide (q.2 ∈ insert p U ∪ Q)).map Prod.fst).prod * y) :=
        fun U hU => by
        have hpU : p ∉ U := fun h => hR (Finset.mem_powerset.1 hU h)
        rw [List.filter_cons, if_pos (by simp), List.map_cons, List.prod_cons, mul_assoc, split,
          smul_add, Finset.card_insert_of_notMem hpU, pow_succ, mul_neg_one, neg_smul,
          Finset.insert_union, Finset.union_insert]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_neg_distrib, h₁, neg_zero,
        zero_add]
      refine Eq.trans ?_ h₀
      congr 1
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [List.filter_cons, if_neg]
      simpa [hQ] using fun h => hR (Finset.mem_powerset.1 hU h)
    · refine Eq.trans (Finset.sum_congr rfl fun U hU => ?_) (ih P Q xs hxs hlen)
      rw [List.filter_cons, if_neg]
      simpa [hQ] using fun h => hp (Finset.mem_powerset.1 hU h)

end Canon
