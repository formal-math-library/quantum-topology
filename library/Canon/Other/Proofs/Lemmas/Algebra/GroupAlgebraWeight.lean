import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Weighted products of augmentation elements of a group algebra

For a family `N` of subgroups, a product of elements `x - 1` of the group algebra has as weight
the sum of weights `r` with `x ∈ N r`. Modulo weight above `n`, the product of `n` elements of
`N 1` is additive in each entry and, when the commutators of `N 1` lie in `N 3`, does not depend on
their order.

## Main definitions

* `Canon.augmentationProd`: the product of the elements `x - 1` of a list.
* `Canon.weightSubmodule`: the span of the products of weight at least a given number.

## Main results

* `Canon.augmentationProd_mul_sub_mem`: additivity in each entry.
* `Canon.augmentationProd_sub_mem_of_perm`: symmetry.
* `Canon.augmentationProd_mem_of_two`: an entry of weight two kills.
* `Canon.augmentationProd_sub_mem_of_forall₂`: only the classes of the entries matter.
-/

noncomputable section

open MonoidAlgebra
open scoped commutatorElement

namespace Canon

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- The product of the elements `x - 1` of the group algebra along a list. -/
def augmentationProd (l : List G) : MonoidAlgebra R G :=
  (l.map fun x => of R G x - 1).prod

/-- The span of the products of weight at least `w`. -/
def weightSubmodule (N : ℕ → Subgroup G) (w : ℕ) : Submodule R (MonoidAlgebra R G) :=
  Submodule.span R {a | ∃ l : List (ℕ × G), (∀ p ∈ l, p.2 ∈ N p.1) ∧ w ≤ (l.map Prod.fst).sum ∧
    a = augmentationProd R (l.map Prod.snd)}

variable {R} {N : ℕ → Subgroup G}

theorem augmentationProd_append (l l' : List G) :
    augmentationProd R (l ++ l') = augmentationProd R l * augmentationProd R l' := by
  simp [augmentationProd]

theorem augmentationProd_cons (x : G) (l : List G) :
    augmentationProd R (x :: l) = (of R G x - 1) * augmentationProd R l := by
  simp [augmentationProd]

theorem augmentationProd_mem (l : List (ℕ × G)) (hl : ∀ p ∈ l, p.2 ∈ N p.1) {w : ℕ}
    (hw : w ≤ (l.map Prod.fst).sum) :
    augmentationProd R (l.map Prod.snd) ∈ weightSubmodule R N w :=
  Submodule.subset_span ⟨l, hl, hw, rfl⟩

/-- Elements of `N 1` around one of `N r` give weight at least their number plus `r`. -/
theorem augmentationProd_insert_mem {r w : ℕ} {l₁ l₂ : List G} {c : G}
    (h₁ : ∀ x ∈ l₁, x ∈ N 1) (h₂ : ∀ x ∈ l₂, x ∈ N 1) (hc : c ∈ N r)
    (hw : w ≤ l₁.length + r + l₂.length) :
    augmentationProd R (l₁ ++ c :: l₂) ∈ weightSubmodule R N w := by
  have := augmentationProd_mem (R := R) (N := N) (w := w)
    (l₁.map (Prod.mk 1) ++ (r, c) :: l₂.map (Prod.mk 1)) (fun p hp => ?_)
    (by simp [List.map_map, Function.comp_def]; omega)
  · simpa [List.map_map, Function.comp_def] using this
  · simp only [List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with ⟨x, hx, rfl⟩ | rfl | ⟨x, hx, rfl⟩
    exacts [h₁ x hx, hc, h₂ x hx]

/-- An entry of weight two kills the product. -/
theorem augmentationProd_mem_of_two {l₁ l₂ : List G} {c : G}
    (h₁ : ∀ x ∈ l₁, x ∈ N 1) (h₂ : ∀ x ∈ l₂, x ∈ N 1) (hc : c ∈ N 2) :
    augmentationProd R (l₁ ++ c :: l₂) ∈ weightSubmodule R N (l₁.length + l₂.length + 2) :=
  augmentationProd_insert_mem h₁ h₂ hc (by omega)

/-- Modulo higher weight the product is additive in each entry. -/
theorem augmentationProd_mul_sub_mem {l₁ l₂ : List G} {a b : G}
    (h₁ : ∀ x ∈ l₁, x ∈ N 1) (h₂ : ∀ x ∈ l₂, x ∈ N 1) (ha : a ∈ N 1) (hb : b ∈ N 1) :
    augmentationProd R (l₁ ++ a * b :: l₂) - (augmentationProd R (l₁ ++ a :: l₂) +
      augmentationProd R (l₁ ++ b :: l₂)) ∈
        weightSubmodule R N (l₁.length + l₂.length + 2) := by
  have h : augmentationProd R (l₁ ++ a * b :: l₂) - (augmentationProd R (l₁ ++ a :: l₂) +
      augmentationProd R (l₁ ++ b :: l₂)) = augmentationProd R (l₁ ++ a :: b :: l₂) := by
    simp only [augmentationProd_append, augmentationProd_cons, map_mul]
    noncomm_ring
  rw [h]
  exact augmentationProd_insert_mem h₁ (List.forall_mem_cons.2 ⟨hb, h₂⟩) ha
    (by rw [List.length_cons]; omega)

/-- Modulo higher weight two neighbouring entries may be exchanged. -/
theorem augmentationProd_swap_sub_mem (hN : ∀ a ∈ N 1, ∀ b ∈ N 1, ⁅a, b⁆ ∈ N 3)
    {l₁ l₂ : List G} {a b : G} (h₁ : ∀ x ∈ l₁, x ∈ N 1) (h₂ : ∀ x ∈ l₂, x ∈ N 1)
    (ha : a ∈ N 1) (hb : b ∈ N 1) :
    augmentationProd R (l₁ ++ a :: b :: l₂) - augmentationProd R (l₁ ++ b :: a :: l₂) ∈
        weightSubmodule R N (l₁.length + l₂.length + 3) := by
  have e : of R G a * of R G b = of R G ⁅a, b⁆ * (of R G b * of R G a) := by
    rw [← map_mul, ← map_mul, ← map_mul, commutatorElement_def]
    congr 1
    group
  have h : augmentationProd R (l₁ ++ a :: b :: l₂) - augmentationProd R (l₁ ++ b :: a :: l₂) =
      augmentationProd R (l₁ ++ ⁅a, b⁆ :: (b * a) :: l₂) +
        augmentationProd R (l₁ ++ ⁅a, b⁆ :: l₂) := by
    have key : (of R G a - 1) * (of R G b - 1) - (of R G b - 1) * (of R G a - 1) =
        (of R G ⁅a, b⁆ - 1) * (of R G b * of R G a) := by
      rw [sub_mul (of R G ⁅a, b⁆), ← e]
      noncomm_ring
    simp only [augmentationProd_append, augmentationProd_cons, map_mul]
    calc _ = augmentationProd R l₁ * (((of R G a - 1) * (of R G b - 1) -
          (of R G b - 1) * (of R G a - 1)) * augmentationProd R l₂) := by noncomm_ring
      _ = _ := by rw [key]; noncomm_ring
  rw [h]
  exact add_mem (augmentationProd_insert_mem h₁ (List.forall_mem_cons.2 ⟨mul_mem hb ha, h₂⟩)
    (hN a ha b hb) (by rw [List.length_cons]; omega))
    (augmentationProd_insert_mem h₁ h₂ (hN a ha b hb) (by omega))

/-- Modulo higher weight the product does not depend on the order of its entries. -/
theorem augmentationProd_sub_mem_of_perm (hN : ∀ a ∈ N 1, ∀ b ∈ N 1, ⁅a, b⁆ ∈ N 3)
    {l l' : List G} (h : l.Perm l') (hl : ∀ x ∈ l, x ∈ N 1) :
    augmentationProd R l - augmentationProd R l' ∈ weightSubmodule R N (l.length + 1) := by
  suffices key : ∀ l₁ : List G, (∀ x ∈ l₁, x ∈ N 1) →
      augmentationProd R (l₁ ++ l) - augmentationProd R (l₁ ++ l') ∈
        weightSubmodule R N (l₁.length + l.length + 1) by simpa using key [] (by simp)
  induction h with
  | nil => simp
  | cons x _ ih =>
    intro l₁ h₁
    have := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (l₁ ++ [x]) fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact h₁ y hy
      · rw [List.mem_singleton.1 hy]; exact hl x List.mem_cons_self
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  | swap x y l =>
    intro l₁ h₁
    simp only [List.forall_mem_cons] at hl
    have := augmentationProd_swap_sub_mem (R := R) hN (l₁ := l₁) (l₂ := l) h₁ hl.2.2 hl.1 hl.2.1
    simpa [Nat.add_assoc] using this
  | @trans l l' l'' h h' ih ih' =>
    intro l₁ h₁
    have := add_mem (ih hl l₁ h₁)
      (h.length_eq.symm ▸ ih' (fun y hy => hl y (h.mem_iff.2 hy)) l₁ h₁)
    simpa using this

/-- Modulo higher weight the product sees each entry only modulo weight two. -/
theorem augmentationProd_sub_mem_of_forall₂ (h21 : N 2 ≤ N 1) {l l' : List G}
    (h : List.Forall₂ (fun x y => y ∈ N 1 ∧ x * y⁻¹ ∈ N 2) l l') :
    augmentationProd R l - augmentationProd R l' ∈ weightSubmodule R N (l.length + 1) := by
  suffices key : ∀ l₁ : List G, (∀ x ∈ l₁, x ∈ N 1) →
      augmentationProd R (l₁ ++ l) - augmentationProd R (l₁ ++ l') ∈
        weightSubmodule R N (l₁.length + l.length + 1) by simpa using key [] (by simp)
  induction h with
  | nil => simp
  | @cons x y l l' hxy h ih =>
    intro l₁ h₁
    obtain ⟨hy, hxy⟩ := hxy
    have h₂ : ∀ z ∈ l, z ∈ N 1 := by
      clear ih
      induction h with
      | nil => simp
      | cons hab _ ih' =>
        refine List.forall_mem_cons.2 ⟨?_, ih'⟩
        simpa using mul_mem (h21 hab.2) hab.1
    have hx : x * y⁻¹ ∈ N 1 := h21 hxy
    have key := add_mem (augmentationProd_mul_sub_mem (R := R) h₁ h₂ hx hy)
      (augmentationProd_mem_of_two (R := R) h₁ h₂ hxy)
    rw [inv_mul_cancel_right] at key
    have h₃ := ih (l₁ ++ [y]) fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · exact h₁ z hz
      · exact List.mem_singleton.1 hz ▸ hy
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
      List.length_nil] at h₃ key ⊢
    rw [show l₁.length + l.length + 2 = l₁.length + (l.length + 1) + 1 by omega] at key
    rw [show l₁.length + (0 + 1) + l.length + 1 = l₁.length + (l.length + 1) + 1 by omega] at h₃
    convert add_mem key h₃ using 1
    abel

end Canon
