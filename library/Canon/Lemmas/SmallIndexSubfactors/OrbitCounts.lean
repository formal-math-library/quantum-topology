import Canon.Lemmas.SmallIndexSubfactors.FiveTransitive
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Orbits of the five groups of degree five on tuples

By Burnside's lemma the number of orbits of a transitive group of degree five on `m`-tuples of
points is the average of the `m`-th powers of the numbers of fixed points. At `m = 4` the five
numbers are `125`, `63`, `32`, `16` and `15`, so they tell the five groups apart.

## Main results

* `SmallIndexSubfactors.mem_fivePointElements`
* `SmallIndexSubfactors.natCard_orbits_mul_natCard`
* `SmallIndexSubfactors.natCard_orbits_four`
* `SmallIndexSubfactors.natCard_orbits_four_injective`
-/

open Equiv MulAction

namespace SmallIndexSubfactors

/-- The elements of the five groups, listed. -/
def fivePointElements : Fin 5 → Finset (Perm (Fin 5)) :=
  ![Finset.univ.image fun i : Fin 5 => finRotate 5 ^ i.val,
    Finset.univ.image fun i : Fin 5 × Fin 2 =>
      finRotate 5 ^ i.1.val * (doublingPerm ^ 2) ^ i.2.val,
    Finset.univ.image fun i : Fin 5 × Fin 4 => finRotate 5 ^ i.1.val * doublingPerm ^ i.2.val,
    Finset.univ.filter fun g => Perm.sign g = 1, Finset.univ]

/-- The lists are closed under products and inverses and contain the neutral element. -/
theorem fivePointElements_closed : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 →
    (1 : Perm (Fin 5)) ∈ fivePointElements k ∧
      (∀ a ∈ fivePointElements k, ∀ b ∈ fivePointElements k, a * b ∈ fivePointElements k) ∧
      ∀ a ∈ fivePointElements k, a⁻¹ ∈ fivePointElements k := by
  decide +kernel

/-- The lists are those of the elements of the groups. -/
theorem mem_fivePointElements (k : Fin 5) (g : Perm (Fin 5)) :
    g ∈ fivePointElements k ↔ g ∈ fivePointGroup k := by
  have aux : ∀ S : Set (Perm (Fin 5)), fivePointGroup k = Subgroup.closure S →
      (k = 0 ∨ k = 1 ∨ k = 2) → S ⊆ fivePointElements k →
      (∀ a ∈ fivePointElements k, a ∈ Subgroup.closure S) →
      (g ∈ fivePointElements k ↔ g ∈ fivePointGroup k) := fun S hS hk hsub hmem => by
    rw [hS]
    refine ⟨hmem g, fun hg => ?_⟩
    obtain ⟨h1, hm, hi⟩ := fivePointElements_closed k hk
    exact Subgroup.closure_induction (fun x hx => hsub hx) h1
      (fun x y _ _ hx hy => hm x hx y hy) (fun x _ hx => hi x hx) hg
  fin_cases k
  · refine aux {finRotate 5} rfl (Or.inl rfl) ?_ ?_
    · rintro _ rfl; rw [Finset.mem_coe]; decide +kernel
    · intro a ha
      simp only [fivePointElements, Fin.zero_eta, Matrix.cons_val_zero, Finset.mem_image] at ha
      obtain ⟨i, -, rfl⟩ := ha
      exact pow_mem (Subgroup.subset_closure (Set.mem_singleton _)) _
  · refine aux {finRotate 5, doublingPerm ^ 2} rfl (Or.inr (Or.inl rfl)) ?_ ?_
    · rintro _ (rfl | rfl) <;> rw [Finset.mem_coe] <;> decide +kernel
    · intro a ha
      simp only [fivePointElements, Fin.mk_one, Matrix.cons_val, Finset.mem_image] at ha
      obtain ⟨i, -, rfl⟩ := ha
      exact mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
        (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)
  · refine aux {finRotate 5, doublingPerm} rfl (Or.inr (Or.inr rfl)) ?_ ?_
    · rintro _ (rfl | rfl) <;> rw [Finset.mem_coe] <;> decide +kernel
    · intro a ha
      simp only [fivePointElements, Fin.reduceFinMk, Matrix.cons_val, Finset.mem_image] at ha
      obtain ⟨i, -, rfl⟩ := ha
      exact mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
        (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)
  · change g ∈ Finset.univ.filter (fun g => Perm.sign g = 1) ↔ g ∈ alternatingGroup (Fin 5)
    simp [Perm.mem_alternatingGroup]
  · change g ∈ Finset.univ ↔ g ∈ (⊤ : Subgroup (Perm (Fin 5)))
    simp

/-- How many elements of each group fix exactly `j` points, `j = 0, …, 5`. -/
theorem card_filter_fixed : ∀ (k : Fin 5) (j : Fin 6),
    ((fivePointElements k).filter fun g =>
        (Finset.univ.filter fun a => g a = a).card = j.val).card =
      ![![4, 0, 0, 0, 0, 1], ![4, 5, 0, 0, 0, 1], ![4, 15, 0, 0, 0, 1], ![24, 15, 20, 0, 0, 1],
        ![44, 45, 20, 10, 0, 1]] k j := by
  decide +kernel

/-- **Burnside's count.** The number of orbits on `m`-tuples times the order is the sum of the
`m`-th powers of the numbers of fixed points. -/
theorem natCard_orbits_mul_natCard (k : Fin 5) (m : ℕ) :
    Nat.card (orbitRel.Quotient (fivePointGroup k) (Fin m → Fin 5)) * Nat.card (fivePointGroup k) =
      ∑ j : Fin 6, (![![4, 0, 0, 0, 0, 1], ![4, 5, 0, 0, 0, 1], ![4, 15, 0, 0, 0, 1],
        ![24, 15, 20, 0, 0, 1], ![44, 45, 20, 10, 0, 1]] k j) * j.val ^ m := by
  classical
  have hfix : ∀ g : fivePointGroup k,
      Fintype.card (fixedBy (Fin m → Fin 5) g) =
        (Finset.univ.filter fun a => (g : Perm (Fin 5)) a = a).card ^ m := fun g => by
    rw [Fintype.card_congr (show fixedBy (Fin m → Fin 5) g ≃
        (Fin m → {a // (g : Perm (Fin 5)) a = a}) from
      { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
        invFun := fun y => ⟨fun i => (y i).1, funext fun i => (y i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }),
      Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group,
    Finset.sum_congr rfl fun g _ => hfix g,
    ← Finset.sum_subtype (fivePointElements k) (mem_fivePointElements k)
      (fun g : Perm (Fin 5) => (Finset.univ.filter fun a => g a = a).card ^ m)]
  have hlt : ∀ g : Perm (Fin 5), (Finset.univ.filter fun a => g a = a).card < 6 := fun g =>
    Nat.lt_succ_of_le (Finset.card_le_univ _)
  rw [← Finset.sum_fiberwise' (fivePointElements k)
    (fun g : Perm (Fin 5) => (⟨(Finset.univ.filter fun a => g a = a).card, hlt g⟩ : Fin 6))
    (fun j => j.val ^ m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, smul_eq_mul, ← card_filter_fixed k j]
  simp only [Fin.ext_iff]

/-- The numbers of orbits on quadruples. -/
theorem natCard_orbits_four (k : Fin 5) :
    Nat.card (orbitRel.Quotient (fivePointGroup k) (Fin 4 → Fin 5)) = ![125, 63, 32, 16, 15] k := by
  have h := natCard_orbits_mul_natCard k 4
  rw [natCard_fivePointGroup] at h
  fin_cases k <;> simp [Fin.sum_univ_six, -Fin.reduceFinMk] at h ⊢ <;> omega

/-- The orbits on quadruples tell the five groups apart. -/
theorem natCard_orbits_four_injective :
    Function.Injective fun k =>
      Nat.card (orbitRel.Quotient (fivePointGroup k) (Fin 4 → Fin 5)) := by
  simp only [natCard_orbits_four]
  decide

end SmallIndexSubfactors
