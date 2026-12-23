import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel

/-!
# Exactness of merging adjacent blocks

A function on surjections onto three ordered blocks whose alternating sum over the merges of four
blocks vanishes is the difference of the merges of a function on surjections onto two blocks; for
exactly three points this needs the vanishing of its cyclic sums as well.

## Main results

* `exists_eq_mergeDifference`: the exactness just described.
-/

namespace Canon.FiniteType

open Finset

variable {α V : Type*} [Fintype α] [DecidableEq α] [AddCommGroup V]

/-- An additive function on chains of non-empty proper subsets is a difference of values on the
subsets; for three points one closed chain has to be checked. -/
theorem exists_potential_of_additive (w : Finset α → Finset α → V)
    (hw : ∀ A T U : Finset α, A.Nonempty → A ⊂ T → T ⊂ U → U ≠ univ →
      w A U = w A T + w T U)
    (hthree : Fintype.card α = 3 → ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
      w {b} {a, b} - w {a} {a, b} - w {b} {b, c} = w {c} {a, c} - w {a} {a, c} - w {c} {b, c}) :
    ∃ H : Finset α → V, ∀ A T : Finset α, A.Nonempty → A ⊂ T → T ≠ univ →
      H A - H T = w A T := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
  · exact ⟨0, fun A T hA _ _ => (hA.ne_empty (Subsingleton.elim _ _)).elim⟩
  set M : Finset α := univ.erase a with hM
  let v : Finset α → Finset α → V := fun A T => if A = T then 0 else w A T
  have hv : ∀ {A T U : Finset α}, A.Nonempty → A ⊆ T → T ⊆ U → U ≠ univ →
      v A U = v A T + v T U := by
    intro A T U hA hAT hTU hU
    by_cases h₁ : A = T
    · subst h₁; simp [v]
    by_cases h₂ : T = U
    · subst h₂; simp [v]
    have hAU : A ≠ U := fun h => h₁ (Subset.antisymm hAT (h ▸ hTU))
    simpa [v, h₁, h₂, hAU] using
      hw A T U hA (Finset.ssubset_iff_subset_ne.2 ⟨hAT, h₁⟩)
        (Finset.ssubset_iff_subset_ne.2 ⟨hTU, h₂⟩) hU
  let G : Finset α → V := fun S => v S (insert a S) - v {a} (insert a S)
  have hG : ∀ {A T : Finset α}, A.Nonempty → A ⊆ T → T ≠ univ → T ≠ M →
      G A - G T = v A T := by
    intro A T hA hAT hT hTM
    have hU : insert a T ≠ univ := by
      intro h
      by_cases ha : a ∈ T
      · exact hT (insert_eq_of_mem ha ▸ h)
      · exact hTM (by rw [hM, ← h, erase_insert ha])
    have hsub : insert a A ⊆ insert a T := insert_subset_insert a hAT
    have e₁ := hv hA (subset_insert a A) hsub hU
    have e₂ := hv hA hAT (subset_insert a T) hU
    have e₃ := hv (singleton_nonempty a) (singleton_subset_iff.2 (mem_insert_self a A)) hsub hU
    rw [e₁] at e₂
    simp only [G, e₃]
    rw [eq_sub_of_add_eq e₂.symm]
    abel
  rcases M.eq_empty_or_nonempty with hM0 | ⟨b, hb⟩
  · refine ⟨G, fun A T hA hAT hT => ?_⟩
    have hTM : T ≠ M := fun h => not_ssubset_empty A (hM0 ▸ h ▸ hAT)
    rw [hG hA hAT.subset hT hTM]
    simp [v, hAT.ne]
  let H : Finset α → V := fun S => if S = M then G {b} - v {b} M else G S
  have hMne : M ≠ univ := fun h => notMem_erase a univ (hM ▸ h.symm ▸ mem_univ a)
  -- the value at `M` may be computed from any of its non-empty proper subsets
  have hsingle : ∀ c ∈ M, G {c} - v {c} M = G {b} - v {b} M := by
    intro c hc
    rcases eq_or_ne c b with rfl | hcb
    · rfl
    have hsub : ({b, c} : Finset α) ⊆ M := insert_subset hb (singleton_subset_iff.2 hc)
    have hne : ({b, c} : Finset α) ≠ univ := fun h =>
      hMne (eq_univ_iff_forall.2 fun x => hsub (h ▸ mem_univ x))
    by_cases hpair : ({b, c} : Finset α) = M
    · have hab : a ≠ b := fun h => (mem_erase.1 (hM ▸ hb)).1 h.symm
      have hac : a ≠ c := fun h => (mem_erase.1 (hM ▸ hc)).1 h.symm
      have hcard : Fintype.card α = 3 := by
        rw [← card_univ, ← insert_erase (mem_univ a),
          card_insert_of_notMem (notMem_erase a univ),
          ← hM, ← hpair, card_pair hcb.symm]
      have e := hthree hcard a b c hab hac hcb.symm
      have hne2 : ∀ {x y : α}, x ≠ y →
          ({x} : Finset α) ≠ {x, y} ∧ ({y} : Finset α) ≠ {x, y} :=
        fun {x y} hxy => ⟨fun h => by simpa [card_pair hxy] using congrArg card h,
          fun h => by simpa [card_pair hxy] using congrArg card h⟩
      simp only [G, v, ← hpair, (hne2 hab).1, (hne2 hab).2, (hne2 hac).1, (hne2 hac).2,
        (hne2 hcb.symm).1, (hne2 hcb.symm).2, if_false]
      exact e.symm
    have step : ∀ d ∈ ({b, c} : Finset α), G {d} - v {d} M = G {b, c} - v {b, c} M := by
      intro d hd
      have h₁ := hG (singleton_nonempty d) (singleton_subset_iff.2 hd) hne hpair
      have h₂ := hv (singleton_nonempty d) (singleton_subset_iff.2 hd) hsub hMne
      rw [h₂, ← h₁]
      abel
    rw [step c (by simp), step b (by simp)]
  refine ⟨H, fun A T hA hAT hT => ?_⟩
  have hv' : v A T = w A T := if_neg hAT.ne
  have hAM : A ≠ M := fun h => hT (eq_univ_iff_forall.2 fun x => by
    obtain ⟨y, hyT, hyA⟩ := exists_of_ssubset hAT
    rcases eq_or_ne x a with rfl | hx
    · rcases eq_or_ne y x with rfl | hy
      · exact hyT
      · exact absurd (h ▸ mem_erase.2 ⟨hy, mem_univ y⟩) hyA
    · exact hAT.subset (h ▸ mem_erase.2 ⟨hx, mem_univ x⟩))
  by_cases hTM : T = M
  · subst hTM
    obtain ⟨c, hc⟩ := hA
    have hAu : A ≠ univ := fun h => hT (eq_univ_of_forall fun x => hAT.subset (h ▸ mem_univ x))
    have h₁ := hG (singleton_nonempty c) (singleton_subset_iff.2 hc) hAu hAM
    have h₂ := hv (singleton_nonempty c) (singleton_subset_iff.2 hc) hAT.subset hT
    have h₃ := hsingle c (hAT.subset hc)
    rw [h₂, ← h₁] at h₃
    simp only [H, hAM, if_false, if_true, ← h₃, ← hv']
    abel
  · simp only [H, hAM, hTM, if_false]
    rw [hG hA hAT.subset hT hTM, hv']

/-- A function on surjections onto three ordered blocks, killed by the alternating sum of the
merges of four blocks and, for three points, by cyclic sums, is a difference of merges. -/
private theorem exists_eq_mergeDifference_aux {m : ℕ} (g : (Fin m → Fin 3) → V)
    (hd : ∀ q : Fin m → Fin 4, Function.Surjective q →
      g (Fin.predAbove 0 ∘ q) - g (Fin.predAbove 1 ∘ q) + g (Fin.predAbove 2 ∘ q) = 0)
    (hc : m = 3 → ∀ p : Fin m → Fin 3, Function.Surjective p →
      g p + g (finRotate 3 ∘ p) + g (finRotate 3 ∘ finRotate 3 ∘ p) = 0) :
    ∃ h : (Fin m → Fin 2) → V, (∀ r, ¬ Function.Surjective r → h r = 0) ∧
      ∀ p : Fin m → Fin 3, Function.Surjective p →
        g p = -h (Fin.predAbove 0 ∘ p) + h (Fin.predAbove 1 ∘ p) := by
  classical
  let blocks : Finset (Fin m) → Finset (Fin m) → Fin m → Fin 3 :=
    fun A T j => if j ∈ A then 0 else if j ∈ T then 1 else 2
  obtain ⟨H, hH⟩ := exists_potential_of_additive (fun A T => g (blocks A T))
    (fun A T U hA hAT hTU hU => by
    let q : Fin m → Fin 4 := fun j =>
      if j ∈ A then 0 else if j ∈ T then 1 else if j ∈ U then 2 else 3
    have hq : Function.Surjective q := by
      obtain ⟨x, hx⟩ := hA
      obtain ⟨y, hyT, hyA⟩ := exists_of_ssubset hAT
      obtain ⟨z, hzU, hzT⟩ := exists_of_ssubset hTU
      obtain ⟨u, -, huU⟩ := exists_of_ssubset (ssubset_univ_iff.2 hU)
      intro i
      fin_cases i
      · exact ⟨x, if_pos hx⟩
      · exact ⟨y, by simp [q, hyA, hyT]⟩
      · have hzA : z ∉ A := fun h => hzT (hAT.subset h)
        exact ⟨z, by simp [q, hzU, hzT, hzA]⟩
      · have huT : u ∉ T := fun h => huU (hTU.subset h)
        have huA : u ∉ A := fun h => huT (hAT.subset h)
        exact ⟨u, by simp [q, huU, huT, huA]⟩
    have e := hd q hq
    have e₀ : Fin.predAbove 0 ∘ q = blocks T U := funext fun j => by
      by_cases h₁ : j ∈ A
      · simp [q, blocks, h₁, hAT.subset h₁]
      · by_cases h₂ : j ∈ T <;> by_cases h₃ : j ∈ U <;> simp [q, blocks, h₁, h₂, h₃]
    have e₁ : Fin.predAbove 1 ∘ q = blocks A U := funext fun j => by
      by_cases h₁ : j ∈ A
      · simp [q, blocks, h₁]
      · by_cases h₂ : j ∈ T
        · simp [q, blocks, h₁, h₂, hTU.subset h₂]; decide
        · by_cases h₃ : j ∈ U <;> simp [q, blocks, h₁, h₂, h₃] <;> decide
    have e₂ : Fin.predAbove 2 ∘ q = blocks A T := funext fun j => by
      by_cases h₁ : j ∈ A
      · simp [q, blocks, h₁]
      · by_cases h₂ : j ∈ T
        · simp [q, blocks, h₁, h₂]; decide
        · by_cases h₃ : j ∈ U <;> simp [q, blocks, h₁, h₂, h₃] <;> decide
    rw [e₀, e₁, e₂] at e
    rw [← sub_eq_zero, ← e, ← sub_eq_zero]
    have e' : g (blocks A U) = g (blocks T U) + g (blocks A T) := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← e]; abel
    rw [e']; abel)
    (fun hm a b c hab hac hbc => by
      have hm' : m = 3 := by simpa using hm
      have cover : ∀ j, j = a ∨ j = b ∨ j = c := fun j => by
        have := eq_univ_of_card ({a, b, c} : Finset (Fin m))
          (by simp [hab, hac, hbc, hm'])
        simpa using this.ge (mem_univ j)
      let P : Fin m → Fin m → Fin m → Fin 3 := fun x y j =>
        if j = x then 0 else if j = y then 1 else 2
      have s₁ : Function.Surjective (P a b) := fun i => by
        fin_cases i
        exacts [⟨a, if_pos rfl⟩, ⟨b, by simp [P, hab.symm]⟩,
          ⟨c, by simp [P, hac.symm, hbc.symm]⟩]
      have s₂ : Function.Surjective (P b a) := fun i => by
        fin_cases i
        exacts [⟨b, if_pos rfl⟩, ⟨a, by simp [P, hab]⟩,
          ⟨c, by simp [P, hac.symm, hbc.symm]⟩]
      have c₁ := hc hm' _ s₁
      have c₂ := hc hm' _ s₂
      have r₁ : finRotate 3 ∘ P a b = blocks {c} {a, c} ∧
          finRotate 3 ∘ finRotate 3 ∘ P a b = blocks {b} {b, c} ∧
          P a b = blocks {a} {a, b} := by
        refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;>
        rcases cover j with rfl | rfl | rfl <;>
          simp [P, blocks, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      have r₂ : finRotate 3 ∘ P b a = blocks {c} {b, c} ∧
          finRotate 3 ∘ finRotate 3 ∘ P b a = blocks {a} {a, c} ∧
          P b a = blocks {b} {a, b} := by
        refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;>
        rcases cover j with rfl | rfl | rfl <;>
          simp [P, blocks, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      rw [r₁.2.1, r₁.1, r₁.2.2] at c₁
      rw [r₂.2.1, r₂.1, r₂.2.2] at c₂
      rw [← sub_eq_zero]
      calc _ = (g (blocks {b} {a, b}) + g (blocks {c} {b, c}) + g (blocks {a} {a, c}))
            - (g (blocks {a} {a, b}) + g (blocks {c} {a, c}) + g (blocks {b} {b, c})) := by abel
        _ = 0 := by rw [c₁, c₂, sub_zero])
  refine ⟨fun r => if Function.Surjective r then H {j | r j = 0} else 0,
    fun r hr => if_neg hr, fun p hp => ?_⟩
  have hsurj : ∀ i : Fin 2, Function.Surjective (Fin.predAbove i : Fin 3 → Fin 2) := by decide
  beta_reduce
  rw [if_pos ((hsurj 0).comp hp), if_pos ((hsurj 1).comp hp)]
  have e₀ : ({j | (Fin.predAbove 0 ∘ p) j = 0} : Finset (Fin m)) =
      univ.filter fun j => p j ≠ 2 := by
    ext j
    have : ∀ i : Fin 3, (Fin.predAbove (0 : Fin 2) i = 0) ↔ i ≠ 2 := by decide
    simp [this]
  have e₁ : ({j | (Fin.predAbove 1 ∘ p) j = 0} : Finset (Fin m)) =
      univ.filter fun j => p j = 0 := by
    ext j
    have : ∀ i : Fin 3, (Fin.predAbove (1 : Fin 2) i = 0) ↔ i = 0 := by decide
    simp [this]
  rw [e₀, e₁, neg_add_eq_sub]
  obtain ⟨x, hx⟩ := hp 0
  obtain ⟨y, hy⟩ := hp 1
  obtain ⟨z, hz⟩ := hp 2
  rw [hH _ _ ⟨x, by simp [hx]⟩
    ((ssubset_iff_of_subset fun j hj => by simp at hj ⊢; simp [hj]).2
      ⟨y, by simp [hy], by simp [hy]⟩)
    fun h => by simpa [hz] using h.ge (mem_univ z)]
  congr 1
  funext j
  have : p j = 0 ∨ p j = 1 ∨ p j = 2 := by
    generalize p j = i; revert i; decide
  rcases this with h | h | h <;> simp [blocks, h]

/-- A function on surjections onto three ordered blocks, killed by the alternating sum of the
merges of four blocks and, for three points, by cyclic sums, is a difference of merges of a function
on two blocks with values in the additive subgroup that it generates. -/
theorem exists_eq_mergeDifference {m : ℕ} (g : (Fin m → Fin 3) → V)
    (hd : ∀ q : Fin m → Fin 4, Function.Surjective q →
      g (Fin.predAbove 0 ∘ q) - g (Fin.predAbove 1 ∘ q) + g (Fin.predAbove 2 ∘ q) = 0)
    (hc : m = 3 → ∀ p : Fin m → Fin 3, Function.Surjective p →
      g p + g (finRotate 3 ∘ p) + g (finRotate 3 ∘ finRotate 3 ∘ p) = 0) :
    ∃ h : (Fin m → Fin 2) → V, (∀ r, ¬ Function.Surjective r → h r = 0) ∧
      (∀ r, h r ∈ AddSubgroup.closure (Set.range g)) ∧
      ∀ p : Fin m → Fin 3, Function.Surjective p →
        g p = -h (Fin.predAbove 0 ∘ p) + h (Fin.predAbove 1 ∘ p) := by
  obtain ⟨h, h0, hh⟩ := exists_eq_mergeDifference_aux
    (fun p => (⟨g p, AddSubgroup.subset_closure (Set.mem_range_self p)⟩ :
      AddSubgroup.closure (Set.range g)))
    (fun q hq => Subtype.ext (hd q hq)) fun hm p hp => Subtype.ext (hc hm p hp)
  exact ⟨fun r => h r, fun r hr => congrArg Subtype.val (h0 r hr), fun r => (h r).2,
    fun p hp => congrArg Subtype.val (hh p hp)⟩

end Canon.FiniteType
