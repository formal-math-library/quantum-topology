/-
The numbers of generators of the knot DGA in each degree.
-/
import Canon.KnotContact.DGA
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The numbers of generators of the knot DGA

On a finite set of `m` strands the generators of degree `0` are the `m (m - 1)` cords, there are
`m (3 m - 1)` of degree `1`, `2 m²` of degree `2` and none of higher degree.  For two strands the
lists are those of the Hopf link.
-/

namespace KnotContact

variable {ι : Type*}

/-- The generators of degree `0` are the cords. -/
theorem Generator.degree_eq_zero_iff {g : Generator ι} :
    g.degree = 0 ↔ ∃ p, g = .a p := by
  cases g <;> simp [Generator.degree]

/-- The generators of degree `1` are the `b`, the `c` and the `d`. -/
theorem Generator.degree_eq_one_iff {g : Generator ι} :
    g.degree = 1 ↔ (∃ p, g = .b p) ∨ (∃ i j, g = .c i j) ∨ ∃ i j, g = .d i j := by
  cases g <;> simp [Generator.degree]

/-- The generators of degree `2` are the `e` and the `f`. -/
theorem Generator.degree_eq_two_iff {g : Generator ι} :
    g.degree = 2 ↔ (∃ i j, g = .e i j) ∨ ∃ i j, g = .f i j := by
  cases g <;> simp [Generator.degree]

/-- No generator has degree above `2`. -/
theorem Generator.degree_le_two (g : Generator ι) : g.degree ≤ 2 := by
  cases g <;> simp [Generator.degree]

variable [Fintype ι]

/-- There are `m (m - 1)` ordered pairs of different strands among `m`. -/
theorem card_pairs_ne [DecidableEq ι] :
    Fintype.card {p : ι × ι // p.1 ≠ p.2} = Fintype.card ι * (Fintype.card ι - 1) := by
  rw [Fintype.card_congr
    ({ toFun := fun p => ⟨p.1.1, ⟨p.1.2, fun h => p.2 h.symm⟩⟩
       invFun := fun p => ⟨(p.1, p.2.1), fun h => p.2.2 h.symm⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      {p : ι × ι // p.1 ≠ p.2} ≃ Σ i : ι, {j : ι // j ≠ i})]
  simp [Fintype.card_subtype_compl]

/-- There are `m (m - 1)` generators of degree `0`. -/
theorem Generator.natCard_degree_zero :
    Nat.card {g : Generator ι // g.degree = 0} = Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  rw [← card_pairs_ne, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p => (⟨.a p, rfl⟩ : {g : Generator ι // g.degree = 0})) ⟨?_, ?_⟩)).symm
  · intro p q h
    simpa using congrArg Subtype.val h
  · rintro ⟨g, hg⟩
    obtain ⟨p, rfl⟩ := Generator.degree_eq_zero_iff.1 hg
    exact ⟨p, rfl⟩

/-- There are `m (3 m - 1)` generators of degree `1`. -/
theorem Generator.natCard_degree_one :
    Nat.card {g : Generator ι // g.degree = 1} = Fintype.card ι * (3 * Fintype.card ι - 1) := by
  classical
  have e : {p : ι × ι // p.1 ≠ p.2} ⊕ (ι × ι) ⊕ (ι × ι) ≃ {g : Generator ι // g.degree = 1} :=
    Equiv.ofBijective (fun x => match x with
      | .inl p => ⟨.b p, rfl⟩
      | .inr (.inl p) => ⟨.c p.1 p.2, rfl⟩
      | .inr (.inr p) => ⟨.d p.1 p.2, rfl⟩) <| by
      refine ⟨?_, ?_⟩
      · rintro (p | ⟨i, j⟩ | ⟨i, j⟩) (q | ⟨k, l⟩ | ⟨k, l⟩) h <;>
        have h' := congrArg Subtype.val h <;> simp at h' <;> simp_all
      · rintro ⟨g, hg⟩
        rcases Generator.degree_eq_one_iff.1 hg with ⟨p, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
        · exact ⟨.inl p, rfl⟩
        · exact ⟨.inr (.inl (i, j)), rfl⟩
        · exact ⟨.inr (.inr (i, j)), rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, card_pairs_ne]
  cases Fintype.card ι with
  | zero => rfl
  | succ k =>
    rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega, Nat.add_sub_cancel]
    ring

/-- There are `2 m²` generators of degree `2`. -/
theorem Generator.natCard_degree_two :
    Nat.card {g : Generator ι // g.degree = 2} = 2 * Fintype.card ι ^ 2 := by
  have e : (ι × ι) ⊕ (ι × ι) ≃ {g : Generator ι // g.degree = 2} :=
    Equiv.ofBijective (fun x => match x with
      | .inl p => ⟨.e p.1 p.2, rfl⟩
      | .inr p => ⟨.f p.1 p.2, rfl⟩) <| by
      refine ⟨?_, ?_⟩
      · rintro (⟨i, j⟩ | ⟨i, j⟩) (⟨k, l⟩ | ⟨k, l⟩) h <;>
        have h' := congrArg Subtype.val h <;> simp at h' <;> simp_all
      · rintro ⟨g, hg⟩
        rcases Generator.degree_eq_two_iff.1 hg with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
        · exact ⟨.inl (i, j), rfl⟩
        · exact ⟨.inr (i, j), rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

/-- The lists for the Hopf link on two strands: `a₁₂`, `a₂₁` in degree `0`, and `b₁₂`, `b₂₁`,
`c₁₁` to `c₂₂`, `d₁₁` to `d₂₂` in degree `1`. -/
theorem Generator.two_strand_lists (g : Generator (Fin 2)) :
    (g.degree = 0 ↔ g = .a ⟨(0, 1), by decide⟩ ∨ g = .a ⟨(1, 0), by decide⟩) ∧
      (g.degree = 1 ↔ g = .b ⟨(0, 1), by decide⟩ ∨ g = .b ⟨(1, 0), by decide⟩ ∨
        g = .c 0 0 ∨ g = .c 0 1 ∨ g = .c 1 0 ∨ g = .c 1 1 ∨
        g = .d 0 0 ∨ g = .d 0 1 ∨ g = .d 1 0 ∨ g = .d 1 1) := by
  cases g with
  | a p => obtain ⟨⟨i, j⟩, h⟩ := p; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl h | simp [Generator.degree]
  | b p => obtain ⟨⟨i, j⟩, h⟩ := p; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl h | simp [Generator.degree]
  | c i j => fin_cases i <;> fin_cases j <;> simp [Generator.degree]
  | d i j => fin_cases i <;> fin_cases j <;> simp [Generator.degree]
  | e i j => simp [Generator.degree]
  | f i j => simp [Generator.degree]

end KnotContact
