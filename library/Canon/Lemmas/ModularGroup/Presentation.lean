/-
The presentation of the modular group by generators and relations.
-/
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The presentation `SL(2, ℤ) = ⟨s, t | (st)³ = s², s⁴ = 1⟩`

Mathlib proves that `ModularGroup.S = !![0, -1; 1, 0]` and `ModularGroup.T = !![1, 1; 0, 1]`
generate `SL(2, ℤ)`. This file proves that the two relations `(S T)³ = S²` and `S⁴ = 1` present
the group (formula (8.63) of Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*).

## Main results

* `ModularGroup.presentationEquiv`: the isomorphism
  `PresentedGroup ModularGroup.presentationRelators ≃* SL(2, ℤ)` sending the two generators to
  `S` and `T`.
* `ModularGroup.lift`: for `s t` in a group `H` with `(s * t) ^ 3 = s ^ 2` and `s ^ 4 = 1`, the
  homomorphism `SL(2, ℤ) →* H` with `S ↦ s` and `T ↦ t`; `ModularGroup.lift_S`,
  `ModularGroup.lift_T`, and uniqueness `ModularGroup.monoidHom_ext`.

## Proof

Write `u = s t` in the presented group. Every element has the shape
`c * u ^ a * w * s ^ b` with `c ∈ {1, s²}`, `a < 3`, `b < 2` and `w` a product of copies of
`t` and `t s t` (`ModularGroup.Presentation.exists_normal_form`). The images of `t` and `t s t`
are `!![1, 1; 0, 1]` and `!![1, 0; 1, 1]`; a nonempty product of these has nonnegative entries,
diagonal entries at least one and a nonzero off-diagonal entry, which none of the twelve matrices
`± U ^ (-a) S ^ (-b)` has. Hence an element mapping to `1` has `w` empty, and then it is `1`.
-/

open Matrix MatrixGroups

namespace ModularGroup

/-- The relators `(s t)³ s⁻²` and `s⁴` in the free group on `Bool`; the letter `false` stands for
`s` and the letter `true` for `t`. -/
def presentationRelators : Set (FreeGroup Bool) :=
  {(FreeGroup.of false * FreeGroup.of true) ^ 3 * (FreeGroup.of false ^ 2)⁻¹,
    FreeGroup.of false ^ 4}

namespace Presentation

/-- The generator `s` of the presented group. -/
def s : PresentedGroup presentationRelators := PresentedGroup.of false

/-- The generator `t` of the presented group. -/
def t : PresentedGroup presentationRelators := PresentedGroup.of true

/-- The element `u = s t` of the presented group; it has order six. -/
def u : PresentedGroup presentationRelators := s * t

/-- The relation `s⁴ = 1` in the presented group. -/
theorem s_pow_four : s ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := presentationRelators)
    (x := FreeGroup.of false ^ 4) (by simp [presentationRelators])
  simpa [s, PresentedGroup.of] using h

/-- The relation `(s t)³ = s²` in the presented group. -/
theorem u_pow_three : u ^ 3 = s ^ 2 := by
  have h := PresentedGroup.one_of_mem (rels := presentationRelators)
    (x := (FreeGroup.of false * FreeGroup.of true) ^ 3 * (FreeGroup.of false ^ 2)⁻¹)
    (by simp [presentationRelators])
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  simpa [u, s, t, PresentedGroup.of] using h

/-- The product of the list of copies of `t` (letter `false`) and `t s t` (letter `true`). -/
def word (w : List Bool) : PresentedGroup presentationRelators :=
  (w.map fun e => if e then t * s * t else t).prod

/-- The homomorphism from the presented group to `SL(2, ℤ)` with `s ↦ S` and `t ↦ T`. -/
def toSL : PresentedGroup presentationRelators →* SL(2, ℤ) :=
  PresentedGroup.toGroup (f := fun e => if e then T else S) (by
    intro r hr
    simp only [presentationRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, Bool.false_eq_true, if_false,
        if_true]
      decide
    · simp only [map_pow, FreeGroup.lift_apply_of, Bool.false_eq_true, if_false]
      decide)

/-- The comparison map sends `s` to `S`. -/
theorem toSL_s : toSL s = S := by
  simp [toSL, s]

/-- The comparison map sends `t` to `T`. -/
theorem toSL_t : toSL t = T := by
  simp [toSL, t]

/-- The comparison map sends `u = s t` to `S T`. -/
theorem toSL_u : toSL u = S * T := by
  simp [u, toSL_s, toSL_t]

/-- The product in `SL(2, ℤ)` of the list of copies of `T` (letter `false`) and `T S T`
(letter `true`). -/
def matWord (w : List Bool) : SL(2, ℤ) :=
  (w.map fun e => if e then T * S * T else T).prod

/-- The comparison map sends a word in `t`, `t s t` to the same word in `T`, `T S T`. -/
theorem toSL_word (w : List Bool) : toSL (word w) = matWord w := by
  induction w with
  | nil => simp [word, matWord]
  | cons e w ih =>
    have h : word (e :: w) = (if e then t * s * t else t) * word w := by simp [word]
    have h' : matWord (e :: w) = (if e then T * S * T else T) * matWord w := by simp [matWord]
    rw [h, h', map_mul, ih]
    cases e <;> simp [toSL_s, toSL_t]

/-- The matrix `T S T` is the lower unipotent `!![1, 0; 1, 1]`. -/
theorem coe_TST : ((T * S * T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] := by
  decide

/-- Entries of a word in `T` and `T S T`: the off-diagonal entries are nonnegative and the
diagonal entries are at least one. -/
theorem matWord_entries (w : List Bool) :
    0 ≤ (matWord w) 0 1 ∧ 0 ≤ (matWord w) 1 0 ∧ 1 ≤ (matWord w) 0 0 ∧ 1 ≤ (matWord w) 1 1 := by
  induction w with
  | nil => simp [matWord]
  | cons e w ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have h' : matWord (e :: w) = (if e then T * S * T else T) * matWord w := by simp [matWord]
    rw [h']
    cases e
    · simp only [Bool.false_eq_true, if_false, SpecialLinearGroup.coe_mul, coe_T, Matrix.mul_apply,
        Fin.sum_univ_two]
      simp
      omega
    · simp only [if_true, SpecialLinearGroup.coe_mul (T * S * T), coe_TST, Matrix.mul_apply,
        Fin.sum_univ_two]
      simp
      omega

/-- A nonempty word in `T` and `T S T` has a positive off-diagonal entry. -/
theorem matWord_cons_offDiag (e : Bool) (w : List Bool) :
    1 ≤ (matWord (e :: w)) 0 1 + (matWord (e :: w)) 1 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := matWord_entries w
  have h' : matWord (e :: w) = (if e then T * S * T else T) * matWord w := by simp [matWord]
  rw [h']
  cases e
  · simp only [Bool.false_eq_true, if_false, SpecialLinearGroup.coe_mul, coe_T, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp
    omega
  · simp only [if_true, SpecialLinearGroup.coe_mul (T * S * T), coe_TST, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp
    omega

/-- `s²` commutes with `u`, being `u³`. -/
theorem s_sq_mul_u : s ^ 2 * u = u * s ^ 2 := by
  rw [← u_pow_three, ← pow_succ, ← pow_succ']

/-- The elements `1` and `s²` commute with `s`. -/
theorem central_mul_s {c : PresentedGroup presentationRelators} (hc : c = 1 ∨ c = s ^ 2) :
    c * s = s * c := by
  rcases hc with rfl | rfl
  · simp
  · rw [← pow_succ, ← pow_succ']

/-- The elements `1` and `s²` commute with `u`. -/
theorem central_mul_u {c : PresentedGroup presentationRelators} (hc : c = 1 ∨ c = s ^ 2) :
    c * u = u * c := by
  rcases hc with rfl | rfl
  · simp
  · exact s_sq_mul_u

/-- The set `{1, s²}` is stable under multiplication by `s²`. -/
theorem central_mul_s_sq {c : PresentedGroup presentationRelators} (hc : c = 1 ∨ c = s ^ 2) :
    c * s ^ 2 = 1 ∨ c * s ^ 2 = s ^ 2 := by
  rcases hc with rfl | rfl
  · right; simp
  · left; rw [← pow_add]; exact s_pow_four

/-- The property of having a normal form `c * u ^ a * w * s ^ b`, with `c ∈ {1, s²}`, `a < 3`,
`b < 2` and `w` a word in `t` and `t s t`. -/
def HasNormalForm (g : PresentedGroup presentationRelators) : Prop :=
  ∃ (c : PresentedGroup presentationRelators) (a : ℕ) (w : List Bool) (b : ℕ),
    (c = 1 ∨ c = s ^ 2) ∧ a < 3 ∧ b < 2 ∧ g = c * u ^ a * word w * s ^ b

/-- Normal forms are stable under left multiplication by `u`. -/
theorem hasNormalForm_u_mul {g : PresentedGroup presentationRelators} (hg : HasNormalForm g) :
    HasNormalForm (u * g) := by
  obtain ⟨c, a, w, b, hc, ha, hb, rfl⟩ := hg
  have key : u * (c * u ^ a * word w * s ^ b) = c * u ^ (a + 1) * word w * s ^ b := by
    rw [pow_succ']
    simp only [← mul_assoc]
    rw [central_mul_u hc]
  rw [key]
  rcases Nat.lt_or_ge (a + 1) 3 with h | h
  · exact ⟨c, a + 1, w, b, hc, h, hb, rfl⟩
  · have ha2 : a = 2 := by omega
    subst ha2
    refine ⟨c * s ^ 2, 0, w, b, central_mul_s_sq hc, by norm_num, hb, ?_⟩
    rw [u_pow_three, pow_zero, mul_one]

/-- Normal forms are stable under left multiplication by `s`. -/
theorem hasNormalForm_s_mul {g : PresentedGroup presentationRelators} (hg : HasNormalForm g) :
    HasNormalForm (s * g) := by
  obtain ⟨c, a, w, b, hc, ha, hb, rfl⟩ := hg
  have key : s * (c * u ^ a * word w * s ^ b) = c * (s * u ^ a) * word w * s ^ b := by
    simp only [← mul_assoc]
    rw [central_mul_s hc]
  rw [key]
  interval_cases a
  · -- `a = 0`
    rw [pow_zero, mul_one]
    cases w with
    | nil =>
      interval_cases b
      · exact ⟨c, 0, [], 1, hc, by norm_num, by norm_num, by simp [word]⟩
      · refine ⟨c * s ^ 2, 0, [], 0, central_mul_s_sq hc, by norm_num, by norm_num, ?_⟩
        simp [word, pow_two, mul_assoc]
    | cons e w =>
      have h : word (e :: w) = (if e then t * s * t else t) * word w := by simp [word]
      rw [h]
      cases e
      · refine ⟨c, 1, w, b, hc, by norm_num, hb, ?_⟩
        simp [u, mul_assoc]
      · refine ⟨c, 2, w, b, hc, by norm_num, hb, ?_⟩
        simp [u, pow_two, mul_assoc]
  · -- `a = 1`
    refine ⟨c * s ^ 2, 0, false :: w, b, central_mul_s_sq hc, by norm_num, hb, ?_⟩
    have h : word (false :: w) = t * word w := by simp [word]
    rw [h]
    simp [u, pow_two, mul_assoc]
  · -- `a = 2`
    refine ⟨c * s ^ 2, 0, true :: w, b, central_mul_s_sq hc, by norm_num, hb, ?_⟩
    have h : word (true :: w) = t * s * t * word w := by simp [word]
    rw [h]
    simp [u, pow_two, mul_assoc]

/-- Every element of the presented group has a normal form. -/
theorem exists_normal_form (g : PresentedGroup presentationRelators) : HasNormalForm g := by
  -- the submonoid of elements whose left multiplication preserves normal forms
  let K : Submonoid (PresentedGroup presentationRelators) :=
    { carrier := {h | ∀ g, HasNormalForm g → HasNormalForm (h * g)}
      one_mem' := fun g hg => by simpa using hg
      mul_mem' := fun {a b} ha hb g hg => by
        rw [mul_assoc]
        exact ha _ (hb _ hg) }
  have hs : s ∈ K := fun g hg => hasNormalForm_s_mul hg
  have hu : u ∈ K := fun g hg => hasNormalForm_u_mul hg
  have hsinv : s⁻¹ ∈ K := by
    have h : s⁻¹ = s ^ 3 := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ']
      exact s_pow_four
    rw [h]
    exact pow_mem hs 3
  have ht : t ∈ K := by
    have h : t = s⁻¹ * u := by simp [u]
    rw [h]
    exact mul_mem hsinv hu
  have hu6 : u ^ 6 = 1 := by
    have h : u ^ 6 = (u ^ 3) ^ 2 := by rw [← pow_mul]
    rw [h, u_pow_three, ← pow_mul]
    exact s_pow_four
  have htinv : t⁻¹ ∈ K := by
    have h : t⁻¹ = u ^ 5 * s := by
      have h1 : u⁻¹ = u ^ 5 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ']
        exact hu6
      have h2 : t⁻¹ = u⁻¹ * s := by simp [u]
      rw [h2, h1]
    rw [h]
    exact mul_mem (pow_mem hu 5) hs
  have hall : ∀ h : PresentedGroup presentationRelators, h ∈ K := by
    intro h
    induction h using PresentedGroup.induction_on with
    | H z =>
      induction z using FreeGroup.induction_on with
      | C1 =>
        rw [map_one]
        exact K.one_mem
      | of x =>
        cases x
        · exact hs
        · exact ht
      | inv_of x _ =>
        rw [map_inv]
        cases x
        · exact hsinv
        · exact htinv
      | mul x y hx hy =>
        rw [map_mul]
        exact mul_mem hx hy
  have h1 : HasNormalForm (1 : PresentedGroup presentationRelators) :=
    ⟨1, 0, [], 0, Or.inl rfl, by norm_num, by norm_num, by simp [word]⟩
  simpa using hall g 1 h1


/-- None of the twelve matrices `(c (S T) ^ a)⁻¹ (S ^ b)⁻¹`, `c = ± 1`, `a < 3`, `b < 2`, has
the sign pattern of a nonempty word in `T` and `T S T`. -/
theorem not_entries_of_small :
    ∀ c : Fin 2, ∀ a : Fin 3, ∀ b : Fin 2,
      ¬ (0 ≤ ((S ^ (2 * c.val) * (S * T) ^ a.val)⁻¹ * (S ^ b.val)⁻¹ : SL(2, ℤ)) 0 1 ∧
        0 ≤ ((S ^ (2 * c.val) * (S * T) ^ a.val)⁻¹ * (S ^ b.val)⁻¹ : SL(2, ℤ)) 1 0 ∧
        1 ≤ ((S ^ (2 * c.val) * (S * T) ^ a.val)⁻¹ * (S ^ b.val)⁻¹ : SL(2, ℤ)) 0 0 ∧
        1 ≤ ((S ^ (2 * c.val) * (S * T) ^ a.val)⁻¹ * (S ^ b.val)⁻¹ : SL(2, ℤ)) 1 1 ∧
        1 ≤ ((S ^ (2 * c.val) * (S * T) ^ a.val)⁻¹ * (S ^ b.val)⁻¹ : SL(2, ℤ)) 0 1 +
          ((S ^ (2 * c.val) * (S * T) ^ a.val)⁻¹ * (S ^ b.val)⁻¹ : SL(2, ℤ)) 1 0) := by
  decide

/-- Among the twelve matrices `S ^ (2 c) (S T) ^ a S ^ b`, `c < 2`, `a < 3`, `b < 2`, only the
one with `c = a = b = 0` is the identity. -/
theorem small_eq_one :
    ∀ c : Fin 2, ∀ a : Fin 3, ∀ b : Fin 2,
      (S ^ (2 * c.val) * (S * T) ^ a.val * S ^ b.val : SL(2, ℤ)) = 1 → c = 0 ∧ a = 0 ∧ b = 0 := by
  decide

/-- The comparison map from the presented group to `SL(2, ℤ)` has trivial kernel. -/
theorem eq_one_of_toSL_eq_one {g : PresentedGroup presentationRelators} (hg : toSL g = 1) :
    g = 1 := by
  obtain ⟨c, a, w, b, hc, ha, hb, rfl⟩ := exists_normal_form g
  -- write `c = s ^ (2 * e)` with `e < 2`
  obtain ⟨e, he⟩ : ∃ e : Fin 2, c = s ^ (2 * e.val) := by
    rcases hc with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  subst he
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, toSL_s, toSL_u, toSL_word] at hg
  cases w with
  | nil =>
    have hw : matWord [] = 1 := by simp [matWord]
    rw [hw, mul_one] at hg
    obtain ⟨h1, h2, h3⟩ := small_eq_one e ⟨a, ha⟩ ⟨b, hb⟩ hg
    have ha0 : a = 0 := by simpa using congrArg Fin.val h2
    have hb0 : b = 0 := by simpa using congrArg Fin.val h3
    subst h1 ha0 hb0
    simp [word]
  | cons x w =>
    exfalso
    have hM : matWord (x :: w) = (S ^ (2 * e.val) * (S * T) ^ a)⁻¹ * (S ^ b)⁻¹ := by
      calc matWord (x :: w)
          = (S ^ (2 * e.val) * (S * T) ^ a)⁻¹ *
              (S ^ (2 * e.val) * (S * T) ^ a * matWord (x :: w) * S ^ b) * (S ^ b)⁻¹ := by
            group
        _ = (S ^ (2 * e.val) * (S * T) ^ a)⁻¹ * (S ^ b)⁻¹ := by rw [hg, mul_one]
    obtain ⟨h1, h2, h3, h4⟩ := matWord_entries (x :: w)
    have h5 := matWord_cons_offDiag x w
    rw [hM] at h1 h2 h3 h4 h5
    exact not_entries_of_small e ⟨a, ha⟩ ⟨b, hb⟩ ⟨h1, h2, h3, h4, h5⟩

/-- The comparison map from the presented group to `SL(2, ℤ)` is injective. -/
theorem toSL_injective : Function.Injective toSL :=
  (injective_iff_map_eq_one toSL).2 fun _ h => eq_one_of_toSL_eq_one h

/-- The comparison map from the presented group to `SL(2, ℤ)` is surjective, because `S` and `T`
generate. -/
theorem toSL_surjective : Function.Surjective toSL := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact ⟨s, toSL_s⟩
  · exact ⟨t, toSL_t⟩

end Presentation

open Presentation

/-- The modular group is presented by two generators `s`, `t` and the relations `(s t)³ = s²`,
`s⁴ = 1`: the isomorphism from the presented group sending `s` to `S = !![0, -1; 1, 0]` and `t`
to `T = !![1, 1; 0, 1]`. -/
noncomputable def presentationEquiv : PresentedGroup presentationRelators ≃* SL(2, ℤ) :=
  MulEquiv.ofBijective toSL ⟨toSL_injective, toSL_surjective⟩

/-- The presentation isomorphism sends the first generator to `S`. -/
theorem presentationEquiv_of_false : presentationEquiv (PresentedGroup.of false) = S :=
  toSL_s

/-- The presentation isomorphism sends the second generator to `T`. -/
theorem presentationEquiv_of_true : presentationEquiv (PresentedGroup.of true) = T :=
  toSL_t

/-- Two homomorphisms out of `SL(2, ℤ)` that agree on `S` and `T` are equal. -/
theorem monoidHom_ext {H : Type*} [Monoid H] {f g : SL(2, ℤ) →* H} (hS : f S = g S)
    (hT : f T = g T) : f = g := by
  refine MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators ?_
  rintro x (rfl | rfl)
  · exact hS
  · exact hT

section lift

variable {H : Type*} [Group H]

/-- The universal property of the presentation: elements `s`, `t` of a group `H` with
`(s * t) ^ 3 = s ^ 2` and `s ^ 4 = 1` determine a homomorphism `SL(2, ℤ) →* H` with `S ↦ s` and
`T ↦ t`. -/
noncomputable def lift (s t : H) (h₁ : (s * t) ^ 3 = s ^ 2) (h₂ : s ^ 4 = 1) : SL(2, ℤ) →* H :=
  (PresentedGroup.toGroup (f := fun e => if e then t else s) (by
    intro r hr
    simp only [presentationRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, Bool.false_eq_true, if_false,
        if_true]
      rw [h₁, mul_inv_cancel]
    · simp only [map_pow, FreeGroup.lift_apply_of, Bool.false_eq_true, if_false]
      exact h₂)).comp presentationEquiv.symm.toMonoidHom

/-- The lift sends `S` to the first chosen element. -/
theorem lift_S (s t : H) (h₁ : (s * t) ^ 3 = s ^ 2) (h₂ : s ^ 4 = 1) : lift s t h₁ h₂ S = s := by
  have h : presentationEquiv.symm S = PresentedGroup.of false := by
    rw [MulEquiv.symm_apply_eq, presentationEquiv_of_false]
  simp [lift, h]

/-- The lift sends `T` to the second chosen element. -/
theorem lift_T (s t : H) (h₁ : (s * t) ^ 3 = s ^ 2) (h₂ : s ^ 4 = 1) : lift s t h₁ h₂ T = t := by
  have h : presentationEquiv.symm T = PresentedGroup.of true := by
    rw [MulEquiv.symm_apply_eq, presentationEquiv_of_true]
  simp [lift, h]

/-- Conversely the images of `S` and `T` under any homomorphism satisfy the two relations. -/
theorem map_relations (f : SL(2, ℤ) →* H) : (f S * f T) ^ 3 = f S ^ 2 ∧ f S ^ 4 = 1 := by
  have h1 : (S * T) ^ 3 = S ^ 2 := by decide
  have h2 : S ^ 4 = 1 := by decide
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_pow, ← map_pow, h1]
  · rw [← map_pow, h2, map_one]

end lift

end ModularGroup
