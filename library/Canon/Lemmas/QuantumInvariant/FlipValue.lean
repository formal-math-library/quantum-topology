/-
The state sum of a closed braid for the flip of the tensor square.
-/
import Canon.Lemmas.QuantumInvariant.SlotWeight

/-!
# The state sum of the flip

For the flip `x ⊗ y ↦ y ⊗ x` in the place of the braiding, the operator of a braid word on the
tensor power is the permutation of the tensor factors by the permutation of the word, and the
weighted trace of the state sum is a product over the components of the closure: a state
contributes exactly when it is constant on each cycle of the permutation.
-/

namespace QuantumInvariant

open IsLinkValue

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

variable (ι K) in
/-- The flip of the tensor square of a space with basis `ι`: the matrix of `x ⊗ y ↦ y ⊗ x`. -/
def flipMatrix : Matrix (ι × ι) (ι × ι) K :=
  (1 : Matrix (ι × ι) (ι × ι) K).submatrix id Prod.swap

omit [Fintype ι] in
/-- The entries of the flip: `1` where the two pairs are each other's swaps, `0` elsewhere. -/
theorem flipMatrix_apply (p q : ι × ι) :
    flipMatrix ι K p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  simp [flipMatrix, Matrix.one_apply, Prod.ext_iff]

/-- The flip is an involution. -/
theorem flipMatrix_mul_self : flipMatrix ι K * flipMatrix ι K = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.2, p.1)]
  · simp only [flipMatrix_apply, Matrix.one_apply, Prod.ext_iff, and_self, if_true, one_mul]
    congr 1
    exact propext and_comm
  · intro r _ hr
    rw [flipMatrix_apply, if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact hr (Prod.ext h2.symm h1.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The flip is its own inverse. -/
theorem flipMatrix_inv : (flipMatrix ι K)⁻¹ = flipMatrix ι K :=
  Matrix.inv_eq_right_inv flipMatrix_mul_self

omit [Fintype ι] in
/-- The flip in the slots `i` and `i + 1` of the tensor power exchanges these two factors. -/
private theorem siteOp_flipMatrix_apply (i : Fin (n - 1)) (f g : Fin n → ι) :
    siteOp i (flipMatrix ι K) f g =
      if g = f ∘ Braid.BraidGroup.adjSwap n i then 1 else 0 := by
  set a : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ with ha
  set b : Fin n := ⟨i.val.succ, Nat.add_lt_of_lt_sub i.isLt⟩ with hb
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp [ha, hb] at this
  have hswap : Braid.BraidGroup.adjSwap n i = Equiv.swap a b := rfl
  have hne : ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → j ≠ a ∧ j ≠ b := by
    intro j h1 h2
    exact ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h])⟩
  have hval : siteOp i (flipMatrix ι K) f g =
      if ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → f j = g j then
        flipMatrix ι K (f a, f b) (g a, g b) else 0 := rfl
  rw [hval, hswap]
  by_cases h : g = f ∘ Equiv.swap a b
  · subst h
    rw [if_pos rfl, if_pos, flipMatrix_apply, if_pos]
    · simp
    · intro j h1 h2
      obtain ⟨hja, hjb⟩ := hne j h1 h2
      simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
  · rw [if_neg h]
    split_ifs with h1
    · rw [flipMatrix_apply, if_neg]
      rintro ⟨h2, h3⟩
      refine h (funext fun j => ?_)
      by_cases hja : j = a
      · subst hja
        simpa using h3.symm
      · by_cases hjb : j = b
        · subst hjb
          simpa using h2.symm
        · have : j.val ≠ i.val := fun hh => hja (Fin.ext hh)
          have h' : j.val ≠ i.val.succ := fun hh => hjb (Fin.ext hh)
          simpa [Equiv.swap_apply_of_ne_of_ne hja hjb] using (h1 j this h').symm
    · rfl

/-- The operator of a braid word for the flip is the permutation of the tensor factors by the
permutation of the word. -/
theorem wordOp_flipMatrix_apply (w : List (Fin (n - 1) × Bool)) (f g : Fin n → ι) :
    wordOp (flipMatrix ι K) w f g = if g = f ∘ Braid.strandPerm w then 1 else 0 := by
  induction w generalizing f g with
  | nil =>
    have h : wordOp (flipMatrix ι K) ([] : List (Fin (n - 1) × Bool)) = 1 := rfl
    rw [h, Matrix.one_apply, Braid.strandPerm_nil, Equiv.Perm.coe_one, Function.comp_id]
    exact if_congr eq_comm rfl rfl
  | cons l w ih =>
    have h : wordOp (flipMatrix ι K) (l :: w) =
        wordOp (flipMatrix ι K) w * siteOp l.1 (flipMatrix ι K) := by
      change wordOp (flipMatrix ι K) w *
        siteOp l.1 (if l.2 then flipMatrix ι K else (flipMatrix ι K)⁻¹) = _
      rw [flipMatrix_inv, ite_self]
    have hs : Braid.strandPerm (l :: w) = Braid.strandPerm w * Braid.BraidGroup.adjSwap n l.1 :=
      rfl
    rw [h, Matrix.mul_apply, Finset.sum_eq_single (f ∘ Braid.strandPerm w)]
    · rw [ih, if_pos rfl, one_mul, siteOp_flipMatrix_apply, hs, Equiv.Perm.coe_mul,
        Function.comp_assoc]
    · intro h' _ hh
      rw [ih, if_neg hh, zero_mul]
    · intro hh
      exact absurd (Finset.mem_univ _) hh

omit [Fintype ι] [DecidableEq ι] in
/-- A state is fixed by the permutation of a word exactly when it is constant on the
components of the closure. -/
private theorem eq_comp_strandPerm_iff (w : List (Fin (n - 1) × Bool)) (f : Fin n → ι) :
    f = f ∘ Braid.strandPerm w ↔
      ∃ g : ReshetikhinTuraev.Component w → ι, f = g ∘ ReshetikhinTuraev.Component.mk w := by
  constructor
  · intro h
    have h1 : ∀ x, f (Braid.strandPerm w x) = f x := fun x => (congrFun h x).symm
    have h2 : ∀ (k : ℕ) (x : Fin n), f ((Braid.strandPerm w ^ k) x) = f x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, ih, h1]
    refine ⟨Quotient.lift f ?_, rfl⟩
    intro x y hxy
    obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hxy
    rw [← hk, h2]
  · rintro ⟨g, rfl⟩
    funext x
    have : ReshetikhinTuraev.Component.mk w (Braid.strandPerm w x) =
        ReshetikhinTuraev.Component.mk w x :=
      Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
    simp [Function.comp_apply, this]

/-- Only the states that are constant on the components of the closure contribute to a
weighted trace of the operator of a braid word for the flip: the trace against a weight `F` of
the states is the sum of `F` over the states that are constant on the components. -/
theorem sum_mul_wordOp_flipMatrix (w : List (Fin (n - 1) × Bool)) (F : (Fin n → ι) → K) :
    ∑ f : Fin n → ι, F f * wordOp (flipMatrix ι K) w f f =
      ∑ g : ReshetikhinTuraev.Component w → ι, F (g ∘ ReshetikhinTuraev.Component.mk w) := by
  classical
  have : ∀ f : Fin n → ι, F f * wordOp (flipMatrix ι K) w f f =
      if f = f ∘ Braid.strandPerm w then F f else 0 := by
    intro f
    rw [wordOp_flipMatrix_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun f _ => this f, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun g _ => g ∘ ReshetikhinTuraev.Component.mk w) ?_ ?_ ?_ ?_
  · intro g _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (eq_comp_strandPerm_iff w _).2 ⟨g, rfl⟩⟩
  · intro g _ g' _ h
    funext k
    obtain ⟨a, rfl⟩ := Quotient.exists_rep k
    exact congrFun h a
  · intro f hf
    obtain ⟨g, hg⟩ := (eq_comp_strandPerm_iff w f).1 (Finset.mem_filter.1 hf).2
    exact ⟨g, Finset.mem_univ _, hg.symm⟩
  · intro g _
    rfl

/-- The weighted trace of the operator of a braid word for the flip: the product over the
components of the closure of the sums of the weights.  The weights are those of the state sum
`QuantumInvariant.IsLinkValue.braidValue`: the state `f` has the weight `ω k (col (f j))` at the
first slot `j` of each component `k`. -/
theorem sum_prod_mul_wordOp_flipMatrix {I : Type*} (col : ι → I → ℤ)
    (w : List (Fin (n - 1) × Bool)) (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) :
    ∑ f : Fin n → ι,
      (∏ j : Fin n,
          if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
              ReshetikhinTuraev.Component.mk w j then
            ω (ReshetikhinTuraev.Component.mk w j) (col (f j))
          else 1) *
        wordOp (flipMatrix ι K) w f f =
      ∏ k : ReshetikhinTuraev.Component w, ∑ a : ι, ω k (col a) := by
  rw [sum_mul_wordOp_flipMatrix, Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun g _ => prod_first_slot w fun k => ω k (col (g k))

end QuantumInvariant
