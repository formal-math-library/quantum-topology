/-
The state sum of a closed braid for the flip twisted by a sign.
-/
import Canon.Lemmas.QuantumInvariant.FlipValue
import Canon.Lemmas.QuantumInvariant.DeframedBraiding
import Canon.Lemmas.ReshetikhinTuraev.LabelledLinking

/-!
# The state sum of the flip twisted by a sign

Let some of the basis vectors be odd.  For the flip `x ⊗ y ↦ y ⊗ x` with the sign `-1` on the
pairs of odd basis vectors in the place of the braiding, a state contributes to the weighted
trace of the state sum exactly when it is constant on the components of the closure, and then
with the sign `(-1) ^ f` for every component that carries an odd vector, where `f` is the
framing of the component: the signed number of its crossings with itself.  Two different
components cross an even number of times.

The signed flip is the flip deframed by the signs (`QuantumInvariant.deframe`), so that the
operator of a braid word for it is the operator for the flip followed by a diagonal matrix of
signs (`QuantumInvariant.wordOp_deframe`); the exponent of the sign of a state that is constant
on the components is the sum of the entries of the linking matrix at the pairs of odd
components (`ReshetikhinTuraev.weightedExponent_eq_sum_linkingMatrix`), which has the parity
of the sum of the framings of the odd components, the linking matrix being symmetric.

## Main results

* `QuantumInvariant.diagonal_mul_flipMatrix_eq_deframe`: the signed flip is a deframed flip.
* `QuantumInvariant.sum_mul_wordOp_diagonal_mul_flipMatrix`: the weighted trace of the operator
  of a braid word for the signed flip, against any weight of the states.
* `QuantumInvariant.sum_prod_mul_wordOp_diagonal_mul_flipMatrix`: the weighted trace of the
  state sum for the signed flip as a product over the components.
-/

namespace QuantumInvariant

open IsLinkValue

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

omit [Fintype ι] in
/-- The flip exchanges the colours of the two factors, for every colouring of the basis. -/
theorem flipMatrix_exchange {W : Type*} (col : ι → W) (p q : ι × ι)
    (h : flipMatrix ι K p q ≠ 0) : col p.1 = col q.2 ∧ col p.2 = col q.1 := by
  rw [flipMatrix_apply] at h
  split_ifs at h with h'
  · exact ⟨congrArg col h'.1, congrArg col h'.2⟩
  · exact absurd rfl h

/-- The flip is invertible. -/
theorem isUnit_det_flipMatrix : IsUnit (flipMatrix ι K).det :=
  Matrix.isUnit_det_of_left_inverse flipMatrix_mul_self

/-- The flip with the sign `-1` on the pairs of odd basis vectors is the flip deframed by the
signs: the scalar `-1` for the odd vectors and `1` for the even ones. -/
theorem diagonal_mul_flipMatrix_eq_deframe (o : ι → Prop) [DecidablePred o] :
    Matrix.diagonal (fun p : ι × ι => if o p.1 ∧ o p.2 then (-1 : K) else 1) * flipMatrix ι K =
      deframe (fun a => decide (o a)) (fun b : Bool => if b then (-1 : Kˣ) else 1)
        (flipMatrix ι K) := by
  rw [deframe, ← twistDiag_mul_comm _ (flipMatrix_exchange _)]
  congr 1
  rw [twistDiag]
  congr 1
  funext p
  by_cases h1 : o p.1 <;> by_cases h2 : o p.2 <;> simp [h1, h2]

/-- The scalar of a braid word for the matrix deframed by the signs is the sign of the signed
number of the crossings between two odd strands. -/
theorem deframeFactor_neg_one (w : List (Fin (n - 1) × Bool)) (P : Fin n → Bool) :
    ((deframeFactor (fun b : Bool => if b then (-1 : Kˣ) else 1) w P : Kˣ) : K) =
      (-1 : K) ^
        Braid.weightedExponent (fun x y => if x = true ∧ y = true then 1 else 0) w P := by
  rw [deframeFactor_eq_prod _ w P Finset.univ fun _ => Finset.mem_univ _, Fintype.prod_bool]
  simp [← inv_zpow]

/-- A power of `-1` with a sum as exponent is the product of the powers. -/
private theorem neg_one_zpow_sum {α : Type*} (s : Finset α) (x : α → ℤ) :
    (-1 : K) ^ (∑ a ∈ s, x a) = ∏ a ∈ s, (-1 : K) ^ x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (neg_ne_zero.2 one_ne_zero), ih]

/-- The sum of the entries of a symmetric matrix of integers at the pairs of indices of a set
has the parity of the sum of the entries on the diagonal at the indices of the set. -/
private theorem neg_one_zpow_sum_sum_of_symm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : κ → κ → ℤ) (hM : ∀ c d, M c d = M d c) (t : κ → Prop) [DecidablePred t] :
    (-1 : K) ^ (∑ c, ∑ d, if t c ∧ t d then M c d else 0) =
      ∏ c, if t c then (-1 : K) ^ M c c else 1 := by
  set h : κ × κ → K := fun p => if t p.1 ∧ t p.2 then (-1 : K) ^ M p.1 p.2 else 1 with hh
  have h1 : (-1 : K) ^ (∑ c, ∑ d, if t c ∧ t d then M c d else 0) = ∏ p : κ × κ, h p := by
    rw [neg_one_zpow_sum, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [neg_one_zpow_sum]
    refine Finset.prod_congr rfl fun d _ => ?_
    simp only [hh]
    split_ifs <;> simp
  have h2 : ∏ p : κ × κ, (if p.1 = p.2 then 1 else h p) = 1 := by
    refine Finset.prod_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
      (fun p _ => Prod.swap_swap p)
    · rintro ⟨c, d⟩ -
      simp only [Prod.swap_prod_mk, hh]
      by_cases hcd : c = d
      · simp [hcd]
      · rw [if_neg hcd, if_neg (Ne.symm hcd), hM d c]
        by_cases ht : t c ∧ t d
        · rw [if_pos ht, if_pos ht.symm, ← mul_zpow]
          simp
        · rw [if_neg ht, if_neg fun h' => ht h'.symm]
          simp
    · rintro ⟨c, d⟩ - hne heq
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      exact hne (by simp [heq.1])
  have h3 : ∏ p : κ × κ, (if p.1 = p.2 then h p else 1) =
      ∏ c, if t c then (-1 : K) ^ M c c else 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp [hh]
  have h4 : ∏ p : κ × κ, h p =
      (∏ p : κ × κ, if p.1 = p.2 then h p else 1) *
        ∏ p : κ × κ, if p.1 = p.2 then 1 else h p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p.1 = p.2
    · rw [if_pos hp, if_pos hp, mul_one]
    · rw [if_neg hp, if_neg hp, one_mul]
  rw [h1, h4, h2, h3, mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- The sign of a state that is constant on the components of the closure of a braid word, for
the matrix deframed by the signs: the product over the components that carry an odd vector of
the signs `(-1) ^ f` of their framings `f`. -/
theorem deframeFactor_neg_one_comp (o : ι → Prop) [DecidablePred o]
    (w : List (Fin (n - 1) × Bool)) (g : ReshetikhinTuraev.Component w → ι) :
    ((deframeFactor (fun b : Bool => if b then (-1 : Kˣ) else 1) w
        ((fun a => decide (o a)) ∘ g ∘ ReshetikhinTuraev.Component.mk w) : Kˣ) : K) =
      ∏ k, if o (g k) then (-1 : K) ^ ReshetikhinTuraev.linkingMatrix w k k else 1 := by
  rw [deframeFactor_neg_one, ← Function.comp_assoc,
    ReshetikhinTuraev.weightedExponent_eq_sum_linkingMatrix true w ((fun a => decide (o a)) ∘ g)]
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact neg_one_zpow_sum_sum_of_symm _ (ReshetikhinTuraev.linkingMatrix_apply_comm w) _

/-- Only the states that are constant on the components of the closure contribute to a
weighted trace of the operator of a braid word for the flip with the sign `-1` on the pairs of
odd basis vectors, and a state `g` that is constant on the components contributes with the
sign `(-1) ^ f` for every component that carries an odd vector, where `f` is the framing of
the component. -/
theorem sum_mul_wordOp_diagonal_mul_flipMatrix (o : ι → Prop) [DecidablePred o]
    (w : List (Fin (n - 1) × Bool)) (F : (Fin n → ι) → K) :
    ∑ f : Fin n → ι, F f *
        wordOp (Matrix.diagonal (fun p : ι × ι => if o p.1 ∧ o p.2 then (-1 : K) else 1) *
          flipMatrix ι K) w f f =
      ∑ g : ReshetikhinTuraev.Component w → ι, F (g ∘ ReshetikhinTuraev.Component.mk w) *
        ∏ k, if o (g k) then (-1 : K) ^ ReshetikhinTuraev.linkingMatrix w k k else 1 := by
  rw [diagonal_mul_flipMatrix_eq_deframe,
    wordOp_deframe _ _ isUnit_det_flipMatrix (flipMatrix_exchange _) w]
  have h : ∀ f : Fin n → ι, F f * (wordOp (flipMatrix ι K) w *
      Matrix.diagonal fun g : Fin n → ι =>
        ((deframeFactor (fun b : Bool => if b then (-1 : Kˣ) else 1) w
          ((fun a => decide (o a)) ∘ g) : Kˣ) : K)) f f =
      F f * ((deframeFactor (fun b : Bool => if b then (-1 : Kˣ) else 1) w
          ((fun a => decide (o a)) ∘ f) : Kˣ) : K) * wordOp (flipMatrix ι K) w f f := by
    intro f
    rw [Matrix.mul_diagonal]
    ring
  rw [Finset.sum_congr rfl fun f _ => h f, sum_mul_wordOp_flipMatrix w fun f => F f *
    ((deframeFactor (fun b : Bool => if b then (-1 : Kˣ) else 1) w
      ((fun a => decide (o a)) ∘ f) : Kˣ) : K)]
  exact Finset.sum_congr rfl fun g _ => by rw [deframeFactor_neg_one_comp]

/-- The weighted trace of the operator of a braid word for the flip with the sign `-1` on the
pairs of odd basis vectors: the product over the components `k` of the closure of the sums of
the weights, the weight of an odd basis vector taken with the sign `(-1) ^ f`, where `f` is the
framing of `k`, its entry on the diagonal of the linking matrix of the word. -/
theorem sum_prod_mul_wordOp_diagonal_mul_flipMatrix {I : Type*} (col : ι → I → ℤ)
    (o : ι → Prop) [DecidablePred o] (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) :
    ∑ f : Fin n → ι,
      (∏ j : Fin n,
          if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
              ReshetikhinTuraev.Component.mk w j then
            ω (ReshetikhinTuraev.Component.mk w j) (col (f j))
          else 1) *
        wordOp (Matrix.diagonal (fun p : ι × ι => if o p.1 ∧ o p.2 then (-1 : K) else 1) *
          flipMatrix ι K) w f f =
      ∏ k : ReshetikhinTuraev.Component w, ∑ a : ι, ω k (col a) *
        (if o a then (-1 : K) ^ ReshetikhinTuraev.linkingMatrix w k k else 1) := by
  rw [sum_mul_wordOp_diagonal_mul_flipMatrix, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.prod_mul_distrib]
  exact congrArg (· * _) (prod_first_slot w fun k => ω k (col (g k)))

end QuantumInvariant
