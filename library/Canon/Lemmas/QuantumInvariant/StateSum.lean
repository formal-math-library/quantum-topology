/-
The state sum of the quantum invariant on words of one and two strands, and letters on three
strands.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.ThreeSlots

/-!
# The state sum on small braid words

General formulas for `QuantumInvariant.IsLinkValue.braidValue`, for any module `ρ`, any matrix
`c` in the place of the braiding and any colours `ω`.

* `QuantumInvariant.braidValue_nil_one`: on the empty word on one strand it is the trace of
  `K_{-2ρ}`, each basis vector weighted by the coefficient of its colour: the quantum dimension.
* `QuantumInvariant.braidValue_two_strands_singleton_true`, `…_singleton_false` and
  `…_true_true`: on the words `σ₀`, `σ₀⁻¹` and `σ₀ σ₀` on two strands it is the trace of `c`,
  `c⁻¹` and `c * c` against `K_{-2ρ} ⊗ K_{-2ρ}`, a component being weighted once;
  `…_singleton_true_projection`: for a projection on `e_a ⊗ e_b` in the place of `c`, the weight
  is that of the colour of `a`, the first slot.
* `QuantumInvariant.siteOp_three_zero`, `siteOp_three_one` and their product: on three strands a
  letter acts on its two slots and is the identity on the third.
* `QuantumInvariant.braidValue_flip_three_strands_true_true`: with the flip in the place of the
  braiding and `K_{-2ρ}` acting by the identity, the closure of `σ₀ σ₁` has the dimension of the
  module.
-/

namespace QuantumInvariant

open QuantumGroup IsLinkValue

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)
  (c : Matrix (ι × ι) (ι × ι) K)

/-- On the empty word on one strand the state sum of the quantum invariant is the trace of
`K_{-2ρ}`, each basis vector being weighted by the coefficient of its colour: the quantum
dimension of the module that colours the component. -/
theorem braidValue_nil_one
    (ω : ReshetikhinTuraev.Component ([] : List (Fin (1 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col c ([] : List (Fin (1 - 1) × Bool)) ω =
      ∑ a, ω (ReshetikhinTuraev.Component.mk [] 0) (col a) *
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a := by
  unfold braidValue
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [wordOp, powOp]

/-- The two slots of the word `σ₀` on two strands lie on one component of its closure. -/
theorem component_mk_two_strands_singleton_true :
    ReshetikhinTuraev.Component.mk ([(0, true)] : List (Fin (2 - 1) × Bool)) 1 =
      ReshetikhinTuraev.Component.mk ([(0, true)] : List (Fin (2 - 1) × Bool)) 0 := by
  decide

/-- The unknot with framing `1`, the closure of the word `σ₀` on two strands, with the colour
`∑ μ, ω μ • V_μ`: the invariant is the trace of `(K_{-2ρ} ⊗ K_{-2ρ}) c` over the tensor square,
each basis vector `a ⊗ b` being weighted once, by `ω (col a)`, since the two slots lie on one
component. -/
theorem braidValue_two_strands_singleton_true
    (ω : ReshetikhinTuraev.Component ([(0, true)] : List (Fin (2 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ∑ a, ∑ b, ω (ReshetikhinTuraev.Component.mk [(0, true)] 0) (col a) *
        ∑ a', ∑ b', ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) b b' *
            c (a', b') (a, b) := by
  rw [braidValue, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_two, Matrix.mul_apply, ← (finTwoArrowEquiv ι).symm.sum_comp,
    Fintype.sum_prod_type]
  rw [if_pos fun i => i.elim0,
    if_neg fun h => h ⟨0, Nat.one_pos⟩ component_mk_two_strands_singleton_true.symm, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [powOp, wordOp, siteOp, Fin.prod_univ_two]

/-- The two slots of the word `σ₀⁻¹` on two strands lie on one component of its closure. -/
theorem component_mk_two_strands_singleton_false :
    ReshetikhinTuraev.Component.mk ([(0, false)] : List (Fin (2 - 1) × Bool)) 1 =
      ReshetikhinTuraev.Component.mk ([(0, false)] : List (Fin (2 - 1) × Bool)) 0 := by
  decide

/-- The unknot with framing `-1`, the closure of the word `σ₀⁻¹` on two strands, with the colour
`∑ μ, ω μ • V_μ`: the invariant is the trace of `(K_{-2ρ} ⊗ K_{-2ρ}) c⁻¹` over the tensor square,
each basis vector `a ⊗ b` being weighted once, by `ω (col a)`. -/
theorem braidValue_two_strands_singleton_false
    (ω : ReshetikhinTuraev.Component ([(0, false)] : List (Fin (2 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) ω =
      ∑ a, ∑ b, ω (ReshetikhinTuraev.Component.mk [(0, false)] 0) (col a) *
        ∑ a', ∑ b', ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) b b' *
            c⁻¹ (a', b') (a, b) := by
  rw [braidValue, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_two, Matrix.mul_apply, ← (finTwoArrowEquiv ι).symm.sum_comp,
    Fintype.sum_prod_type]
  rw [if_pos fun i => i.elim0,
    if_neg fun h => h ⟨0, Nat.one_pos⟩ component_mk_two_strands_singleton_false.symm, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [powOp, wordOp, siteOp, Fin.prod_univ_two]

/-- The two slots of the word `σ₀ σ₀` on two strands lie on different components of its
closure. -/
theorem component_mk_two_strands_true_true_ne :
    ReshetikhinTuraev.Component.mk ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) 0 ≠
      ReshetikhinTuraev.Component.mk ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) 1 := by
  decide

/-- The Hopf link with framings `0`, the closure of the word `σ₀ σ₀` on two strands, with the
colours `∑ μ, ω k μ • V_μ` on its two components `k`: the invariant is the trace of
`(K_{-2ρ} ⊗ K_{-2ρ}) c c` over the tensor square, the basis vector `a ⊗ b` being weighted by
`ω k₀ (col a) * ω k₁ (col b)`. -/
theorem braidValue_two_strands_true_true
    (ω : ReshetikhinTuraev.Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) →
      (I → ℤ) → K) :
    braidValue C s ρ col c ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ∑ a, ∑ b, ω (ReshetikhinTuraev.Component.mk [(0, true), (0, true)] 0) (col a) *
        ω (ReshetikhinTuraev.Component.mk [(0, true), (0, true)] 1) (col b) *
        ∑ a', ∑ b', ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) b b' *
            (c * c) (a', b') (a, b) := by
  rw [braidValue, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_two, Matrix.mul_apply, ← (finTwoArrowEquiv ι).symm.sum_comp,
    Fintype.sum_prod_type]
  rw [if_pos fun i => i.elim0, if_pos fun i => by
    obtain ⟨i, hi⟩ := i
    have h0 : i = 0 := by simpa using hi
    subst h0
    exact component_mk_two_strands_true_true_ne]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hw : wordOp c ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
      ((finTwoArrowEquiv ι).symm (x, y)) ((finTwoArrowEquiv ι).symm (a, b)) =
        (c * c) (x, y) (a, b) := by
    simp only [wordOp, Matrix.one_mul, Matrix.mul_apply]
    rw [← (finTwoArrowEquiv ι).symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [siteOp]
  rw [hw]
  simp [powOp, Fin.prod_univ_two]

/-- For a matrix that does not exchange the colours the slot matters, and the weight is read at
the first slot: with `K_{-2ρ}` acting by the identity and, in the place of the braiding, the
projection on `e_a ⊗ e_b`, the closure of `σ₀` on two strands has the weight of the colour of
`a`, whatever the colour of `b`. -/
theorem braidValue_two_strands_singleton_true_projection
    (hK : ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) = 1) (a b : ι)
    (ω : ReshetikhinTuraev.Component ([(0, true)] : List (Fin (2 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col (Matrix.of fun p q : ι × ι => if p = (a, b) ∧ q = (a, b) then 1 else 0)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ω (ReshetikhinTuraev.Component.mk [(0, true)] 0) (col a) := by
  rw [braidValue_two_strands_singleton_true, hK]
  have key : ∀ (X : Matrix (ι × ι) (ι × ι) K) (x y : ι),
      (∑ x', ∑ y', (1 : Matrix ι ι K) x x' * (1 : Matrix ι ι K) y y' * X (x', y') (x, y)) =
        X (x, y) (x, y) := by
    intro X x y
    simp [Matrix.one_apply]
  simp only [key]
  simp only [Matrix.of_apply, and_self, Prod.mk.injEq]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro y _ hy
    simp [hy]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

end General

section ThreeStrands

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- On three strands the letter `0` acts on the slots `0` and `1` and is the identity on the
slot `2`. -/
theorem siteOp_three_zero (X : Matrix (ι × ι) (ι × ι) K) (f g : Fin 3 → ι) :
    siteOp (n := 3) 0 X f g = if f 2 = g 2 then X (f 0, f 1) (g 0, g 1) else 0 := by
  have h : (∀ j : Fin 3, j.val ≠ (0 : Fin (3 - 1)).val → j.val ≠ (0 : Fin (3 - 1)).val.succ →
      f j = g j) ↔ f 2 = g 2 := by
    constructor
    · intro h
      exact h 2 (by decide) (by decide)
    · intro h j h0 h1
      fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact h
  simp only [siteOp, Matrix.of_apply, h]
  rfl

omit [Fintype ι] in
/-- On three strands the letter `1` acts on the slots `1` and `2` and is the identity on the
slot `0`. -/
theorem siteOp_three_one (X : Matrix (ι × ι) (ι × ι) K) (f g : Fin 3 → ι) :
    siteOp (n := 3) 1 X f g = if f 0 = g 0 then X (f 1, f 2) (g 1, g 2) else 0 := by
  have h : (∀ j : Fin 3, j.val ≠ (1 : Fin (3 - 1)).val → j.val ≠ (1 : Fin (3 - 1)).val.succ →
      f j = g j) ↔ f 0 = g 0 := by
    constructor
    · intro h
      exact h 0 (by decide) (by decide)
    · intro h j h0 h1
      fin_cases j
      · exact h
      · exact absurd rfl h0
      · exact absurd rfl h1
  simp only [siteOp, Matrix.of_apply, h]
  rfl

/-- Two letters on three strands, `0` first and then `1`: the coefficient of
`e_x ⊗ e_y ⊗ e_z` in the image of `e_a ⊗ e_b ⊗ e_d` under `X₀` on the slots `0`, `1` followed
by `X₁` on the slots `1`, `2` is `∑ e, X₁ (y, z) (e, d) * X₀ (x, e) (a, b)`. -/
theorem siteOp_three_one_mul_siteOp_three_zero (X₀ X₁ : Matrix (ι × ι) (ι × ι) K)
    (x y z a b d : ι) :
    (siteOp (n := 3) 1 X₁ * siteOp (n := 3) 0 X₀) ![x, y, z] ![a, b, d] =
      ∑ e, X₁ (y, z) (e, d) * X₀ (x, e) (a, b) := by
  rw [Matrix.mul_apply, sum_fin_three_arrow]
  simp only [siteOp_three_zero, siteOp_three_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [Finset.sum_eq_single x (fun b' _ hb' => by simp [Ne.symm hb']) (by simp)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single d (fun b' _ hb' => by simp [hb']) (by simp)]
  simp

/-- The word `σ₀ σ₁` on three strands: the first letter acts first, on the slots `0` and `1`,
then `σ₁` acts on the slots `1` and `2`. -/
theorem wordOp_three_strands_true_true (c : Matrix (ι × ι) (ι × ι) K) (x y z a b d : ι) :
    wordOp c ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) ![x, y, z] ![a, b, d] =
      ∑ e, c (y, z) (e, d) * c (x, e) (a, b) := by
  simp only [wordOp, Matrix.one_mul, if_true]
  exact siteOp_three_one_mul_siteOp_three_zero c c x y z a b d

end ThreeStrands

section Flip

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ)

/-- The closure of `σ₀ σ₁` on three strands is one unknot.  On a module on which `K_{-2ρ}` acts
by the identity, with the flip `e_a ⊗ e_b ↦ e_b ⊗ e_a` as the braiding, the word permutes the
three factors cyclically; the invariant of the closure coloured by the whole module is the trace
of this permutation, the number of the basis vectors `e_a ⊗ e_a ⊗ e_a`: the dimension of the
module. -/
theorem braidValue_flip_three_strands_true_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (hK : ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) = 1)
    (col : ι → I → ℤ) :
    braidValue C s ρ col (Matrix.of fun p q : ι × ι => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0)
        ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) (fun _ _ => 1) =
      Fintype.card ι := by
  rw [braidValue, sum_fin_three_arrow, hK]
  have h : ∀ a b d : ι,
      (powOp (1 : Matrix ι ι K) *
        wordOp (Matrix.of fun p q : ι × ι => if p.1 = q.2 ∧ p.2 = q.1 then (1 : K) else 0)
          ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool)) :
            Matrix (Fin 3 → ι) (Fin 3 → ι) K) ![a, b, d] ![a, b, d] =
        if a = b then if b = d then 1 else 0 else 0 := by
    intro a b d
    rw [Matrix.mul_apply, sum_fin_three_arrow]
    simp only [wordOp_three_strands_true_true]
    simp only [powOp, Fin.prod_univ_three, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single d (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    by_cases hab : a = b
    · subst hab
      by_cases had : a = d
      · subst had
        simp
      · simp [had]
    · simp [hab]
  simp only [h, ite_self, Finset.prod_const_one, one_mul]
  simp

end Flip

end QuantumInvariant
