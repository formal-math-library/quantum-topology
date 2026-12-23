/-
The invariant form of a Cartan datum of finite type: lattice lemmas.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The invariant form of a Cartan datum of finite type

Elementary facts on the root lattice `I → ℤ` of a Cartan datum `C`, on its map
`CartanDatum.toWeight` to the weight lattice, on the invariant form `CartanDatum.form` and on the
square length `CartanDatum.rootNorm`.

## Main results

* `CartanDatum.form_toWeight_comm`: the form is symmetric on the root lattice.
* `CartanDatum.defect`: for a weight `x` and an element `ν` of the root lattice, the number
  `2 (ν, x) - (ν, ν)`, which is `(x, x) - (x - ν, x - ν)`.  It does not change when the weight
  `x - ν` is moved by a simple reflection (`CartanDatum.defect_reflect`), and it is nonnegative
  when `x`, `ν` and `x - ν` are dominant (`CartanDatum.defect_nonneg_of_dominant`).
* `CartanDatum.IsFiniteType.toWeight_injective`: for a datum of finite type the root lattice
  embeds in the weight lattice.
* `CartanDatum.IsFiniteType.form_toWeight_sq_le`: the Cauchy–Schwarz inequality.
* `CartanDatum.IsFiniteType.finite_setOf_rootNorm_le`: for a datum of finite type, only finitely
  many `β` satisfy `(β, β) ≤ 2 (β, x) + c`.
* `CartanDatum.IsFiniteType.finite_of_reflection_stable`: a set of nonnegative combinations of
  simple roots below a dominant weight `x`, stable under the simple reflections of the weights
  `x - ν`, is finite and all its elements have nonnegative defect.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-! ### The map from the root lattice to the weight lattice -/

/-- The coordinates of the weight of `β`: the `i`-th one is `∑ j, β j * a i j`. -/
theorem toWeight_apply (β : I → ℤ) (i : I) : C.toWeight β i = ∑ j, β j * C.cartan i j := by
  simp [toWeight, simpleRoot, Finset.sum_apply]

/-- The weight of the zero element of the root lattice is zero. -/
theorem toWeight_zero : C.toWeight 0 = 0 := by
  funext i
  simp [toWeight_apply]

/-- The map from the root lattice to the weight lattice is additive. -/
theorem toWeight_add (β γ : I → ℤ) : C.toWeight (β + γ) = C.toWeight β + C.toWeight γ := by
  funext i
  simp [toWeight_apply, add_mul, Finset.sum_add_distrib]

/-- The map from the root lattice to the weight lattice commutes with negation. -/
theorem toWeight_neg (β : I → ℤ) : C.toWeight (-β) = -C.toWeight β := by
  funext i
  simp [toWeight_apply]

/-- The map from the root lattice to the weight lattice commutes with subtraction. -/
theorem toWeight_sub (β γ : I → ℤ) : C.toWeight (β - γ) = C.toWeight β - C.toWeight γ := by
  rw [sub_eq_add_neg, toWeight_add, toWeight_neg, sub_eq_add_neg]

/-- The map from the root lattice to the weight lattice commutes with integer multiples. -/
theorem toWeight_smul (m : ℤ) (β : I → ℤ) : C.toWeight (m • β) = m • C.toWeight β := by
  funext i
  simp [toWeight_apply, Finset.mul_sum, mul_assoc]

/-- The weight of the `i`-th basis vector of the root lattice is the `i`-th simple root. -/
theorem toWeight_single [DecidableEq I] (i : I) : C.toWeight (Pi.single i 1) = C.simpleRoot i := by
  funext j
  simp [toWeight_apply, simpleRoot, Pi.single_apply]

/-! ### The invariant form -/

/-- The form vanishes when its root lattice argument is zero. -/
theorem form_zero_left (x : I → ℤ) : C.form 0 x = 0 := by
  simp [form]

/-- The form vanishes when its weight argument is zero. -/
theorem form_zero_right (β : I → ℤ) : C.form β 0 = 0 := by
  simp [form]

/-- The form is additive in its root lattice argument. -/
theorem form_add_left (β γ x : I → ℤ) : C.form (β + γ) x = C.form β x + C.form γ x := by
  simp [form, add_mul, Finset.sum_add_distrib]

/-- The form is additive in its weight argument. -/
theorem form_add_right (β x y : I → ℤ) : C.form β (x + y) = C.form β x + C.form β y := by
  simp [form, mul_add, Finset.sum_add_distrib]

/-- The form commutes with negation of its root lattice argument. -/
theorem form_neg_left (β x : I → ℤ) : C.form (-β) x = -C.form β x := by
  simp [form]

/-- The form commutes with negation of its weight argument. -/
theorem form_neg_right (β x : I → ℤ) : C.form β (-x) = -C.form β x := by
  simp [form]

/-- The form commutes with subtraction in its root lattice argument. -/
theorem form_sub_left (β γ x : I → ℤ) : C.form (β - γ) x = C.form β x - C.form γ x := by
  rw [sub_eq_add_neg, form_add_left, form_neg_left, sub_eq_add_neg]

/-- The form commutes with subtraction in its weight argument. -/
theorem form_sub_right (β x y : I → ℤ) : C.form β (x - y) = C.form β x - C.form β y := by
  rw [sub_eq_add_neg, form_add_right, form_neg_right, sub_eq_add_neg]

/-- The form commutes with integer multiples of its root lattice argument. -/
theorem form_smul_left (m : ℤ) (β x : I → ℤ) : C.form (m • β) x = m * C.form β x := by
  simp [form, Finset.mul_sum, mul_assoc]

/-- The form commutes with integer multiples of its weight argument. -/
theorem form_smul_right (m : ℤ) (β x : I → ℤ) : C.form β (m • x) = m * C.form β x := by
  simp only [form, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The form of the `i`-th basis vector of the root lattice with a weight `x` is `d i * x i`. -/
theorem form_single_left [DecidableEq I] (i : I) (x : I → ℤ) :
    C.form (Pi.single i 1) x = C.d i * x i := by
  simp [form, Pi.single_apply]

/-- The form is symmetric on the root lattice: `(β, γ) = (γ, β)`, where the second argument is
read as a weight. -/
theorem form_toWeight_comm (β γ : I → ℤ) :
    C.form β (C.toWeight γ) = C.form γ (C.toWeight β) := by
  simp only [form, toWeight_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h := C.symm i j
  calc β i * (C.d i * (γ j * C.cartan i j)) = β i * γ j * (C.d i * C.cartan i j) := by ring
    _ = β i * γ j * (C.d j * C.cartan j i) := by rw [h]
    _ = γ j * (C.d j * (β i * C.cartan j i)) := by ring

/-- The form of a nonnegative combination of simple roots with a dominant weight is
nonnegative. -/
theorem form_nonneg {β x : I → ℤ} (hβ : 0 ≤ β) (hx : 0 ≤ x) : 0 ≤ C.form β x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hβ i) (mul_nonneg (Int.natCast_nonneg _) (hx i))

/-- The form of a nonzero nonnegative combination of simple roots with a strictly dominant
weight is positive. -/
theorem form_pos {β x : I → ℤ} (hβ : 0 ≤ β) (hβ0 : β ≠ 0) (hx : ∀ i, 0 < x i) :
    0 < C.form β x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ0
  have hd : ∀ j, (0 : ℤ) < C.d j := fun j => by exact_mod_cast C.d_pos j
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hβ j) (mul_pos (hd j) (hx j)).le)
    ⟨i, Finset.mem_univ i, mul_pos ?_ (mul_pos (hd i) (hx i))⟩
  exact lt_of_le_of_ne (hβ i) (Ne.symm hi)

/-! ### The square length -/

/-- The square length of zero is zero. -/
theorem rootNorm_zero : C.rootNorm 0 = 0 := by
  simp [rootNorm, form_zero_left]

/-- The square length is even: `(-β, -β) = (β, β)`. -/
theorem rootNorm_neg (β : I → ℤ) : C.rootNorm (-β) = C.rootNorm β := by
  simp [rootNorm, toWeight_neg, form_neg_left, form_neg_right]

/-- The square length of a sum: `(β + γ, β + γ) = (β, β) + 2 (β, γ) + (γ, γ)`. -/
theorem rootNorm_add (β γ : I → ℤ) :
    C.rootNorm (β + γ) = C.rootNorm β + 2 * C.form β (C.toWeight γ) + C.rootNorm γ := by
  simp only [rootNorm, toWeight_add, form_add_left, form_add_right]
  rw [C.form_toWeight_comm γ β]
  ring

/-- The square length of an integer multiple: `(m β, m β) = m ^ 2 (β, β)`. -/
theorem rootNorm_smul (m : ℤ) (β : I → ℤ) : C.rootNorm (m • β) = m ^ 2 * C.rootNorm β := by
  simp only [rootNorm, toWeight_smul, form_smul_left, form_smul_right]
  ring

/-- The square length of a difference: `(β - γ, β - γ) = (β, β) - 2 (β, γ) + (γ, γ)`. -/
theorem rootNorm_sub (β γ : I → ℤ) :
    C.rootNorm (β - γ) = C.rootNorm β - 2 * C.form β (C.toWeight γ) + C.rootNorm γ := by
  rw [sub_eq_add_neg, rootNorm_add, rootNorm_neg, toWeight_neg, form_neg_right]
  ring

/-- The square length of the `i`-th simple root is `2 * d i`. -/
theorem rootNorm_single [DecidableEq I] (i : I) : C.rootNorm (Pi.single i 1) = 2 * C.d i := by
  rw [rootNorm, form_single_left, toWeight_single, simpleRoot, C.cartan_diag]
  ring

/-! ### The defect of a weight below a given one -/

/-- The defect `2 (ν, x) - (ν, ν)` of an element `ν` of the root lattice against a weight `x`.
In terms of the weight `x - ν` it is the difference `(x, x) - (x - ν, x - ν)` of square
lengths. -/
def defect (x ν : I → ℤ) : ℤ := 2 * C.form ν x - C.rootNorm ν

/-- The defect of the zero element of the root lattice is zero. -/
theorem defect_zero (x : I → ℤ) : C.defect x 0 = 0 := by
  simp [defect, form_zero_left, rootNorm_zero]

/-- The defect of a sum: passing from `x` to `x - (ν + ν')` in two steps, through `x - ν`, adds
the two defects. -/
theorem defect_add (x ν ν' : I → ℤ) :
    C.defect x (ν + ν') = C.defect x ν + C.defect (x - C.toWeight ν) ν' := by
  simp only [defect, form_add_left, rootNorm_add, form_sub_right]
  rw [C.form_toWeight_comm ν' ν]
  ring

/-- The defect is unchanged when the weight `x - ν` is replaced by its image under the `i`-th
simple reflection, that is, when the multiple `(x - ν) i` of the `i`-th simple root is added
to `ν`. -/
theorem defect_reflect [DecidableEq I] (x ν : I → ℤ) (i : I) :
    C.defect x (ν + (x i - C.toWeight ν i) • Pi.single i 1) = C.defect x ν := by
  rw [defect_add]
  simp only [defect, form_smul_left, rootNorm_smul, form_single_left, rootNorm_single,
    Pi.sub_apply]
  ring

/-- If `x` is a dominant weight, `ν` a nonnegative combination of simple roots and `x - ν` is
again dominant, then the defect of `ν` against `x` is nonnegative: it is the sum
`(ν, x) + (ν, x - ν)` of two nonnegative numbers. -/
theorem defect_nonneg_of_dominant {x ν : I → ℤ} (hx : ∀ i, 0 ≤ x i) (hν : 0 ≤ ν)
    (h : ∀ i, 0 ≤ x i - C.toWeight ν i) : 0 ≤ C.defect x ν := by
  have h1 : C.defect x ν = C.form ν x + C.form ν (x - C.toWeight ν) := by
    rw [defect, rootNorm, form_sub_right]
    ring
  rw [h1]
  exact add_nonneg (C.form_nonneg hν hx) (C.form_nonneg hν h)

/-- The `i`-th simple reflection of the weight `x - ν` is `x - ν'`, where `ν'` is `ν` plus the
multiple `(x - ν) i` of the `i`-th simple root. -/
theorem simpleReflection_sub_toWeight [DecidableEq I] (x ν : I → ℤ) (i : I) :
    C.simpleReflection i (x - C.toWeight ν) =
      x - C.toWeight (ν + (x i - C.toWeight ν i) • Pi.single i 1) := by
  rw [simpleReflection, toWeight_add, toWeight_smul, toWeight_single, Pi.sub_apply]
  abel

/-- A nonnegative combination `ν` of simple roots below a strictly dominant weight `x`, with
`x - ν` again strictly dominant, has defect zero only when `ν = 0`. -/
theorem eq_zero_of_defect_eq_zero {x ν : I → ℤ}
    (hx : ∀ i, 0 < x i) (hν : 0 ≤ ν) (h : ∀ i, 0 < x i - C.toWeight ν i)
    (hd : C.defect x ν = 0) : ν = 0 := by
  by_contra hν0
  have h1 : C.defect x ν = C.form ν x + C.form ν (x - C.toWeight ν) := by
    rw [defect, rootNorm, form_sub_right]
    ring
  have h2 := C.form_pos hν hν0 hx
  have h3 := C.form_pos hν hν0 (x := x - C.toWeight ν) h
  omega

variable {C}

/-! ### Cartan data of finite type -/

/-- For a datum of finite type the square length is nonnegative. -/
theorem IsFiniteType.rootNorm_nonneg (hC : C.IsFiniteType) (β : I → ℤ) : 0 ≤ C.rootNorm β := by
  by_cases hβ : β = 0
  · rw [hβ, rootNorm_zero]
  · exact (hC β hβ).le

/-- For a datum of finite type an element of the root lattice of square length zero is zero. -/
theorem IsFiniteType.eq_zero_of_rootNorm_eq_zero (hC : C.IsFiniteType) {β : I → ℤ}
    (h : C.rootNorm β = 0) : β = 0 := by
  by_contra hβ
  exact (hC β hβ).ne' h

/-- For a datum of finite type the map from the root lattice to the weight lattice is
injective. -/
theorem IsFiniteType.toWeight_injective (hC : C.IsFiniteType) :
    Function.Injective C.toWeight := by
  intro β γ h
  have h0 : C.toWeight (β - γ) = 0 := by rw [toWeight_sub, h, sub_self]
  have h1 : C.rootNorm (β - γ) = 0 := by rw [rootNorm, h0, form_zero_right]
  exact sub_eq_zero.mp (hC.eq_zero_of_rootNorm_eq_zero h1)

/-- The Cauchy–Schwarz inequality for the invariant form of a datum of finite type:
`(β, γ) ^ 2 ≤ (β, β) (γ, γ)`. -/
theorem IsFiniteType.form_toWeight_sq_le (hC : C.IsFiniteType) (β γ : I → ℤ) :
    C.form β (C.toWeight γ) ^ 2 ≤ C.rootNorm β * C.rootNorm γ := by
  by_cases hβ : β = 0
  · simp [hβ, form_zero_left, rootNorm_zero]
  have ha : 0 < C.rootNorm β := hC β hβ
  have h0 := hC.rootNorm_nonneg (C.rootNorm β • γ - C.form β (C.toWeight γ) • β)
  rw [rootNorm_sub, rootNorm_smul, rootNorm_smul, toWeight_smul, form_smul_left, form_smul_right,
    C.form_toWeight_comm γ β] at h0
  have h1 : 0 ≤ C.rootNorm β * (C.rootNorm β * C.rootNorm γ - C.form β (C.toWeight γ) ^ 2) := by
    refine h0.trans (le_of_eq ?_)
    simp only [rootNorm]
    ring
  have h2 := nonneg_of_mul_nonneg_right h1 ha
  exact sub_nonneg.mp h2

/-- For a datum of finite type the symmetrised Cartan matrix is invertible over the rationals:
there is a nonzero integer `N` such that every integral linear form `β ↦ ∑ j, β j * w j` on the
root lattice, multiplied by `N`, is the form with an element of the root lattice. -/
theorem IsFiniteType.exists_form_toWeight_eq (hC : C.IsFiniteType) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ w : I → ℤ, ∃ v : I → ℤ, ∀ β : I → ℤ,
      C.form β (C.toWeight v) = N * ∑ j, β j * w j := by
  classical
  have hM : ∀ (v : I → ℤ) (i : I), (Matrix.of C.pairing).mulVec v i = C.d i * C.toWeight v i := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, pairing, toWeight_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hdet : (Matrix.of C.pairing).det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine hv (hC.eq_zero_of_rootNorm_eq_zero ?_)
    have h0 : C.toWeight v = 0 := by
      funext i
      have h1 := congrFun hMv i
      rw [hM, Pi.zero_apply] at h1
      have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
      exact (mul_eq_zero.mp h1).resolve_left hd
    rw [rootNorm, h0, form_zero_right]
  refine ⟨_, hdet, fun w => ⟨(Matrix.of C.pairing).adjugate.mulVec w, fun β => ?_⟩⟩
  have h1 : ∀ i, (C.d i : ℤ) * C.toWeight ((Matrix.of C.pairing).adjugate.mulVec w) i =
      (Matrix.of C.pairing).det * w i := by
    intro i
    rw [← hM, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  simp only [form, h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- For a datum of finite type there are only finitely many elements of the root lattice of
square length at most a given bound. -/
theorem IsFiniteType.finite_setOf_rootNorm_le_const (hC : C.IsFiniteType) (R : ℤ) :
    {β : I → ℤ | C.rootNorm β ≤ R}.Finite := by
  classical
  obtain ⟨N, hN, hv⟩ := hC.exists_form_toWeight_eq
  choose u hu using fun i : I => hv (Pi.single i 1)
  have hu' : ∀ (i : I) (β : I → ℤ), C.form β (C.toWeight (u i)) = N * β i := by
    intro i β
    rw [hu]
    simp [Pi.single_apply]
  obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ i, C.rootNorm (u i) ≤ K :=
    ⟨∑ j, C.rootNorm (u j), fun i => Finset.single_le_sum (f := fun j => C.rootNorm (u j))
      (fun j _ => hC.rootNorm_nonneg (u j)) (Finset.mem_univ i)⟩
  refine (Set.finite_Icc (fun _ : I => -(R * K)) (fun _ : I => R * K)).subset fun β hβ => ?_
  have hβ' : C.rootNorm β ≤ R := hβ
  have key : ∀ i, β i ^ 2 ≤ R * K := by
    intro i
    have h1 := hC.form_toWeight_sq_le β (u i)
    rw [hu'] at h1
    have h2 : C.rootNorm β * C.rootNorm (u i) ≤ R * K :=
      mul_le_mul hβ' (hK i) (hC.rootNorm_nonneg _) ((hC.rootNorm_nonneg β).trans hβ')
    have h3 : 1 ≤ N ^ 2 := by
      have := sq_nonneg N
      have h4 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
      omega
    nlinarith [sq_nonneg (β i)]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · change -(R * K) ≤ β i
    nlinarith [key i, sq_nonneg (β i + 1)]
  · change β i ≤ R * K
    nlinarith [key i, sq_nonneg (β i - 1)]

/-- For a datum of finite type, a weight `x` and an integer `c`, only finitely many elements `β`
of the root lattice satisfy `(β, β) ≤ 2 (β, x) + c`. -/
theorem IsFiniteType.finite_setOf_rootNorm_le (hC : C.IsFiniteType) (x : I → ℤ) (c : ℤ) :
    {β : I → ℤ | C.rootNorm β ≤ 2 * C.form β x + c}.Finite := by
  obtain ⟨N, hN, hv⟩ := hC.exists_form_toWeight_eq
  obtain ⟨v, hv⟩ := hv fun j => C.d j * x j
  have hv' : ∀ β : I → ℤ, C.form β (C.toWeight v) = N * C.form β x := hv
  have hinj : Function.Injective fun β : I → ℤ => N • β - v := fun β γ h =>
    smul_right_injective (I → ℤ) hN (sub_left_injective h)
  refine ((hC.finite_setOf_rootNorm_le_const (N ^ 2 * c + C.rootNorm v)).preimage
    hinj.injOn).subset fun β hβ => ?_
  have hβ' : C.rootNorm β ≤ 2 * C.form β x + c := hβ
  change C.rootNorm (N • β - v) ≤ N ^ 2 * c + C.rootNorm v
  rw [rootNorm_sub, rootNorm_smul, form_smul_left, hv']
  nlinarith [sq_nonneg N]

/-- For a datum of finite type only finitely many elements of the root lattice have a given
defect against a given weight. -/
theorem IsFiniteType.finite_setOf_defect_eq (hC : C.IsFiniteType) (x : I → ℤ) (c : ℤ) :
    {β : I → ℤ | C.defect x β = c}.Finite := by
  refine (hC.finite_setOf_rootNorm_le x (-c)).subset fun β hβ => ?_
  have hβ' : 2 * C.form β x - C.rootNorm β = c := hβ
  change C.rootNorm β ≤ 2 * C.form β x + -c
  omega

/-- Let `C` be of finite type, `x` a dominant weight and `S` a set of nonnegative combinations
of simple roots such that, for `ν` in `S`, every simple reflection of the weight `x - ν` is again
of the form `x - ν'` with `ν'` in `S`.  Then every element of `S` has nonnegative defect against
`x`, and `S` is finite. -/
theorem IsFiniteType.finite_of_reflection_stable [DecidableEq I] (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : ∀ i, 0 ≤ x i) {S : Set (I → ℤ)} (hS0 : ∀ ν ∈ S, 0 ≤ ν)
    (hS : ∀ ν ∈ S, ∀ i, ν + (x i - C.toWeight ν i) • Pi.single i 1 ∈ S) :
    (∀ ν ∈ S, 0 ≤ C.defect x ν) ∧ S.Finite := by
  have key : ∀ n : ℕ, ∀ ν ∈ S, ∑ i, ν i < n → 0 ≤ C.defect x ν := by
    intro n
    induction n with
    | zero =>
      intro ν hν hlt
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hS0 ν hν i
      simp only [Nat.cast_zero] at hlt this
      omega
    | succ n ih =>
      intro ν hν hlt
      by_cases hdom : ∀ i, 0 ≤ x i - C.toWeight ν i
      · exact C.defect_nonneg_of_dominant hx (hS0 ν hν) hdom
      · obtain ⟨i, hi⟩ := not_forall.mp hdom
        rw [← C.defect_reflect x ν i]
        refine ih _ (hS ν hν i) ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true]
        push_cast at hlt
        omega
  have hdef : ∀ ν ∈ S, 0 ≤ C.defect x ν := fun ν hν =>
    key (∑ i, ν i).toNat.succ ν hν (by push_cast; omega)
  refine ⟨hdef, (hC.finite_setOf_rootNorm_le x 0).subset fun ν hν => ?_⟩
  have h := hdef ν hν
  change C.rootNorm ν ≤ 2 * C.form ν x + 0
  rw [defect] at h
  omega

/-- For a datum of finite type, a nonnegative combination `ν` of simple roots below a strictly
dominant weight `x`, with `x - ν` again strictly dominant, has defect zero only when `ν = 0`. -/
theorem IsFiniteType.eq_zero_of_defect_eq_zero (_hC : C.IsFiniteType) {x ν : I → ℤ}
    (hx : ∀ i, 0 < x i) (hν : 0 ≤ ν) (h : ∀ i, 0 < x i - C.toWeight ν i)
    (hd : C.defect x ν = 0) : ν = 0 :=
  C.eq_zero_of_defect_eq_zero hx hν h hd

end CartanDatum

end QuantumGroup
