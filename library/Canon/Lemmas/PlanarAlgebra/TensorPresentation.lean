/-
The presentation by tensors: its traces, its Jones idempotents and its basic construction.
-/
import Canon.Lemmas.PlanarAlgebra.TensorOperations
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Canon.Lemmas.PlanarAlgebra.RightTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The presentation by tensors

The matrices on the colourings of `k` points, presented by the tensor evaluation of tangles with
matrices as labels, form a presentation of a filtered algebra
(`PlanarAlgebraB.Presentation.ofTensor`).  Its loop parameter is the number of colours and its
right trace is the matrix trace.  The tangle of Temperley and Lieb at the last two strings
presents an explicit matrix, and every matrix unit with at least two points is a product
`x * E * y` of that matrix with two matrix units of the level below: the basic construction for
matrices.

The file starts with three facts on algebras of matrices over a field: they are prime, a
diagonal matrix unit has only the two trivial idempotents below it, and its left ideal has the
size of the matrices as its dimension.
-/

namespace PlanarAlgebraB

/-! ### Algebras of matrices -/

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

/-- An algebra of matrices over a field is prime: two non-zero matrices `x` and `y` have
`x * a * y ≠ 0` for some matrix `a`. With `x = y` it is semiprime. -/
theorem exists_mul_mul_ne_zero_matrix (x y : Matrix n n F) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a, x * a * y ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra h
    exact hx (Matrix.ext fun i j => by_contra fun hij => h ⟨i, j, hij⟩)
  obtain ⟨k, l, hkl⟩ : ∃ k l, y k l ≠ 0 := by
    by_contra h
    exact hy (Matrix.ext fun k l => by_contra fun hkl => h ⟨k, l, hkl⟩)
  refine ⟨Matrix.single j k 1, fun h => ?_⟩
  have e := congrFun (congrFun h i) l
  rw [Matrix.mul_apply, Finset.sum_eq_single k, Matrix.mul_single_apply_same, mul_one,
    Matrix.zero_apply] at e
  · exact mul_ne_zero hij hkl e
  · intro s _ hs
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hs, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- A diagonal matrix unit is an idempotent that is not zero. -/
theorem isIdempotentElem_single_and_ne_zero (a : n) :
    IsIdempotentElem (Matrix.single a a (1 : F)) ∧ Matrix.single a a (1 : F) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · show Matrix.single a a (1 : F) * Matrix.single a a 1 = _
    rw [Matrix.single_mul_single_same, mul_one]
  · have h' := congrFun (congrFun h a) a
    rw [Matrix.single_apply_same] at h'
    exact one_ne_zero h'

/-- Below a diagonal matrix unit there are only two idempotents: an idempotent matrix that the
matrix unit fixes on both sides is zero or the matrix unit. -/
theorem eq_zero_or_eq_single_of_isIdempotentElem (a : n) {q : Matrix n n F}
    (hq : IsIdempotentElem q) (h1 : Matrix.single a a (1 : F) * q = q)
    (h2 : q * Matrix.single a a (1 : F) = q) : q = 0 ∨ q = Matrix.single a a (1 : F) := by
  have hq' : q = Matrix.single a a (q a a) := by
    have e : Matrix.single a a (1 : F) * q * Matrix.single a a 1 = q := by rw [h1, h2]
    rw [Matrix.single_mul_mul_single, one_mul, mul_one] at e
    exact e.symm
  have hc : IsIdempotentElem (q a a) := by
    have e := hq.eq
    rw [hq', Matrix.single_mul_single_same] at e
    have e' := congrFun (congrFun e a) a
    rwa [Matrix.single_apply_same, Matrix.single_apply_same] at e'
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hc with h | h
  · exact Or.inl (by rw [hq', h, Matrix.single_zero])
  · exact Or.inr (by rw [hq', h])

/-- The left ideal of a diagonal matrix unit, the matrices with one non-zero column, has the
size of the matrices as its dimension. -/
theorem finrank_range_mulRight_single (a : n) :
    Module.finrank F (LinearMap.range (LinearMap.mulRight F (Matrix.single a a (1 : F)))) =
      Fintype.card n := by
  let j : (n → F) →ₗ[F] Matrix n n F :=
    { toFun := fun v => Matrix.of fun r s => if s = a then v r else 0
      map_add' := fun v w => by
        ext r s
        simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
        split_ifs
        · rfl
        · rw [add_zero]
      map_smul' := fun c v => by
        ext r s
        simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_ite,
          smul_zero] }
  have hj : Function.Injective j := by
    intro v w hvw
    funext r
    have e := congrFun (congrFun hvw r) a
    have e' : (if a = a then v r else 0) = if a = a then w r else 0 := e
    rwa [if_pos rfl, if_pos rfl] at e'
  have hr : LinearMap.range (LinearMap.mulRight F (Matrix.single a a (1 : F))) =
      LinearMap.range j := by
    ext M
    constructor
    · rintro ⟨X, rfl⟩
      refine ⟨fun r => X r a, ?_⟩
      ext r s
      show (if s = a then X r a else 0) = (X * Matrix.single a a 1 : Matrix n n F) r s
      by_cases hs : s = a
      · subst hs
        rw [if_pos rfl, Matrix.mul_single_apply_same, mul_one]
      · rw [if_neg hs, Matrix.mul_single_apply_of_ne _ _ _ _ _ hs]
    · rintro ⟨v, rfl⟩
      refine ⟨j v, ?_⟩
      ext r s
      show (j v * Matrix.single a a 1 : Matrix n n F) r s = if s = a then v r else 0
      by_cases hs : s = a
      · subst hs
        rw [if_pos rfl, Matrix.mul_single_apply_same, mul_one]
        exact if_pos rfl
      · rw [if_neg hs, Matrix.mul_single_apply_of_ne _ _ _ _ _ hs]
  rw [hr, LinearMap.finrank_range_of_inj hj, Module.finrank_fintype_fun_eq_card]

end Matrices

/-! ### The presentation by tensors -/

section Tensor

open WordCalc

variable (K : Type*) [CommRing K] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The presentation by tensors on the colours `I`: the matrices on the colourings of `k`
points, with themselves as labels, presented by the tensor evaluation of tangles. -/
noncomputable def Presentation.ofTensor :
    Presentation K (fun k => Matrix (Fin k → I) (Fin k → I) K)
      (fun k => Matrix (Fin k → I) (Fin k → I) K) (inclMat K I) where
  toFun := Tensor.toFun fun _ x => x
  surjective := Tensor.toFun_surjective _ fun _ => Function.surjective_id
  incl_injective := inclMat_injective
  map_addStrand := Tensor.toFun_addStrand _
  annular := fun _ _ A x h => Tensor.toFun_annular _ A x h

/-- The presenting maps of the presentation by tensors are the tensor evaluation. -/
theorem Presentation.ofTensor_toFun_of {k : ℕ}
    (T : TangleB (fun k => Matrix (Fin k → I) (Fin k → I) K) false k k) :
    (Presentation.ofTensor K I).toFun k (MonoidAlgebra.of K _ T) =
      Tensor.eval (fun _ x => x) T :=
  Tensor.toFun_of _ k T

/-- The partition function of the presentation by tensors on the networks with unshaded outer
region is the tensor evaluation. -/
theorem Presentation.ofTensor_partitionFunction_false
    (x : MonoidAlgebra K (TangleB (fun k => Matrix (Fin k → I) (Fin k → I) K) false 0 0)) :
    (Presentation.ofTensor K I).partitionFunction false x = Tensor.Z (fun _ x => x) false x := by
  refine Presentation.partitionFunction_false_eq _ ?_ x _ (Tensor.toFun_zero _ x)
  intro c d h
  have h' := congrFun (congrFun h default) default
  rwa [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply, if_pos rfl, if_pos rfl]
    at h'

/-- The loop parameter of the presentation by tensors is the number of colours. -/
theorem Presentation.ofTensor_loopParameter_false :
    (Presentation.ofTensor K I).loopParameter false = Fintype.card I := by
  unfold Presentation.loopParameter
  rw [Presentation.ofTensor_partitionFunction_false, Tensor.Z_of, Tensor.eval_closeRight_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- The right trace of the presentation by tensors is the matrix trace. -/
theorem Presentation.ofTensor_rightTrace (k : ℕ) (x : Matrix (Fin k → I) (Fin k → I) K) :
    (Presentation.ofTensor K I).rightTrace k x = Matrix.trace x := by
  have e := Presentation.rightTrace_toFun_of (Presentation.ofTensor K I) k (TangleB.box x)
  rw [Presentation.ofTensor_toFun_of, Tensor.eval_box,
    Presentation.ofTensor_partitionFunction_false, Tensor.Z_of, Tensor.eval_closure,
    Tensor.eval_box] at e
  exact e

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- Two words that end with two letters agree exactly when their beginnings and their last two
letters agree. -/
theorem ofFn_append_pair_eq_iff {k : ℕ} (γ γ' : Fin k → I) (e e' a a' : I) :
    List.ofFn γ' ++ [e, e'] ++ [] = List.ofFn γ ++ [a] ++ [a'] ↔ γ' = γ ∧ e = a ∧ e' = a' := by
  constructor
  · intro h
    have h' : List.ofFn γ' ++ [e, e'] = List.ofFn γ ++ [a, a'] := by simpa using h
    obtain ⟨h1, h2⟩ := List.append_inj h' (by simp)
    refine ⟨List.ofFn_injective h1, ?_⟩
    simpa using h2
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- The tangle of Temperley and Lieb at the last two strings presents the matrix whose entry at
two colourings is one when they agree on the first `k` points and each of them has the same
colour on its last two points, and zero otherwise. -/
theorem Presentation.ofTensor_toFun_jonesE_apply (k : ℕ) (γ γ' : Fin k → I) (a a' b b' : I) :
    (Presentation.ofTensor K I).toFun (k + 2)
        (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1)))
        (Fin.snoc (Fin.snoc γ a) a') (Fin.snoc (Fin.snoc γ' b) b') =
      if γ = γ' ∧ a = a' ∧ b = b' then 1 else 0 := by
  have hv : Valid (L := fun k => Matrix (Fin k → I) (Fin k → I) K) false (k + 2)
      [Slice.cup k, Slice.cap k] (k + 2) := valid_cup_cap false (Nat.le_refl _)
  have h := wordOp_cup_cap_wd (K := K) (L := fun k => Matrix (Fin k → I) (Fin k → I) K)
    (fun _ x => x) (List.length_ofFn (f := γ')) b b' []
  have h' : wordOp (K := K) (L := fun k => Matrix (Fin k → I) (Fin k → I) K) (fun _ x => x)
      [Slice.cup k, Slice.cap k] (wd (List.ofFn γ' ++ [b, b'] ++ [])) =
      if b = b' then ∑ e : I, wd (List.ofFn γ' ++ [e, e] ++ []) else 0 := h
  have e : List.ofFn γ' ++ [b] ++ [b'] = List.ofFn γ' ++ [b, b'] ++ [] := by simp
  rw [Presentation.ofTensor_toFun_of, TangleB.jonesE_succ (Nat.le_refl _) hv,
    Tensor.eval_ofWord, toMat_apply, ofFn_snoc, ofFn_snoc, ofFn_snoc, ofFn_snoc, e, h']
  by_cases hb : b = b'
  · rw [if_pos hb, cf_sum]
    simp only [cf_wd, ofFn_append_pair_eq_iff]
    by_cases hγ : γ = γ' ∧ a = a'
    · rw [if_pos ⟨hγ.1, hγ.2, hb⟩, Finset.sum_eq_single a]
      · exact if_pos ⟨hγ.1.symm, rfl, hγ.2⟩
      · intro c _ hc
        exact if_neg fun h0 => hc h0.2.1
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    · rw [if_neg fun h0 => hγ ⟨h0.1, h0.2.1⟩]
      exact Finset.sum_eq_zero fun c _ => if_neg fun h0 => hγ ⟨h0.1.symm, h0.2.1.symm.trans h0.2.2⟩
  · rw [if_neg hb, cf_zero, if_neg fun h0 => hb h0.2.2]

omit [Nonempty I] in
/-- The inclusion of the matrices on the colourings of `k` points sends a matrix unit to the sum
of the matrix units with one more point, of any colour. -/
theorem inclMat_single (k : ℕ) (μ ν : Fin k → I) :
    inclMat K I k (Matrix.single μ ν 1) =
      ∑ c : I, Matrix.single (Fin.snoc μ c : Fin (k + 1) → I) (Fin.snoc ν c) (1 : K) := by
  ext α β
  obtain ⟨α₀, a, rfl⟩ : ∃ (α₀ : Fin k → I) (a : I), α = Fin.snoc α₀ a :=
    ⟨Fin.init α, α (Fin.last k), (Fin.snoc_init_self α).symm⟩
  obtain ⟨β₀, b, rfl⟩ : ∃ (β₀ : Fin k → I) (b : I), β = Fin.snoc β₀ b :=
    ⟨Fin.init β, β (Fin.last k), (Fin.snoc_init_self β).symm⟩
  rw [inclMat_apply, addStrandMat_snoc, Matrix.sum_apply]
  simp only [Matrix.single_apply, Fin.snoc_inj]
  rw [Finset.sum_eq_single a (fun c _ hc => if_neg fun h => hc h.1.2)
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    exact if_congr ⟨fun h => ⟨⟨h.1, rfl⟩, h.2, rfl⟩, fun h => ⟨h.1.1, h.2.1⟩⟩ rfl rfl
  · rw [if_neg hab, if_neg fun h => hab h.2.2]

omit [Nonempty I] in
/-- Between the images of two matrix units, a matrix on one more point is cut down to the matrix
units whose entries are its entries at the colourings that the two matrix units prescribe. -/
theorem inclMat_single_mul_mul_inclMat_single (k : ℕ)
    (M : Matrix (Fin (k + 1) → I) (Fin (k + 1) → I) K) (μ ν μ' ν' : Fin k → I) :
    inclMat K I k (Matrix.single μ ν 1) * M * inclMat K I k (Matrix.single μ' ν' 1) =
      ∑ c : I, ∑ d : I, Matrix.single (Fin.snoc μ c : Fin (k + 1) → I) (Fin.snoc ν' d)
        (M (Fin.snoc ν c) (Fin.snoc μ' d)) := by
  rw [inclMat_single, inclMat_single, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.single_mul_mul_single, one_mul, mul_one]

/-- **The basic construction for matrices.** Every matrix unit on at least two points is a
product `x * E * y`, with `E` the matrix that the tangle of Temperley and Lieb at the last two
strings presents and `x` and `y` matrix units of the level below. -/
theorem Presentation.ofTensor_single_eq_incl_mul_jonesE_mul_incl (k : ℕ)
    (α β : Fin (k + 2) → I) :
    Matrix.single α β (1 : K) =
      inclMat K I (k + 1) (Matrix.single (Fin.init α)
          (Fin.snoc (Fin.init (Fin.init α)) (α (Fin.last (k + 1)))) 1) *
        (Presentation.ofTensor K I).toFun (k + 2)
          (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1))) *
        inclMat K I (k + 1) (Matrix.single
          (Fin.snoc (Fin.init (Fin.init α)) (β (Fin.last (k + 1)))) (Fin.init β) 1) := by
  rw [inclMat_single_mul_mul_inclMat_single]
  simp only [Presentation.ofTensor_toFun_jonesE_apply]
  rw [Finset.sum_eq_single (α (Fin.last (k + 1))), Finset.sum_eq_single (β (Fin.last (k + 1)))]
  · rw [if_pos ⟨trivial, rfl, rfl⟩, Fin.snoc_init_self, Fin.snoc_init_self]
  · intro d _ hd
    rw [if_neg fun h0 => hd h0.2.2.symm, Matrix.single_zero]
  · intro h0
    exact absurd (Finset.mem_univ _) h0
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg fun h0 => hc h0.2.1.symm, Matrix.single_zero]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end Tensor

section TensorField

open WordCalc

variable (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The normalised trace of the presentation by tensors is the matrix trace divided by the
power of the number of colours. -/
theorem Presentation.ofTensor_normalizedTrace (k : ℕ) (x : Matrix (Fin k → I) (Fin k → I) K) :
    (Presentation.ofTensor K I).normalizedTrace k x =
      (Fintype.card I : K)⁻¹ ^ k * Matrix.trace x := by
  unfold Presentation.normalizedTrace
  rw [Presentation.ofTensor_rightTrace, Presentation.ofTensor_loopParameter_false]

end TensorField

end PlanarAlgebraB
