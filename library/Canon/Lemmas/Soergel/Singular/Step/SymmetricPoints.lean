import Canon.Lemmas.Soergel.Singular.Step.UpMaps

/-!
# Divided differences at two points as symmetric functions

The divided difference of a polynomial at two points is a polynomial in their sum and product, and
so are the coefficients of a polynomial divided by both linear factors.  So double residues of
them over two roots of one polynomial vanish
(`Soergel.Singular.residue_residue_eq_zero_of_mem`).

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.divided_mem_twoPointSymmetric`,
  `Soergel.Singular.commonValue_divided_divided_mem`.
* `Soergel.Singular.residue_residue_eq_zero_of_mem`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k] {R : Type} [CommRing R]

variable (R) in
/-- The polynomials in the sum and the product of two free points. -/
def twoPointSymmetric : Subalgebra R R[X][X] :=
  (MvPolynomial.aeval (![X + C X, X * C X] : Fin 2 → R[X][X])).range

theorem sum_mem_twoPointSymmetric : X + C X ∈ twoPointSymmetric R :=
  ⟨MvPolynomial.X 0, MvPolynomial.aeval_X _ 0⟩

theorem prod_mem_twoPointSymmetric : X * C X ∈ twoPointSymmetric R :=
  ⟨MvPolynomial.X 1, MvPolynomial.aeval_X _ 1⟩

theorem C_C_mem_twoPointSymmetric (r : R) : C (C r) ∈ twoPointSymmetric R :=
  (twoPointSymmetric R).algebraMap_mem r

/-- The divided difference of a constant vanishes. -/
theorem divided_C (r : R) : divided (C r) = 0 :=
  divided_eq_of_eq (r := C r) (by rw [mul_zero, add_zero, map_C])

/-- The divided difference is additive. -/
theorem divided_add' (f g : R[X]) : divided (f + g) = divided f + divided g := by
  rw [divided, Polynomial.map_add, divided_add]
  rfl

/-- The divided difference of a product with the variable. -/
theorem divided_X_mul (f : R[X]) : divided (X * f) = f.map C + C X * divided f := by
  refine divided_eq_of_eq (r := X * f) ?_
  have h := C_add_mul_divided f
  rw [Polynomial.map_mul, map_X, C_mul]
  linear_combination C X * h

/-- **The divided difference at two points is symmetric**, and so is the value at the second less
the second times the divided difference. -/
theorem divided_mem_twoPointSymmetric (f : R[X]) :
    divided f ∈ twoPointSymmetric R ∧ f.map C - X * divided f ∈ twoPointSymmetric R := by
  induction f using Polynomial.induction_on with
  | C r =>
    rw [divided_C, mul_zero, sub_zero, map_C]
    exact ⟨zero_mem _, C_C_mem_twoPointSymmetric r⟩
  | add f g hf hg =>
    rw [divided_add', Polynomial.map_add, mul_add, add_sub_add_comm]
    exact ⟨add_mem hf.1 hg.1, add_mem hf.2 hg.2⟩
  | monomial n r h =>
    rw [show C r * X ^ (n + 1) = X * (C r * X ^ n) by ring]
    generalize C r * X ^ n = f at h ⊢
    rw [divided_X_mul, Polynomial.map_mul, map_X]
    constructor
    · rw [show f.map C + C X * divided f = (f.map C - X * divided f) + (X + C X) * divided f by
        ring]
      exact add_mem h.2 (mul_mem sum_mem_twoPointSymmetric h.1)
    · rw [show X * f.map C - X * (f.map C + C X * divided f) = -(X * C X * divided f) by ring]
      exact neg_mem (mul_mem prod_mem_twoPointSymmetric h.1)

/-- Division by two linear factors at once. -/
theorem divided_divided_eq (f : R[X]) :
    divided (divided f) = f.map ((C : R[X] →+* R[X][X]).comp C) /ₘ
      ((X - C (C X)) * (X - C X)) := by
  nontriviality R
  have hm : ((X - C (C X : R[X][X])) * (X - C X)).Monic :=
    (monic_X_sub_C _).mul (monic_X_sub_C _)
  refine ((div_modByMonic_unique _ (C (C f) + (X - C (C X)) * C (divided f)) hm ⟨?_, ?_⟩).1).symm
  · have h1 := congrArg (Polynomial.map (C : R[X] →+* R[X][X])) (C_add_mul_divided f)
    rw [Polynomial.map_map, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X,
      map_C, map_C] at h1
    have h2 := C_add_mul_divided (divided f)
    linear_combination h1 + (X - C (C X)) * h2
  · have h1 : (C (C f) + (X - C (C X)) * C (divided f) : R[X][X][X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
        (natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_sub_C])))
    refine degree_le_natDegree.trans_lt ?_
    rw [(monic_X_sub_C (C X : R[X][X])).degree_mul_comm, (monic_X_sub_C (C X : R[X][X])).degree_mul,
      degree_X_sub_C, degree_X_sub_C]
    exact lt_of_le_of_lt (Nat.cast_le.mpr h1) (by norm_num)

/-- The coefficients of a polynomial divided by two linear factors are symmetric in the points. -/
theorem coeff_divided_divided_mem (f : R[X]) (m : ℕ) :
    (divided (divided f)).coeff m ∈ twoPointSymmetric R := by
  refine (mem_coeffsIn R).mp ?_ m
  rw [divided_divided_eq]
  refine divByMonic_mem_coeffsIn R ((mem_coeffsIn R).mpr fun t => ?_) ?_
    ((monic_X_sub_C _).mul (monic_X_sub_C _))
  · rw [coeff_map]
    exact C_C_mem_twoPointSymmetric _
  · refine ⟨X ^ 2 - C ⟨_, sum_mem_twoPointSymmetric⟩ * X + C ⟨_, prod_mem_twoPointSymmetric⟩, ?_⟩
    simp only [coe_mapRingHom, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Subalgebra.coe_val, C_add, C_mul]
    ring

variable [Algebra k R]

/-- Values at such coefficients are symmetric. -/
theorem commonValue_divided_divided_mem (f : R[X]) {n : ℕ} (ξ : MvPolynomial (Fin n) k) :
    commonValue k (divided (divided f)) ξ ∈ twoPointSymmetric R := by
  induction ξ using MvPolynomial.induction_on with
  | C t =>
    rw [commonValue, MvPolynomial.aeval_C]
    exact C_C_mem_twoPointSymmetric (algebraMap k R t)
  | add p q hp hq =>
    rw [commonValue, map_add]
    exact add_mem hp hq
  | mul_X p r hp =>
    rw [commonValue, map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (coeff_divided_divided_mem f r)

omit [Algebra k R] in
/-- **A symmetric function has double residue zero at two roots of one polynomial.** -/
theorem residue_residue_eq_zero_of_mem {P : R[X]} (hP : P.Monic) {D : ℕ}
    (hD : P.natDegree = D + 2) {u : R[X][X]} (hu : u ∈ twoPointSymmetric R) :
    residue P (residue (divided P) u) = 0 := by
  obtain ⟨e, rfl⟩ := hu
  have h := residue_residue_symmetric hP hD 1 e
  rw [Polynomial.map_one, C_1, one_mul, one_mul] at h
  exact h

/-- A residue pulled back is the residue of the pullbacks. -/
theorem map_residue_toClass {T : Type*} [CommRing T] [Algebra k T] {P cl : R[X]}
    (H : T →ₐ[k] classRing P cl) {Q p : T[X]} (hQ : Q.Monic) {Q' p' : R[X][X]} (hQ' : Q'.Monic)
    (h₁ : Q.map H.toRingHom = Q'.map (toClass P cl))
    (h₂ : p.map H.toRingHom = p'.map (toClass P cl)) :
    H (residue Q p) = toClass P cl (residue Q' p') := by
  show H.toRingHom (residue Q p) = _
  rw [← residue_map H.toRingHom hQ, h₁, h₂, residue_map _ hQ']

end Soergel.Singular
