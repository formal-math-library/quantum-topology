import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Transpose
import Canon.Lemmas.MainEquivalence.Contraction.EigenCone

/-!
# Coordinates of positive weights

Some directions of a differential frame have coordinates with positive weights, such that the
functions are sums of eigenvectors of the Euler field with non-negative eigenvalues: polynomials in
these coordinates over a ring of constants are the example. Then every operator is a sum of
eigenvectors of the bracket with the Euler operator `θ`. Modulo the right ideal of the lifts of
these directions, the right multiplication by `θ` has negative eigenvalues.

## Main definitions

* `DifferentialFrame.PositiveCoordinates`: the coordinates and their weights.
* `DifferentialFrame.PositiveCoordinates.euler`: the Euler operator.

## Main results

* `DifferentialFrame.PositiveCoordinates.exists_rootProduct_eq_zero`
* `DifferentialFrame.PositiveCoordinates.bijective_of_eigen`
-/

noncomputable section

open MvPolynomial DerivedCategory

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {N : ℕ}

/-- Coordinates of positive weights along some directions of a frame. The functions are sums of
eigenvectors of the Euler field with non-negative eigenvalues. -/
structure PositiveCoordinates (Φ : DifferentialFrame R D N) (n : ℕ) where
  /-- The directions. -/
  direction : Fin n ↪ Fin N
  /-- The coordinates. -/
  coord : Fin n → R
  /-- The weights of the coordinates. -/
  weight : Fin n → ℕ
  weight_pos : ∀ j, 0 < weight j
  der_coord : ∀ i j, Φ.der i (coord j) = if i = direction j then 1 else 0
  mem_closure : ∀ f, f ∈ AddSubgroup.closure
    {f | ∃ e : ℕ, ∑ j, weight j • (coord j * Φ.der (direction j) f) = e • f}

namespace PositiveCoordinates

variable {Φ : DifferentialFrame R D N} {n : ℕ} (W : Φ.PositiveCoordinates n)

/-- The Euler field. -/
def field (f : R) : R := ∑ j, W.weight j • (W.coord j * Φ.der (W.direction j) f)

/-- The Euler operator. -/
def euler : D := ∑ j, W.weight j • (Φ.coeff (W.coord j) * Φ.op (W.direction j))

theorem euler_mul_coeff (f : R) :
    W.euler * Φ.coeff f = Φ.coeff f * W.euler + Φ.coeff (W.field f) := by
  rw [euler, field, Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_assoc, Φ.op_coeff, mul_add, ← mul_assoc, ← map_mul, mul_comm, map_mul,
    smul_add, map_nsmul, map_mul, mul_smul_comm, mul_assoc]

theorem field_coord (i : Fin n) : W.field (W.coord i) = W.weight i • W.coord i := by
  rw [field, Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h,
    W.der_coord, if_pos rfl, mul_one]
  rw [W.der_coord, if_neg (W.direction.injective.ne hj), mul_zero, smul_zero]

/-- The weight of a monomial in the lifts. -/
def monomialWeight (α : Fin N →₀ ℕ) : ℕ := ∑ j, W.weight j * α (W.direction j)

theorem monomialWeight_add (α β : Fin N →₀ ℕ) :
    W.monomialWeight (α + β) = W.monomialWeight α + W.monomialWeight β := by
  simp only [monomialWeight, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

theorem euler_mul_op (i : Fin N) : W.euler * Φ.op i =
    Φ.op i * W.euler - W.monomialWeight (Finsupp.single i 1) • Φ.op i := by
  rw [euler, monomialWeight, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_assoc, mul_smul_comm, ← mul_assoc (Φ.op i), Φ.op_coeff, W.der_coord,
    add_mul, smul_add, mul_assoc, (Φ.op_commute i _).eq]
  by_cases h : i = W.direction j
  · rw [if_pos h, map_one, one_mul, ← h, Finsupp.single_eq_same, mul_one, add_sub_cancel_right]
  · rw [if_neg h, map_zero, zero_mul, smul_zero, add_zero, Finsupp.single_eq_of_ne (Ne.symm h),
      mul_zero, zero_smul, sub_zero]

theorem euler_mul_opMonomial (α : Fin N →₀ ℕ) : W.euler * Φ.opMonomial α =
    Φ.opMonomial α * W.euler - W.monomialWeight α • Φ.opMonomial α := by
  induction h : α.degree generalizing α with
  | zero =>
    obtain rfl : α = 0 := (Finsupp.degree_eq_zero_iff α).1 h
    simp [opMonomial_zero, monomialWeight]
  | succ m ih =>
    obtain ⟨β, i, rfl⟩ := exists_eq_add_single (show α ≠ 0 by rintro rfl; simp at h)
    rw [map_add, Finsupp.degree_single] at h
    rw [Φ.opMonomial_add, Φ.opMonomial_single, ← mul_assoc, ih β (by omega), sub_mul, mul_assoc,
      W.euler_mul_op, monomialWeight_add, add_smul, mul_sub, mul_assoc, mul_smul_comm,
      smul_mul_assoc]
    abel

/-- A property of functions that is additive holds if it does for eigenvectors. -/
theorem induction {P : R → Prop} (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (neg : ∀ f, P f → P (-f)) (eigen : ∀ (f : R) (e : ℕ), W.field f = e • f → P f) (f : R) : P f :=
  AddSubgroup.closure_induction (fun f ⟨e, h⟩ => eigen f e h) zero (fun f g _ _ => add f g)
    (fun f _ => neg f) (W.mem_closure f)

/-- **Every operator is a sum of eigenvectors** of the bracket with the Euler operator, with
integral eigenvalues. -/
theorem exists_rootProduct_eq_zero (a : D) :
    ∃ s, rootProduct (bracketEnd W.euler) s a = 0 := by
  suffices a ∈ rootTorsion (bracketEnd W.euler) Set.univ D from this.imp fun _ h => h.2
  obtain ⟨p, rfl⟩ := Φ.nf.surjective a
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [Φ.nf_monomial]
    induction c using W.induction with
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add f g hf hg => rw [map_add, add_mul]; exact add_mem hf hg
    | neg f hf => rw [map_neg, neg_mul]; exact neg_mem hf
    | eigen f e hf =>
      refine ⟨[e - W.monomialWeight α], fun _ _ => Set.mem_univ _, ?_⟩
      change rootProduct (bracketEnd W.euler) _ (Φ.coeff f * Φ.opMonomial α) = 0
      rw [rootProduct_bracketEnd_cons, rootProduct_nil, AddMonoid.End.one_apply, ← mul_assoc,
        W.euler_mul_coeff, hf, add_mul, mul_assoc, W.euler_mul_opMonomial, mul_sub,
        ← zsmul_eq_mul, sub_smul, natCast_zsmul, natCast_zsmul, map_nsmul, smul_mul_assoc,
        mul_smul_comm, mul_assoc]
      abel
  | add p q hp hq => rw [map_add]; exact add_mem hp hq

/-- Modulo the right ideal of the lifts, the right multiplication by the Euler operator has negative
eigenvalues. -/
theorem mul_euler_add (α : Fin N →₀ ℕ) {f : R} {e : ℕ} (hf : W.field f = e • f) :
    Φ.opMonomial α * Φ.coeff f * W.euler +
      (∑ j, W.weight j + e) • (Φ.opMonomial α * Φ.coeff f) =
        ∑ j, Φ.op (W.direction j) *
          (W.weight j • (Φ.opMonomial α * Φ.coeff (f * W.coord j))) := by
  have h : Φ.coeff f * W.euler + (∑ j, W.weight j + e) • Φ.coeff f =
      ∑ j, Φ.op (W.direction j) * (W.weight j • Φ.coeff (f * W.coord j)) := by
    rw [add_smul, ← map_nsmul Φ.coeff e f, ← hf, field, euler, map_sum, Finset.mul_sum,
      Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, Φ.op_coeff, Derivation.leibniz, W.der_coord, if_pos rfl,
      map_nsmul, ← smul_add, ← smul_add, ← mul_assoc, ← map_mul, map_add, smul_eq_mul, mul_one,
      smul_eq_mul]
  rw [mul_assoc, ← mul_smul_comm, ← mul_add, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : Commute (Φ.opMonomial α) (Φ.op (W.direction j)) := by
    rw [← Φ.opMonomial_single, Commute, SemiconjBy, ← opMonomial_add, ← opMonomial_add, add_comm]
  rw [← mul_assoc, hc.eq, mul_assoc, mul_smul_comm]

/-- On a quotient of the operators by the right ideal of the lifts, the right multiplication by
`θ - d` is bijective for positive `d`. -/
theorem bijective_of_eigen {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {Λ : D →+ V} (hΛ : Function.Surjective Λ)
    (hop : ∀ j b, Λ (Φ.op (W.direction j) * b) = 0) {T : Module.End k V} {d : ℤ} (hd : 0 < d)
    (hT : ∀ a, T (Λ a) = Λ (a * (W.euler - d))) : Function.Bijective T := by
  have := bijective_smul_of_rootTorsion (θ := T) (d := 0) (M := V) k fun v => ?_
  · simpa using this
  obtain ⟨a, rfl⟩ := hΛ v
  obtain ⟨p, hp⟩ := Φ.transpose.nf.surjective (MulOpposite.op a)
  obtain rfl : Φ.signedRightNormalForm p = a := congrArg MulOpposite.unop hp
  clear hp
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [Φ.signedRightNormalForm_monomial, smul_mul_assoc, map_zsmul]
    refine zsmul_mem ?_ _
    induction c using W.induction with
    | zero => rw [map_zero, mul_zero, map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add, mul_add, map_add]; exact add_mem hf hg
    | neg f hf => rw [map_neg, mul_neg, map_neg]; exact neg_mem hf
    | eigen f e hf =>
      have h := congrArg Λ (W.mul_euler_add α hf)
      rw [map_sum, Finset.sum_eq_zero fun j _ => hop j _, map_add, map_nsmul] at h
      generalize ∑ j, W.weight j + e = m at h
      refine ⟨[-m - d], fun c hc => ?_, ?_⟩
      · rw [List.mem_singleton.1 hc, Set.mem_compl_singleton_iff]
        omega
      rw [rootProduct_cons, rootProduct_nil, mul_one, Module.End.smul_def, LinearMap.sub_apply, hT,
        mul_sub, map_sub, eq_neg_of_add_eq_zero_left h, Module.End.intCast_apply,
        ← (Int.cast_commute d _).eq, ← zsmul_eq_mul, map_zsmul, sub_smul, neg_smul, natCast_zsmul,
        sub_self]
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq

end PositiveCoordinates

end DifferentialFrame

end
