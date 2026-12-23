/-
The Weyl modules of the restricted quantum group of `sl₂` at any parameter.
-/
import Canon.QuantumGroup.Restricted
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Integrality

/-!
# Weyl modules of the restricted quantum group of `sl₂`

Let `U` be the restricted quantum group `RestrictedUq R B ζ` of the root lattice `R` of type
`A₁`, at a unit `ζ` of a commutative ring `B`.  The Weyl module of highest weight `n` of the
generic quantum group has a lattice over `ℤ[X, X⁻¹]` that is stable under Lusztig's integral
form; its base change along `X ↦ ζ` is a representation of `U` on `B ^ (n + 1)`, whatever `ζ`.

* `RestrictedUq.weylRep B ζ n`: this representation, as an algebra map to matrices.
* `RestrictedUq.weylRep_E`, `RestrictedUq.weylRep_F`: the divided powers `E^(r)`, `F^(r)` act by
  the matrices `Sl2Weyl.EDiv`, `Sl2Weyl.FDiv` of Gaussian binomials at `ζ`.
* `RestrictedUq.weylRep_K_root`, `RestrictedUq.weylRep_kBinomial_one`: `K_α` acts by the diagonal
  matrix with entries `ζ ^ (n - 2 j)` and `[K_α; c choose 1]` by the quantum integers
  `[n - 2 j + c]` at `ζ`.
* `RestrictedUq.E_ne_zero`, `RestrictedUq.F_ne_zero`: over a nontrivial ring no divided power
  `E^(r)`, `F^(r)` vanishes in `U`.
-/

namespace QuantumGroup

open TensorProduct

/-- The variable `X` lies in `ℤ[X, X⁻¹]`. -/
theorem genericParameter_mem_laurentSubalgebra :
    ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      laurentSubalgebra ℤ ℚ :=
  Algebra.subset_adjoin (by simp)

/-- The inverse of the variable `X` lies in `ℤ[X, X⁻¹]`. -/
theorem genericParameter_inv_mem_laurentSubalgebra :
    (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      laurentSubalgebra ℤ ℚ :=
  Algebra.subset_adjoin (by simp)

/-- For the generic parameter and type `A₁`, `q_i - q_i⁻¹` is not zero. -/
theorem genericParameter_typeA_one_sub_inv_ne_zero :
    ((genericParameter ℚ ^ (CartanDatum.typeA 1).d default : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((genericParameter ℚ ^ (CartanDatum.typeA 1).d default)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)
        ≠ 0 :=
  val_sub_val_inv_ne_zero _
    (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      ((CartanDatum.typeA 1).d_pos default).ne')

namespace RestrictedUq

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The Weyl module of highest weight `n` of the restricted quantum group of `sl₂` at `ζ`, as an
algebra map to the matrices of size `n + 1` over `B`: the base change of the integral form of
the Weyl module of the generic quantum group. -/
noncomputable def weylRep (n : ℕ) :
    RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ →ₐ[B]
      Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  letI := specializationAlgebra B ζ
  Sl2Weyl.baseChangeRep (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1))
    (Sl2Weyl.rootLatticeWeight _ n) n genericParameter_typeA_one_sub_inv_ne_zero
    (Sl2Weyl.rootLatticeWeight_root _ n) (laurentSubalgebra ℤ ℚ)
    genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra B

/-- The specialisation `ℤ[X, X⁻¹] → B` sends the unit `X` to `ζ`. -/
theorem map_unitOfMem_genericParameter :
    letI := specializationAlgebra B ζ
    Units.map ((algebraMap (laurentSubalgebra ℤ ℚ) B :
      laurentSubalgebra ℤ ℚ →+* B) :
        laurentSubalgebra ℤ ℚ →* B)
      (unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra) = ζ :=
  map_adjoinUnitEval_unitOfMem (genericParameter ℚ) transcendental_int_ratFunc_X ζ _ _

/-- On the Weyl module of highest weight `n` at `ζ` the element `E^(r)` acts by the matrix of
Gaussian binomials at `ζ`: `E^(r) e_j = [n - j + r choose r] e_(j - r)`. -/
theorem weylRep_E (n r : ℕ) :
    weylRep B ζ n (E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 r) =
      Sl2Weyl.EDiv ζ n r := by
  let _ := specializationAlgebra B ζ
  have hr : qFactorial (genericParameter ℚ ^ (CartanDatum.typeA 1).d default) r ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      ((CartanDatum.typeA 1).d_pos default).ne') r
  have h := Sl2Weyl.baseChangeRep_dividedPower_E (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA 1))
    (wt := Sl2Weyl.rootLatticeWeight _ n) (n := n)
    (hv := genericParameter_typeA_one_sub_inv_ne_zero)
    (hwt := Sl2Weyl.rootLatticeWeight_root _ n) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := B) 0 r hr
    (Algebra.subset_adjoin (Or.inl (Or.inl ⟨0, r, rfl⟩)))
  rw [map_unitOfMem_genericParameter B ζ] at h
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [hd, pow_one] at h
  exact h

/-- On the Weyl module of highest weight `n` at `ζ` the element `F^(r)` acts by the matrix of
Gaussian binomials at `ζ`: `F^(r) e_j = [j + r choose r] e_(j + r)`. -/
theorem weylRep_F (n r : ℕ) :
    weylRep B ζ n (F (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 r) =
      Sl2Weyl.FDiv ζ n r := by
  let _ := specializationAlgebra B ζ
  have hr : qFactorial (genericParameter ℚ ^ (CartanDatum.typeA 1).d default) r ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      ((CartanDatum.typeA 1).d_pos default).ne') r
  have h := Sl2Weyl.baseChangeRep_dividedPower_F (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA 1))
    (wt := Sl2Weyl.rootLatticeWeight _ n) (n := n)
    (hv := genericParameter_typeA_one_sub_inv_ne_zero)
    (hwt := Sl2Weyl.rootLatticeWeight_root _ n) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := B) 0 r hr
    (Algebra.subset_adjoin (Or.inl (Or.inr ⟨0, r, rfl⟩)))
  rw [map_unitOfMem_genericParameter B ζ] at h
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [hd, pow_one] at h
  exact h

/-- On the Weyl module of highest weight `n` at `ζ` the element `K_α` of the simple root acts by
the diagonal matrix with `K_α e_j = ζ ^ (n - 2 j) e_j`. -/
theorem weylRep_K_root (n : ℕ) :
    weylRep B ζ n (K (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) = Sl2Weyl.K ζ n := by
  let _ := specializationAlgebra B ζ
  have h := Sl2Weyl.baseChangeRep_K (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA 1))
    (wt := Sl2Weyl.rootLatticeWeight _ n) (n := n)
    (hv := genericParameter_typeA_one_sub_inv_ne_zero)
    (hwt := Sl2Weyl.rootLatticeWeight_root _ n) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := B)
    ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)
    (Algebra.subset_adjoin (Or.inr ⟨(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0, rfl⟩))
  rw [map_unitOfMem_genericParameter B ζ] at h
  refine h.trans ?_
  rw [Sl2Weyl.K]
  congr 1
  funext j
  have h1 : Sl2Weyl.rootLatticeWeight (CartanDatum.typeA 1) n
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) = (n : ℤ) := by
    have := Sl2Weyl.rootLatticeWeight_root (CartanDatum.typeA 1) n
    have hd : ((CartanDatum.typeA 1).d default : ℤ) = 1 := rfl
    rw [hd, one_mul] at this
    exact this
  have h2 : (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing default
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) = 2 := by
    have := (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing_root 0 default
    have hd : ((CartanDatum.typeA 1).d 0 : ℤ) = 1 := rfl
    rw [hd, one_mul] at this
    rw [this]
    exact (CartanDatum.typeA 1).cartan_diag 0
  rw [h1, h2, mul_comm]

/-- On the Weyl module of highest weight `n` at `ζ` the binomial element `[K_α; c choose 1]`
acts on the vector `e_j` of weight `n - 2 j` by the quantum integer `[n - 2 j + c]` at `ζ`. -/
theorem weylRep_kBinomial_one (n : ℕ) (c : ℤ) :
    weylRep B ζ n (kBinomial (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 c 1) =
      Matrix.diagonal fun j : Fin (n + 1) => qInt ζ ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c) := by
  let _ := specializationAlgebra B ζ
  have h := Sl2Weyl.baseChangeRep_kBinom_one (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA 1))
    (wt := Sl2Weyl.rootLatticeWeight _ n) (n := n)
    (hv := genericParameter_typeA_one_sub_inv_ne_zero)
    (hwt := Sl2Weyl.rootLatticeWeight_root _ n) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := B) 0 c
    (Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) ℤ 0
      (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl
        ((CartanDatum.typeA 1).d_pos 0).ne') c 1)
  rw [map_unitOfMem_genericParameter B ζ] at h
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [hd, pow_one] at h
  exact h

/-- Over a nontrivial ring, every divided power `E^(r)` is nonzero in the restricted quantum
group of `sl₂`, whatever the parameter: it sends the lowest weight vector of the Weyl module of
highest weight `r` to the highest weight vector. -/
theorem E_ne_zero [Nontrivial B] (r : ℕ) :
    E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 r ≠ 0 := by
  intro h
  have h1 := congrArg (fun M => M 0 (Fin.last r)) (weylRep_E B ζ r r)
  simp only [h, map_zero, Matrix.zero_apply, Sl2Weyl.EDiv_self_apply] at h1
  exact zero_ne_one h1

/-- Over a nontrivial ring, every divided power `F^(r)` is nonzero in the restricted quantum
group of `sl₂`, whatever the parameter. -/
theorem F_ne_zero [Nontrivial B] (r : ℕ) :
    F (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 r ≠ 0 := by
  intro h
  have h1 := congrArg (fun M => M (Fin.last r) 0) (weylRep_F B ζ r r)
  simp only [h, map_zero, Matrix.zero_apply, Sl2Weyl.FDiv_self_apply] at h1
  exact zero_ne_one h1

end RestrictedUq

end QuantumGroup
