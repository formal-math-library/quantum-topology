/-
The antipode of the restricted quantum group over an arbitrary commutative ring.
-/
import Canon.Lemmas.QuantumGroup.RestrictedAntipode
import Canon.Lemmas.Hopf.Representation
import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite

/-!
# The antipode of the restricted quantum group over any commutative ring

The Hopf algebra structure of the restricted quantum group `RestrictedUq R B ζ` is available for
commutative `ℚ`-algebras `B` only, because the coproduct of Lusztig's integral form needs its
tensor square to embed into that of the quantum group.  The antipode needs no such thing: the
antipode of `U_q(𝔤)` over `ℚ(X)` maps the integral form over `ℤ[X, X⁻¹]` into itself, so it
restricts to an algebra map from the integral form to its opposite algebra, and this map can be
base changed to every commutative ring.

* `QuantumGroup.Uq.antipodeLusztigForm`: the antipode of Lusztig's integral form over a
  coefficient ring, as an algebra map into the opposite algebra.
* `QuantumGroup.RestrictedUq.antipodeHom R B ζ`: the antipode of the restricted quantum group at
  a unit `ζ` of any commutative ring `B`, as an algebra map into the opposite algebra, with its
  values `RestrictedUq.antipodeHom_K`, `RestrictedUq.antipodeHom_E`, `RestrictedUq.antipodeHom_F`
  on the generators.
* `QuantumGroup.RestrictedUq.antipodeHom_eq_antipode`: over a `ℚ`-algebra it is the antipode of
  the Hopf algebra structure.
* `QuantumGroup.RestrictedUq.contragredient ρ`: the action on the dual module of a
  representation `ρ`, through the transpose of the antipode;
  `QuantumGroup.RestrictedUq.contragredient_eq_dualRep`: over a `ℚ`-algebra it is the dual
  representation `Hopf.dualRep ρ`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (A : Type*) [CommRing A] {k : Type*} [Field k] [Algebra A k] (q : kˣ)
variable {C : CartanDatum I} (R : LatticeDatum C Λ)

variable {A q R} in
/-- The antipode `Uq.antipode` of `U_q(𝔤)`, an algebra map into the opposite algebra, maps
Lusztig's integral form over a coefficient ring `A` that contains `q` and `q⁻¹` into itself. -/
theorem unop_antipode_mem_lusztigFormOver (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (x : lusztigFormOver A q R) :
    (Uq.antipode k q R (x : Uq k q R)).unop ∈ lusztigFormOver A q R :=
  antipode_mem_lusztigForm hq hq' x

/-- The antipode of Lusztig's integral form over a coefficient ring `A` that contains `q` and
`q⁻¹`, as an algebra map into the opposite algebra: the restriction of the antipode of
`U_q(𝔤)`. -/
noncomputable def antipodeLusztigForm (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) :
    lusztigFormOver A q R →ₐ[A] (lusztigFormOver A q R)ᵐᵒᵖ :=
  haveI := isScalarTower A q R
  (lusztigFormOver A q R).mopAlgEquivOp.symm.toAlgHom.comp
    ((((Uq.antipode k q R).restrictScalars A).comp (lusztigFormOver A q R).val).codRestrict
      (lusztigFormOver A q R).op fun x => unop_antipode_mem_lusztigFormOver hq hq' x)

end Uq

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B]

section Tensor

variable [Algebra (laurentSubalgebra ℤ ℚ) B]

/-- The base change to a commutative algebra `B` over `ℤ[X, X⁻¹]` of the antipode of Lusztig's
integral form, as an algebra map from `B ⊗ U^res` into its opposite algebra. -/
noncomputable def antipodeTensor :
    B ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R →ₐ[B]
      (B ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R)ᵐᵒᵖ :=
  Algebra.TensorProduct.lift
    (Algebra.ofId B (B ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R)ᵐᵒᵖ)
    ((AlgHom.op (Algebra.TensorProduct.includeRight :
        Uq.lusztigForm ℤ ℚ R →ₐ[laurentSubalgebra ℤ ℚ]
          B ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R)).comp
      (Uq.antipodeLusztigForm (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
        (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
        (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)))
    (fun b _ => Algebra.commutes b _)

/-- The base change of the antipode on `b ⊗ x`: it is `b ⊗ y` as soon as `y` is the antipode of
`x` in `U_q(𝔤)`. -/
theorem antipodeTensor_tmul (b : B) (x y : Uq.lusztigForm ℤ ℚ R)
    (h : HopfAlgebra.antipode (RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = y) :
    antipodeTensor R B (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      MulOpposite.op (b ⊗ₜ[laurentSubalgebra ℤ ℚ] y) := by
  have hy : Uq.antipodeLusztigForm (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
      (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) x = MulOpposite.op y :=
    MulOpposite.unop_injective (Subtype.ext h)
  refine (Algebra.TensorProduct.lift_tmul _ _ _ b x).trans ?_
  rw [AlgHom.comp_apply, hy]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_mul]
  change ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] y) *
    (b ⊗ₜ[laurentSubalgebra ℤ ℚ] (1 : Uq.lusztigForm ℤ ℚ R)) = b ⊗ₜ[laurentSubalgebra ℤ ℚ] y
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end Tensor

variable (ζ : Bˣ)

/-- The antipode of the restricted quantum group at a unit `ζ` of any commutative ring `B`, as an
algebra map into the opposite algebra: the base change of the antipode of Lusztig's integral
form over `ℤ[X, X⁻¹]`, so that `S (b ⊗ x) = b ⊗ S x`. -/
noncomputable def antipodeHom : RestrictedUq R B ζ →ₐ[B] (RestrictedUq R B ζ)ᵐᵒᵖ :=
  letI := specializationAlgebra B ζ
  antipodeTensor R B

/-- The antipode of the restricted quantum group on `b ⊗ x`: it is `b ⊗ y` as soon as `y` is the
antipode of `x` in `U_q(𝔤)`. -/
theorem antipodeHom_tmul (b : B) (x y : Uq.lusztigForm ℤ ℚ R)
    (h : HopfAlgebra.antipode (RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = y) :
    letI := specializationAlgebra B ζ
    antipodeHom R B ζ (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      MulOpposite.op (b ⊗ₜ[laurentSubalgebra ℤ ℚ] y : RestrictedUq R B ζ) :=
  letI := specializationAlgebra B ζ
  antipodeTensor_tmul R B b x y h

/-- `S K_μ = K_(-μ)` in the restricted quantum group over any commutative ring. -/
@[simp]
theorem antipodeHom_K (μ : Λ) :
    antipodeHom R B ζ (K R B ζ μ) = MulOpposite.op (K R B ζ (-μ)) :=
  antipodeHom_tmul R B ζ 1
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-μ), Uq.K_mem_lusztigForm (-μ)⟩
    (by
      change (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) R _).unop = _
      rw [Uq.antipode_K, MulOpposite.unop_op])

/-- The antipode of the restricted quantum group over any commutative ring on a divided power:
`S E_i^(n) = (-1)^n ζ_i^(-n (n - 1)) E_i^(n) K_i^(-n)`. -/
theorem antipodeHom_E (i : I) (n : ℕ) :
    antipodeHom R B ζ (E R B ζ i n) =
      MulOpposite.op (((-1 : B) ^ n * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (n * (n - 1))) •
        (E R B ζ i n * K R B ζ (-R.root i) ^ n)) := by
  have h := antipodeHom_tmul R B ζ 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
    (((-1 : laurentSubalgebra ℤ ℚ) ^ n *
        (((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ (n * (n - 1))) •
      ((⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ :
          Uq.lusztigForm ℤ ℚ R) *
        (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
          Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ :
          Uq.lusztigForm ℤ ℚ R) ^ n))
    (by
      refine (Uq.antipode_dividedPower_E i n).trans ?_
      rw [← coe_parameterUnit_inv_pow]
      rfl)
  refine h.trans (congrArg MulOpposite.op ?_)
  have e1 : ofLusztigForm R B ζ (((-1 : laurentSubalgebra ℤ ℚ) ^ n *
        (((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ (n * (n - 1))) •
      ((⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ :
          Uq.lusztigForm ℤ ℚ R) *
        (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
          Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ :
          Uq.lusztigForm ℤ ℚ R) ^ n)) =
      ((-1 : B) ^ n * (((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (n * (n - 1))) •
        (E R B ζ i n * K R B ζ (-R.root i) ^ n) := by
    rw [ofLusztigForm_smul, map_mul (specializationHom B ζ),
      specializationHom_parameterUnit_inv_pow, map_pow (specializationHom B ζ), map_neg, map_one,
      map_mul, map_pow]
    rfl
  exact e1

/-- The antipode of the restricted quantum group over any commutative ring on a divided power:
`S F_i^(n) = (-1)^n ζ_i^(n (n - 1)) K_i^n F_i^(n)`. -/
theorem antipodeHom_F (i : I) (n : ℕ) :
    antipodeHom R B ζ (F R B ζ i n) =
      MulOpposite.op (((-1 : B) ^ n * ((ζ ^ C.d i : Bˣ) : B) ^ (n * (n - 1))) •
        (K R B ζ (R.root i) ^ n * F R B ζ i n)) := by
  have h := antipodeHom_tmul R B ζ 1
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
    (((-1 : laurentSubalgebra ℤ ℚ) ^ n *
        ((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ (n * (n - 1))) •
      ((⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
          Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ :
          Uq.lusztigForm ℤ ℚ R) ^ n *
        (⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ :
          Uq.lusztigForm ℤ ℚ R)))
    (by
      refine (Uq.antipode_dividedPower_F i n).trans ?_
      rw [← coe_parameterUnit_pow]
      rfl)
  refine h.trans (congrArg MulOpposite.op ?_)
  have e1 : ofLusztigForm R B ζ (((-1 : laurentSubalgebra ℤ ℚ) ^ n *
        ((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ (n * (n - 1))) •
      ((⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
          Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ :
          Uq.lusztigForm ℤ ℚ R) ^ n *
        (⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ :
          Uq.lusztigForm ℤ ℚ R))) =
      ((-1 : B) ^ n * ((ζ ^ C.d i : Bˣ) : B) ^ (n * (n - 1))) •
        (K R B ζ (R.root i) ^ n * F R B ζ i n) := by
    rw [ofLusztigForm_smul, map_mul (specializationHom B ζ), specializationHom_parameterUnit_pow,
      map_pow (specializationHom B ζ), map_neg, map_one, map_mul, map_pow]
    rfl
  exact e1

/-- Over a commutative `ℚ`-algebra, where the restricted quantum group is a Hopf algebra, the
antipode `RestrictedUq.antipodeHom` is the antipode of that Hopf algebra. -/
theorem antipodeHom_eq_antipode [Algebra ℚ B] (x : RestrictedUq R B ζ) :
    antipodeHom R B ζ x = MulOpposite.op (HopfAlgebra.antipode B x) := by
  let _ := specializationAlgebra B ζ
  have hq := val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hq' := val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hzero : antipodeHom R B ζ (0 : RestrictedUq R B ζ) =
      MulOpposite.op (HopfAlgebra.antipode B (0 : RestrictedUq R B ζ)) := by
    rw [map_zero, map_zero, MulOpposite.op_zero]
  have hadd : ∀ y z : RestrictedUq R B ζ,
      antipodeHom R B ζ y = MulOpposite.op (HopfAlgebra.antipode B y) →
      antipodeHom R B ζ z = MulOpposite.op (HopfAlgebra.antipode B z) →
      antipodeHom R B ζ (y + z) = MulOpposite.op (HopfAlgebra.antipode B (y + z)) := by
    intro y z hy hz
    rw [map_add, map_add, hy, hz, MulOpposite.op_add]
  refine TensorProduct.induction_on (motive := fun y : RestrictedUq R B ζ =>
    antipodeHom R B ζ y = MulOpposite.op (HopfAlgebra.antipode B y)) x hzero (fun b y => ?_) hadd
  exact (antipodeHom_tmul R B ζ b y ⟨_, Uq.antipode_mem_lusztigForm hq hq' y⟩ rfl).trans
    (congrArg MulOpposite.op
      (antipode_tmul R B ζ b y ⟨_, Uq.antipode_mem_lusztigForm hq hq' y⟩ rfl).symm)

/-! ### The contragredient representation -/

section Contragredient

variable {R B ζ}
variable {V : Type*} [AddCommGroup V] [Module B V]

/-- The contragredient of a representation `ρ` of the restricted quantum group over any
commutative ring: the action on the dual module in which `x` acts by the transpose of the action
of `S x`, for the antipode `S = RestrictedUq.antipodeHom`. -/
noncomputable def contragredient (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V) :
    RestrictedUq R B ζ →ₐ[B] Module.End B (Module.Dual B V) :=
  AlgHom.ofLinearMap
    (Module.Dual.transpose (R := B) ∘ₗ ρ.toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv B).symm.toLinearMap ∘ₗ (antipodeHom R B ζ).toLinearMap)
    (by
      ext φ v
      simp [Module.Dual.transpose_apply])
    (fun a b => by
      ext φ v
      simp [Module.Dual.transpose_apply])

/-- In the contragredient representation, `(x • φ) v = φ (S x • v)`. -/
@[simp]
theorem contragredient_apply_apply (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V)
    (x : RestrictedUq R B ζ) (φ : Module.Dual B V) (v : V) :
    contragredient ρ x φ v = φ (ρ (antipodeHom R B ζ x).unop v) :=
  rfl

/-- Over a commutative `ℚ`-algebra the contragredient representation is the dual representation
of the Hopf algebra structure of the restricted quantum group. -/
theorem contragredient_eq_dualRep [Algebra ℚ B]
    (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V) :
    contragredient ρ = Hopf.dualRep ρ := by
  ext x φ v
  rw [contragredient_apply_apply, antipodeHom_eq_antipode, MulOpposite.unop_op,
    Hopf.dualRep_apply_apply]

end Contragredient

end RestrictedUq

end QuantumGroup
