/-
The transport from the tensor product with Kashiwara's coproduct to the tensor product module of
the Hopf algebra structure.
-/
import Canon.Lemmas.Tilting.Ribbon.TensorConj
import Canon.Lemmas.Tilting.Ribbon.TensorRational

/-!
# The transport `θ = c ⊗ c : V(n) ⊗ V(m) (Δ₋) → V(n) ⊗ V(m) (Δ)`

`Tilting.TensorMinus C n m` is `V(n) ⊗ V(m)` as a module over the generic quantum group through
Kashiwara's coproduct; `Tilting.TensorModule` is the tensor product module for the coproduct of
the Hopf algebra structure.  The tensor product `θ = c ⊗ c` of the bar involutions is a
bijection from the first to the second, semilinear for the involution `q ↦ q⁻¹` of `ℚ(q)`, that
commutes with the `E_i`, the `F_i` and their divided powers and exchanges `K_μ` with `K_(-μ)`.
Hence every element of Lusztig's form over `ℚ[q, q⁻¹]` acts after `θ` as another element of that
form acts before it, and `θ` carries the lattice `V_A'(n) ⊗ V_A'(m)` onto itself.

## Main definitions

* `Tilting.tensorTransport C n m`: the map `θ`.
* `Tilting.tensorTransportSymm C n m`: its inverse.

## Main results

* `tensorTransport_E_smul`, `tensorTransport_F_smul`, `tensorTransport_K_smul`: the generators.
* `tensorTransport_dividedPowerB_E_smul`, `tensorTransport_dividedPowerB_F_smul`: the divided
  powers.
* `exists_mem_lusztigForm_smul_tensorTransport`: Lusztig's form; every element `u` has a partner
  `u'` with `θ (u' t) = u θ (t)` and `c (u' w) = u c (w)` on every `V(z)`.
* `tensorTransport_mem_rationalTensorMap_iff`: the lattices.
-/

namespace QuantumGroup.IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The tensor product of the bar involutions preserves the lattice `V_A'(n) ⊗ V_A'(m)`. -/
theorem tensorConj_mem_rationalTensor
    {t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (ht : t ∈ rationalTensor C n m) : tensorConj C n m t ∈ rationalTensor C n m := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    exact tmul_mem_rationalTensor (bar_mem_rationalForm C n hx) (bar_mem_rationalForm C m hy)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add s t _ _ hs ht =>
    rw [map_add]
    exact add_mem hs ht
  | smul a t _ ht =>
    have h : tensorConj C n m (a • t) = ratFuncBar (a : RatFunc ℚ) • tensorConj C n m t :=
      map_smulₛₗ (tensorConj C n m) (a : RatFunc ℚ) t
    rw [h]
    exact Submodule.smul_mem _
      (⟨_, ratFuncBar_mem_laurentSubalgebra_rat a.2⟩ : laurentSubalgebra ℚ ℚ) ht

/-- A tensor lies in the lattice `V_A'(n) ⊗ V_A'(m)` exactly when its image under the tensor
product of the bar involutions does. -/
theorem tensorConj_mem_rationalTensor_iff
    {t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m} :
    tensorConj C n m t ∈ rationalTensor C n m ↔ t ∈ rationalTensor C n m :=
  ⟨fun h => by simpa only [tensorConj_tensorConj] using tensorConj_mem_rationalTensor C n m h,
    tensorConj_mem_rationalTensor C n m⟩

/-- The bar involution of `V(λ)` commutes with the divided powers `E_i^(r)`. -/
theorem bar_dividedPowerB_E_smul (i : I) (r : ℕ) (x : IntegrableModule.RootForm C n) :
    bar C n (dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r • x) =
      dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r • bar C n x := by
  have h : ∀ (r : ℕ) (y : IntegrableModule.RootForm C n),
      bar C n (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ r • y) =
        Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ r • bar C n y := by
    intro r
    induction r with
    | zero => intro y; rw [pow_zero, one_smul, one_smul]
    | succ r ih => intro y; rw [pow_succ', mul_smul, mul_smul, bar_E_smul, ih]
  rw [dividedPowerB, smul_assoc, smul_assoc, bar_smul, h, Ring.inverse_eq_inv', map_inv₀,
    LusztigAlgebraB.ratFuncBar_qFactorial]

/-- The bar involution of `V(λ)` commutes with the divided powers `F_i^(r)`. -/
theorem bar_dividedPowerB_F_smul (i : I) (r : ℕ) (x : IntegrableModule.RootForm C n) :
    bar C n (dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r • x) =
      dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r • bar C n x := by
  have h : ∀ (r : ℕ) (y : IntegrableModule.RootForm C n),
      bar C n (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ r • y) =
        Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ r • bar C n y := by
    intro r
    induction r with
    | zero => intro y; rw [pow_zero, one_smul, one_smul]
    | succ r ih => intro y; rw [pow_succ', mul_smul, mul_smul, bar_F_smul, ih]
  rw [dividedPowerB, smul_assoc, smul_assoc, bar_smul, h, Ring.inverse_eq_inv', map_inv₀,
    LusztigAlgebraB.ratFuncBar_qFactorial]

end QuantumGroup.IntegrableModule.RootForm

namespace Tilting

open Hopf QuantumGroup IntegrableModule IntegrableModule.RootForm
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- Through Kashiwara's coproduct `K_μ` acts on `V(n) ⊗ V(m)` by the operator `K_μ ⊗ K_μ`. -/
theorem tensorMinusRep_K (μ : I →₀ ℤ) :
    tensorMinusRep C n m (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ) =
      tensorTorusGen C n m μ := by
  rw [tensorMinusRep, Uq.tensorRepMinus_K]
  exact TensorProduct.ext' fun x y => rfl

/-- The transport `θ = c ⊗ c` from `V(n) ⊗ V(m)` with Kashiwara's coproduct to the tensor
product module of the Hopf algebra `U_q(𝔤)`: the tensor product of the bar involutions of the
two factors, semilinear for the involution `q ↦ q⁻¹` of `ℚ(q)`. -/
noncomputable def tensorTransport :
    TensorMinus C n m →ₛₗ[ratFuncBar]
      TensorModule (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m) where
  toFun t := TensorModule.mk (RatFunc ℚ) _ _ _ (tensorConj C n m ((TensorMinus.mk C n m).symm t))
  map_add' s t := by rw [map_add, map_add, map_add]
  map_smul' a t := by rw [map_smul, map_smulₛₗ, map_smul]

/-- The inverse of the transport `θ`: again the tensor product of the bar involutions. -/
noncomputable def tensorTransportSymm :
    TensorModule (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m) →ₛₗ[ratFuncBar]
      TensorMinus C n m where
  toFun t := TensorMinus.mk C n m
    (tensorConj C n m ((TensorModule.mk (RatFunc ℚ) _ _ _).symm t))
  map_add' s t := by rw [map_add, map_add, map_add]
  map_smul' a t := by rw [map_smul, map_smulₛₗ, map_smul]

/-- The transport on the image of a tensor. -/
theorem tensorTransport_mk
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorTransport C n m (TensorMinus.mk C n m t) =
      TensorModule.mk (RatFunc ℚ) _ _ _ (tensorConj C n m t) :=
  rfl

/-- The inverse of the transport on the image of a tensor. -/
theorem tensorTransportSymm_mk
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorTransportSymm C n m (TensorModule.mk (RatFunc ℚ) _ _ _ t) =
      TensorMinus.mk C n m (tensorConj C n m t) :=
  rfl

/-- The transport is semilinear for the bar involution of `ℚ(q)`. -/
theorem tensorTransport_smul (a : RatFunc ℚ) (t : TensorMinus C n m) :
    tensorTransport C n m (a • t) = ratFuncBar a • tensorTransport C n m t :=
  map_smulₛₗ _ a t

/-- `θ⁻¹ ∘ θ = 1`. -/
theorem tensorTransportSymm_tensorTransport (t : TensorMinus C n m) :
    tensorTransportSymm C n m (tensorTransport C n m t) = t := by
  obtain ⟨s, rfl⟩ := (TensorMinus.mk C n m).surjective t
  rw [tensorTransport_mk, tensorTransportSymm_mk, tensorConj_tensorConj]

/-- `θ ∘ θ⁻¹ = 1`. -/
theorem tensorTransport_tensorTransportSymm
    (t : TensorModule (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)) :
    tensorTransport C n m (tensorTransportSymm C n m t) = t := by
  obtain ⟨s, rfl⟩ := (TensorModule.mk (RatFunc ℚ) _ _ _).surjective t
  rw [tensorTransportSymm_mk, tensorTransport_mk, tensorConj_tensorConj]

/-- The transport commutes with `E_i`. -/
theorem tensorTransport_E_smul (i : I) (t : TensorMinus C n m) :
    tensorTransport C n m
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • t) =
      Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i •
        tensorTransport C n m t := by
  obtain ⟨s, rfl⟩ := (TensorMinus.mk C n m).surjective t
  rw [TensorMinus.E_smul_mk, tensorTransport_mk, tensorTransport_mk,
    TensorModule.E_smul_mk_tensorConj]

/-- The transport commutes with `F_i`. -/
theorem tensorTransport_F_smul (i : I) (t : TensorMinus C n m) :
    tensorTransport C n m
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • t) =
      Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i •
        tensorTransport C n m t := by
  obtain ⟨s, rfl⟩ := (TensorMinus.mk C n m).surjective t
  rw [TensorMinus.F_smul_mk, tensorTransport_mk, tensorTransport_mk,
    TensorModule.F_smul_mk_tensorConj]

/-- The transport exchanges `K_μ` and `K_(-μ)`. -/
theorem tensorTransport_K_smul (μ : I →₀ ℤ) (t : TensorMinus C n m) :
    tensorTransport C n m
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ • t) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (-μ) •
        tensorTransport C n m t := by
  obtain ⟨s, rfl⟩ := (TensorMinus.mk C n m).surjective t
  rw [TensorMinus.smul_mk, tensorMinusRep_K, tensorTransport_mk, tensorTransport_mk,
    TensorModule.K_smul_mk_tensorConj, neg_neg]

/-- The transport commutes with the powers of `E_i`. -/
theorem tensorTransport_E_pow_smul (i : I) (r : ℕ) (t : TensorMinus C n m) :
    tensorTransport C n m
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ r • t) =
      Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ r •
        tensorTransport C n m t := by
  induction r with
  | zero => rw [pow_zero, one_smul, one_smul]
  | succ r ih => rw [pow_succ', mul_smul, mul_smul, tensorTransport_E_smul, ih]

/-- The transport commutes with the powers of `F_i`. -/
theorem tensorTransport_F_pow_smul (i : I) (r : ℕ) (t : TensorMinus C n m) :
    tensorTransport C n m
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ r • t) =
      Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ r •
        tensorTransport C n m t := by
  induction r with
  | zero => rw [pow_zero, one_smul, one_smul]
  | succ r ih => rw [pow_succ', mul_smul, mul_smul, tensorTransport_F_smul, ih]

/-- The transport commutes with the divided powers `E_i^(r)`: the bar involution of `ℚ(q)`
fixes the quantum factorials. -/
theorem tensorTransport_dividedPowerB_E_smul (i : I) (r : ℕ) (t : TensorMinus C n m) :
    tensorTransport C n m
        (dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r • t) =
      dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r •
          tensorTransport C n m t := by
  rw [dividedPowerB, smul_assoc, smul_assoc, tensorTransport_smul, tensorTransport_E_pow_smul,
    Ring.inverse_eq_inv', map_inv₀, LusztigAlgebraB.ratFuncBar_qFactorial]

/-- The transport commutes with the divided powers `F_i^(r)`: the bar involution of `ℚ(q)`
fixes the quantum factorials. -/
theorem tensorTransport_dividedPowerB_F_smul (i : I) (r : ℕ) (t : TensorMinus C n m) :
    tensorTransport C n m
        (dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r • t) =
      dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r •
          tensorTransport C n m t := by
  rw [dividedPowerB, smul_assoc, smul_assoc, tensorTransport_smul, tensorTransport_F_pow_smul,
    Ring.inverse_eq_inv', map_inv₀, LusztigAlgebraB.ratFuncBar_qFactorial]

/-- **The transport carries the lattice `V_A'(n) ⊗ V_A'(m)` onto the same lattice of the tensor
product module**: `θ t` lies in the span over `ℚ[q, q⁻¹]` of the tensors of two vectors of the
rational forms exactly when `t` does. -/
theorem tensorTransport_mem_rationalTensorMap_iff (t : TensorMinus C n m) :
    tensorTransport C n m t ∈
        rationalTensorMap (TensorModule.mk (RatFunc ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)) ↔
      t ∈ tensorRationalForm C n m := by
  obtain ⟨s, rfl⟩ := (TensorMinus.mk C n m).surjective t
  rw [tensorTransport_mk, tensorRationalForm_eq_rationalTensorMap, mem_rationalTensorMap_iff,
    mem_rationalTensorMap_iff]
  constructor
  · rintro ⟨s', hs', h⟩
    rw [(TensorModule.mk (RatFunc ℚ) _ _ _).injective h] at hs'
    exact ⟨s, (tensorConj_mem_rationalTensor_iff C n m).mp hs', rfl⟩
  · rintro ⟨s', hs', h⟩
    rw [(TensorMinus.mk C n m).injective h] at hs'
    exact ⟨_, tensorConj_mem_rationalTensor C n m hs', rfl⟩

/-- A Laurent polynomial, as an element of the quantum group, acts on a module as the scalar. -/
theorem algebraMap_laurentSubalgebra_smul {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
    [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
    (a : laurentSubalgebra ℚ ℚ) (t : M) :
    algebraMap (laurentSubalgebra ℚ ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) a • t =
      (a : RatFunc ℚ) • t := by
  rw [IsScalarTower.algebraMap_apply (laurentSubalgebra ℚ ℚ) (RatFunc ℚ)
    (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) a, algebraMap_smul]
  rfl

/-- **The bar involution of Lusztig's form, through its partners.**  For every element `u` of
Lusztig's form over `ℚ[q, q⁻¹]` there is an element `u'` of that form — the image of `u` under
the bar involution of the quantum group — with `θ (u' t) = u θ (t)` for all `t` of
`V(n) ⊗ V(m)` and `c (u' w) = u c (w)` for all `w` of every `V(z)`, `c` the bar involution. -/
theorem exists_mem_lusztigForm_smul_tensorTransport
    {u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) :
    ∃ u' ∈ Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C),
      (∀ t : TensorMinus C n m, tensorTransport C n m (u' • t) = u • tensorTransport C n m t) ∧
      ∀ (z : I → ℕ) (w : IntegrableModule.RootForm C z),
        IntegrableModule.RootForm.bar C z (u' • w) = u • IntegrableModule.RootForm.bar C z w := by
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, r, rfl⟩ | ⟨i, r, rfl⟩) | ⟨μ, rfl⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, r, rfl⟩)),
        tensorTransport_dividedPowerB_E_smul C n m i r,
        fun z => bar_dividedPowerB_E_smul C z i r⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, r, rfl⟩)),
        tensorTransport_dividedPowerB_F_smul C n m i r,
        fun z => bar_dividedPowerB_F_smul C z i r⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inr ⟨-μ, rfl⟩),
        fun t => by rw [tensorTransport_K_smul, neg_neg],
        fun z w => (bar_K_smul C z (-μ) w).trans (by rw [neg_neg])⟩
  | algebraMap a =>
    refine ⟨algebraMap (laurentSubalgebra ℚ ℚ) _
      ⟨ratFuncBar a, ratFuncBar_mem_laurentSubalgebra_rat a.2⟩, Subalgebra.algebraMap_mem _ _,
      fun t => ?_, fun z w => ?_⟩
    · have h1 : tensorTransport C n m (ratFuncBar (a : RatFunc ℚ) • t) =
          (a : RatFunc ℚ) • tensorTransport C n m t := by
        rw [tensorTransport_smul, ratFuncBar_ratFuncBar]
      exact (congrArg (tensorTransport C n m) (algebraMap_laurentSubalgebra_smul C
          ⟨ratFuncBar a, ratFuncBar_mem_laurentSubalgebra_rat a.2⟩ t)).trans
        (h1.trans (algebraMap_laurentSubalgebra_smul C a _).symm)
    · have h1 : IntegrableModule.RootForm.bar C z (ratFuncBar (a : RatFunc ℚ) • w) =
          (a : RatFunc ℚ) • IntegrableModule.RootForm.bar C z w := by
        rw [bar_smul, ratFuncBar_ratFuncBar]
      exact (congrArg (IntegrableModule.RootForm.bar C z) (algebraMap_laurentSubalgebra_smul C
          ⟨ratFuncBar a, ratFuncBar_mem_laurentSubalgebra_rat a.2⟩ w)).trans
        (h1.trans (algebraMap_laurentSubalgebra_smul C a _).symm)
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', hx, hxb⟩ := hx
    obtain ⟨y', hy', hy, hyb⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', fun t => by rw [add_smul, map_add, hx, hy, add_smul],
      fun z w => by rw [add_smul, map_add, hxb, hyb, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', hx, hxb⟩ := hx
    obtain ⟨y', hy', hy, hyb⟩ := hy
    exact ⟨x' * y', mul_mem hx' hy', fun t => by rw [mul_smul, hx, hy, mul_smul],
      fun z w => by rw [mul_smul, hxb, hyb, mul_smul]⟩

end Tilting
