/-
A basis of weight vectors of the Weyl modules of the restricted quantum group.
-/
import Canon.Lemmas.Tilting.Ribbon.WeylLattice
import Canon.Lemmas.Tilting.Ribbon.WeylBridge
import Canon.Lemmas.QuantumGroup.IntegrableProjector
import Canon.Lemmas.QuantumGroup.HighestWeight.TensorCharacter
import Canon.Lemmas.Crystal.ExtremalVector

/-!
# A basis of weight vectors of a Weyl module

Let `C` be a Cartan datum of finite type and `x` a dominant weight.  The Weyl module of highest
weight `x` at a unit `ζ` of a commutative ring `B` is the base change `B ⊗_A (U_A v_x)` of the
lattice `U_A v_x` in the simple module `L(x)` of the generic quantum group, `A = ℤ[q, q⁻¹]`.
The lattice is Lusztig's integral form of `V(λ)`, which is free over `A` on the nonzero vectors
`b • v_λ`, `b` in the canonical basis of the negative part.  The members of the canonical basis
are homogeneous, so these are weight vectors of `L(x)`; they are also a basis of `L(x)` over
`ℚ(q)`, so that the number of them of a given weight is the dimension of that weight space,
which is a coefficient of the Weyl character of `x`.  A weight vector `w` of the lattice gives
the weight vector `1 ⊗ w` of the Weyl module, for every ring and every unit: `K_i` and the
binomial elements `[K_i; 0 choose t]` act on `w` by elements of `A`.

## Main results

* `Tilting.K_smul_lattice`, `Tilting.kBinom_smul_lattice`, `Tilting.baseChangeAction_K_lattice`,
  `Tilting.baseChangeAction_kBinom_lattice`: the action of `K_μ` and of the binomial elements on
  a weight vector of a lattice and of its base changes.
* `Tilting.WeylModule.one_tmul_mem_weightSpace`, `Tilting.WeylModule.latticeBasis_mem_weightSpace`:
  weight vectors of the lattice give weight vectors of the Weyl modules.
* `QuantumGroup.IntegrableModule.RootForm.weightSpace_le_weightSpace_weight`: the part of `V(λ)`
  of degree `ν` has the weight `λ - ν`.
* `Tilting.exists_basis_integralForm_mem_weightSpace`: the canonical basis of the lattice.
* `Tilting.exists_basis_weylModule_mem_weightSpace`: the Weyl module of a dominant highest
  weight has a basis of weight vectors whose weights are counted by the Weyl character.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The canonical basis of `V(λ)` consists of weight vectors -/

/-- The nonzero vectors `b • v_λ`, with `b` in the canonical basis of the negative part, span
`V(λ)` over `ℚ(q)`. -/
theorem span_ratFunc_canonicalBasis_smul_vector :
    Submodule.span (RatFunc ℚ)
        (Set.range fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} =>
          (b : LusztigAlgebraB C) • vector C n) = ⊤ := by
  have hR7 := global_basis_existence_of_globalInv (loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (globalInv C)
  have h := (canonical_basis_of C n hR7.2.1 hR7.2.2.2.2.1 hR7.2.2.2.2.2.1
    (hR7.2.2.2.2.2.2 n).1 (hR7.2.2.2.2.2.2 n).2.2.2.2.1 (hR7.2.2.2.2.2.2 n).2.2.2.2.2
    (LusztigAlgebraB.canonicalBasis_eq_globalBasis (loopOutput C) (LusztigAlgebraB.globalInv C))
    (LusztigAlgebraB.span_int_globalBasis (loopOutput C) (LusztigAlgebraB.globalInv C))).2.1
  rw [← h]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨b, hb, h0⟩, rfl⟩
    exact ⟨b, hb, h0, rfl⟩
  · rintro ⟨b, hb, h0, rfl⟩
    exact ⟨⟨b, hb, h0⟩, rfl⟩

/-- A member `b` of the canonical basis of the negative part is homogeneous, so that the vector
`b • v_λ` lies in the part of `V(λ)` of some degree `ν`. -/
theorem exists_smul_vector_mem_weightSpace {b : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.canonicalBasis C) :
    ∃ ν : I →₀ ℕ, b • vector C n ∈ weightSpace C n ν := by
  rw [LusztigAlgebraB.canonicalBasis_eq_globalBasis (loopOutput C)
    (LusztigAlgebraB.globalInv C)] at hb
  obtain ⟨ν, hν⟩ := LusztigAlgebraB.exists_mem_weightSpace_of_mem_globalBasis (loopOutput C)
    (LusztigAlgebraB.globalInv C) hb
  exact ⟨ν, Submodule.subset_span ⟨b, hν, rfl⟩⟩

variable [Fintype I]

/-- The exponent of `q` by which `K_μ` acts on the part of `V(λ)` of degree `ν` is the value at
`μ` of the weight `λ - ν`, in the coordinates of the fundamental weights. -/
theorem weight_sub_toWeight_apply (ν : I →₀ ℕ) (μ : I →₀ ℤ) :
    C.weight ((fun i => (n i : ℤ)) - C.toWeight fun i => (ν i : ℤ)) μ =
      torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ ν := by
  have h1 := weight_add_toWeight C n ν
  rw [CartanDatum.weight_add, ← rootWeight_eq_weight, add_right_inj] at h1
  rw [CartanDatum.weight_sub, ← rootWeight_eq_weight, h1]
  simp [torusExp, Finsupp.sum]

/-- The part of `V(λ)` of degree `ν` lies in the weight space of the weight `λ - ν` of the
module `V(λ)` over the quantum group of the root lattice datum. -/
theorem weightSpace_le_weightSpace_weight (ν : I →₀ ℕ) :
    weightSpace C n ν ≤ QuantumGroup.weightSpace (genericParameter ℚ) (RootDatum.rootLattice C)
      (IntegrableModule.RootForm C n)
      (C.weight ((fun i => (n i : ℤ)) - C.toWeight fun i => (ν i : ℤ))) := by
  intro z hz μ
  rw [K_smul_of_mem_weightSpace C n μ hz, weight_sub_toWeight_apply,
    Units.val_zpow_eq_zpow_val]
  rfl

end IntegrableModule.RootForm

end QuantumGroup

namespace Tilting

open QuantumGroup TensorProduct

/-! ### Weight vectors of a lattice and of its base changes -/

section Lattice

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {A : Type*} [CommRing A] [Algebra A k]
variable {L : Type*} [AddCommGroup L] [Module k L] [Module (Uq k q R) L]
  [IsScalarTower k (Uq k q R) L] {v : L}
variable [Module A ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]
  [IsScalarTower A (Uq.lusztigFormOver A q R) ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})]

/-- If `K μ` multiplies a vector `w` of the lattice spanned by `v` by `q ^ (wt μ)` in the
module, then in the lattice it multiplies `w` by the same power of a unit `qA` of `A` that maps
to `q`. -/
theorem K_smul_lattice {wt : Λ →+ ℤ} (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))
    (hK : ∀ μ, Uq.K k q R μ • (w : L) = ((q ^ wt μ : kˣ) : k) • (w : L)) (qA : Aˣ)
    (hqA : Units.map (algebraMap A k : A →* k) qA = q) (μ : Λ) :
    (⟨Uq.K k q R μ, Uq.K_mem_lusztigForm μ⟩ : Uq.lusztigFormOver A q R) • w =
      ((qA ^ wt μ : Aˣ) : A) • w := by
  apply Subtype.ext
  rw [coe_smul_lattice]
  change Uq.K k q R μ • (w : L) = _
  rw [hK]
  congr 1
  rw [map_val_zpow qA (algebraMap A k), hqA]

/-- If `K μ` multiplies a vector `w` of the lattice spanned by `v` by `q ^ (wt μ)` and the
weight takes the value `d_i * m` on the simple root `i`, then in the lattice the binomial
element `[K_i; c choose t]` multiplies `w` by the Gaussian binomial coefficient
`[m + c choose t]` at `qA ^ d_i`, with integer upper argument. -/
theorem kBinom_smul_lattice {wt : Λ →+ ℤ} (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))
    (hK : ∀ μ, Uq.K k q R μ • (w : L) = ((q ^ wt μ : kˣ) : k) • (w : L)) (qA : Aˣ)
    (hqA : Units.map (algebraMap A k : A →* k) qA = q) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (i : I) (m : ℤ) (hm : wt (R.root i) = (C.d i : ℤ) * m) (c : ℤ) (t : ℕ)
    (hmem : kBinom (q ^ C.d i) (Uq.K k q R (R.root i)) (Uq.K k q R (-R.root i)) c t ∈
      Uq.lusztigFormOver A q R) :
    (⟨_, hmem⟩ : Uq.lusztigFormOver A q R) • w =
      (if 0 ≤ m + c then qBinomial (qA ^ C.d i) (m + c).toNat t
        else (-1) ^ t * qBinomial (qA ^ C.d i) ((-(m + c)).toNat + t - 1) t) • w := by
  have hqd : ∀ m : ℕ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1 := by
    intro m hm
    rw [← pow_mul]
    exact hq _ (Nat.mul_ne_zero (C.d_pos i).ne' hm)
  have hqd' : Units.map (algebraMap A k : A →* k) (qA ^ C.d i) = q ^ C.d i := by
    rw [map_pow, hqA]
  have h1 : Uq.K k q R (R.root i) • (w : L) = ((q ^ C.d i : kˣ) : k) ^ m • (w : L) := by
    rw [hK, hm, ← Units.val_zpow_eq_zpow_val, ← zpow_natCast q (C.d i), ← zpow_mul]
  have h2 : Uq.K k q R (-R.root i) • (w : L) = ((q ^ C.d i : kˣ) : k) ^ (-m) • (w : L) := by
    rw [hK, map_neg, hm, ← Units.val_zpow_eq_zpow_val, ← zpow_natCast q (C.d i), ← zpow_mul,
      mul_neg]
  apply Subtype.ext
  rw [coe_smul_lattice]
  change kBinom (q ^ C.d i) (Uq.K k q R (R.root i)) (Uq.K k q R (-R.root i)) c t • (w : L) = _
  rw [KBinomial.kBinom_smul_eq hqd m h1 h2, KBinomial.prod_qInt_eq_ite hqd]
  congr 1
  split_ifs
  · rw [map_qBinomial, hqd']
  · rw [map_mul, map_pow, map_neg, map_one, map_qBinomial, hqd']

variable (B : Type*) [CommRing B] [Algebra A B]

/-- If `K μ` multiplies a vector `w` of the lattice spanned by `v` by `q ^ (wt μ)`, then
`1 ⊗ K μ` multiplies the vector `1 ⊗ w` of the base change by the same power of the image in
`B` of a unit `qA` of `A` that maps to `q`. -/
theorem baseChangeAction_K_lattice {wt : Λ →+ ℤ}
    (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))
    (hK : ∀ μ, Uq.K k q R μ • (w : L) = ((q ^ wt μ : kˣ) : k) • (w : L)) (qA : Aˣ)
    (hqA : Units.map (algebraMap A k : A →* k) qA = q) (μ : Λ)
    (ζ : Bˣ) (hζ : Units.map (algebraMap A B : A →* B) qA = ζ) :
    baseChangeAction A B (Uq.lusztigFormOver A q R) _
        ((1 : B) ⊗ₜ[A] (⟨Uq.K k q R μ, Uq.K_mem_lusztigForm μ⟩ : Uq.lusztigFormOver A q R))
        ((1 : B) ⊗ₜ[A] w) = ((ζ ^ wt μ : Bˣ) : B) • ((1 : B) ⊗ₜ[A] w) := by
  subst hζ
  rw [baseChangeAction_one_tmul_of_smul_eq (K_smul_lattice w hK qA hqA μ)]
  congr 1
  exact map_val_zpow qA (algebraMap A B) _

/-- If `K μ` multiplies a vector `w` of the lattice spanned by `v` by `q ^ (wt μ)` and the
weight takes the value `d_i * m` on the simple root `i`, then `1 ⊗ [K_i; c choose t]`
multiplies the vector `1 ⊗ w` of the base change by the Gaussian binomial coefficient
`[m + c choose t]`, with integer upper argument, at the image in `B` of `qA ^ d_i`. -/
theorem baseChangeAction_kBinom_lattice {wt : Λ →+ ℤ}
    (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))
    (hK : ∀ μ, Uq.K k q R μ • (w : L) = ((q ^ wt μ : kˣ) : k) • (w : L)) (qA : Aˣ)
    (hqA : Units.map (algebraMap A k : A →* k) qA = q) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (i : I) (m : ℤ) (hm : wt (R.root i) = (C.d i : ℤ) * m) (c : ℤ) (t : ℕ)
    (hmem : kBinom (q ^ C.d i) (Uq.K k q R (R.root i)) (Uq.K k q R (-R.root i)) c t ∈
      Uq.lusztigFormOver A q R)
    (ζ : Bˣ) (hζ : Units.map (algebraMap A B : A →* B) qA = ζ) :
    baseChangeAction A B (Uq.lusztigFormOver A q R) _
        ((1 : B) ⊗ₜ[A] (⟨_, hmem⟩ : Uq.lusztigFormOver A q R)) ((1 : B) ⊗ₜ[A] w) =
      (if 0 ≤ m + c then qBinomial (ζ ^ C.d i) (m + c).toNat t
        else (-1) ^ t * qBinomial (ζ ^ C.d i) ((-(m + c)).toNat + t - 1) t) •
        ((1 : B) ⊗ₜ[A] w) := by
  subst hζ
  rw [baseChangeAction_one_tmul_of_smul_eq (kBinom_smul_lattice w hK qA hqA hq i m hm c t hmem)]
  congr 1
  split_ifs
  · rw [map_qBinomial, map_pow]
  · rw [map_mul, map_pow, map_neg, map_one, map_qBinomial, map_pow]

end Lattice

/-! ### Weight vectors of the Weyl modules -/

/-- The action of the ring `ℤ[X, X⁻¹]` on the lattice `U_A v_x`, for instance search on the
type of the lattice written out. -/
noncomputable local instance instModuleSpanGenericVector {I : Type*} (C : CartanDatum I)
    (x : I → ℤ) :
    Module (laurentSubalgebra ℤ ℚ)
    ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
      {WeylModule.genericVector C x}) :=
  WeylModule.IntegralForm.instModuleLaurent C x

set_option synthInstance.maxHeartbeats 40000 in
/-- The action of the ring `ℤ[X, X⁻¹]` on the lattice `U_A v_x` is the restriction of the action
of the integral form, for instance search on the type of the lattice written out. -/
local instance instIsScalarTowerSpanGenericVector {I : Type*} (C : CartanDatum I) (x : I → ℤ) :
    IsScalarTower (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
      {WeylModule.genericVector C x}) :=
  WeylModule.IntegralForm.instIsScalarTower C x

namespace WeylModule

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)

/-- A vector `w` of the lattice `U_A v_x` which has the weight `y` in the simple module of the
generic quantum group gives the vector `1 ⊗ w` of weight `y` of the Weyl module at `ζ`. -/
theorem one_tmul_mem_weightSpace (w : WeylModule.IntegralForm C x) {y : I → ℤ}
    (hw : w.1 ∈ weightSpace (genericParameter ℚ) (RootDatum.rootLattice C)
      (SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x)) (C.weight y)) :
    letI := specializationAlgebra B ζ
    ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] w : WeylModule C B ζ x) ∈
      RestrictedUq.weightSpace (WeylModule.action C B ζ x) y := by
  let _ := specializationAlgebra B ζ
  intro i
  refine ⟨?_, fun t => ?_⟩
  · have h := baseChangeAction_K_lattice (v := genericVector C x) B w hw (laurentUnit ℤ ℚ)
      (map_laurentUnit ℤ ℚ) ((RootDatum.rootLattice C).root i) ζ
      (map_specialization_laurentUnit B ζ)
    refine h.trans ?_
    congr 2
    rw [weight_root, ← zpow_natCast ζ (C.d i), ← zpow_mul]
  · have h : WeylModule.action C B ζ x (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i 0 t)
          ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] w : WeylModule C B ζ x) =
        qBinomialInt (ζ ^ C.d i) (y i + 0) t •
          ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] w : WeylModule C B ζ x) :=
      baseChangeAction_kBinom_lattice (v := genericVector C x) B w hw (laurentUnit ℤ ℚ)
        (map_laurentUnit ℤ ℚ) (fun _ hm => genericParameter_pow_ne_one ℚ hm) i (y i)
        (weight_root C y i) 0 t _ ζ (map_specialization_laurentUnit B ζ)
    rw [add_zero] at h
    exact h

/-- A basis of the lattice `U_A v_x` whose member `b j` has the weight `y` in the simple module
of the generic quantum group gives a basis of the Weyl module at `ζ` whose member of index `j`
has the weight `y`. -/
theorem latticeBasis_mem_weightSpace {ι : Type*}
    (b : Module.Basis ι (laurentSubalgebra ℤ ℚ) (WeylModule.IntegralForm C x)) (j : ι)
    {y : I → ℤ}
    (hb : (b j).1 ∈ weightSpace (genericParameter ℚ) (RootDatum.rootLattice C)
      (SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight x)) (C.weight y)) :
    latticeBasis C B ζ x b j ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y := by
  let _ := specializationAlgebra B ζ
  have h : latticeBasis C B ζ x b j = ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] b j :
      B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C x) :=
    Algebra.TensorProduct.basis_apply b j
  rw [h]
  exact one_tmul_mem_weightSpace C B ζ x (b j) hb

end WeylModule

/-! ### A basis of weight vectors -/

section FiniteType

open IntegrableModule

universe u

variable {I : Type u} [Fintype I] (C : CartanDatum I)

/-- **The canonical basis of the lattice of the Weyl modules.**  For a Cartan datum of finite
type and natural numbers `n i`, the lattice `U_A v_x` in the simple module `L(x)` of highest
weight `x`, `x i = n i`, of the generic quantum group has a basis over `ℤ[q, q⁻¹]`, indexed by
the members `b` of the canonical basis with `b • v_λ ≠ 0`, which consists of weight vectors of
`L(x)`, and the dimension of each weight space of `L(x)` is the number of members of the basis
of that weight. -/
theorem exists_basis_integralForm_mem_weightSpace (n : I → ℕ) (hC : C.IsFiniteType) :
    ∃ (b : Module.Basis {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0}
        (laurentSubalgebra ℤ ℚ) (WeylModule.IntegralForm C fun i => (n i : ℤ)))
      (wt : {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0} → I → ℤ),
      (∀ j, (b j).1 ∈ weightSpace (genericParameter ℚ) (RootDatum.rootLattice C)
        (SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C)
          (C.weight fun i => (n i : ℤ))) (C.weight (wt j))) ∧
      ∀ z : I → ℤ, Module.finrank (RatFunc ℚ)
          (weightSpace (genericParameter ℚ) (RootDatum.rootLattice C)
            (SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C)
              (C.weight fun i => (n i : ℤ))) (C.weight z)) =
        Nat.card {j // wt j = z} := by
  classical
  obtain ⟨e, φ, -, hφ⟩ := exists_integralForm_linearEquiv C n hC
  obtain ⟨Bc, hBc⟩ := RootForm.exists_basis_integralForm C n
  have hν : ∀ j : {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0},
      ∃ ν : I →₀ ℕ, (j : LusztigAlgebraB C) • RootForm.vector C n ∈ RootForm.weightSpace C n ν :=
    fun j => RootForm.exists_smul_vector_mem_weightSpace C n j.2.1
  choose ν hν using hν
  -- the isomorphism is linear over the field and carries weight vectors to weight vectors
  have hes : ∀ (a : RatFunc ℚ) (z : IntegrableModule.RootForm C n), e (a • z) = a • e z :=
    fun a z => e.toLinearMap.map_smul_of_tower a z
  have hew : ∀ (j : {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0}),
      e ((j : LusztigAlgebraB C) • RootForm.vector C n) ∈
        weightSpace (genericParameter ℚ) (RootDatum.rootLattice C)
          (SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C)
            (C.weight fun i => (n i : ℤ)))
          (C.weight ((fun i => (n i : ℤ)) - C.toWeight fun i => (ν j i : ℤ))) := by
    intro j μ
    rw [← map_smul, RootForm.weightSpace_le_weightSpace_weight C n (ν j) (hν j) μ, hes]
  have hb : ∀ j, ((Bc.map φ.symm) j).1 = e ((j : LusztigAlgebraB C) • RootForm.vector C n) := by
    intro j
    rw [Module.Basis.map_apply, ← hφ, LinearEquiv.apply_symm_apply, hBc]
  refine ⟨Bc.map φ.symm, fun j => (fun i => (n i : ℤ)) - C.toWeight fun i => (ν j i : ℤ),
    fun j => ?_, fun z => ?_⟩
  · rw [hb]
    exact hew j
  · -- the same vectors are a basis of the simple module over the field
    have hli : LinearIndependent (RatFunc ℚ)
        (fun j : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0} =>
          e ((j : LusztigAlgebraB C) • RootForm.vector C n)) :=
      (RootForm.linearIndependent_ratFunc_canonicalBasis_smul_vector C n).map'
        ((e.toLinearMap.restrictScalars (RatFunc ℚ)))
        (LinearMap.ker_eq_bot.2 e.injective)
    have hsp : ⊤ ≤ Submodule.span (RatFunc ℚ)
        (Set.range fun j : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0} =>
          e ((j : LusztigAlgebraB C) • RootForm.vector C n)) := by
      intro w _
      have h1 : e.symm w ∈ Submodule.span (RatFunc ℚ)
          (Set.range fun j : {b : LusztigAlgebraB C //
              b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0} =>
            (j : LusztigAlgebraB C) • RootForm.vector C n) := by
        rw [RootForm.span_ratFunc_canonicalBasis_smul_vector]
        exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := e.toLinearMap.restrictScalars (RatFunc ℚ)) h1
      rw [Submodule.map_span, ← Set.range_comp] at h2
      have h3 : (e.toLinearMap.restrictScalars (RatFunc ℚ)) (e.symm w) = w :=
        e.apply_symm_apply w
      rw [h3] at h2
      exact h2
    have := RootForm.finite_canonicalBasis_smul_vector_ne_zero C n hC
    have := Fintype.ofFinite {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0}
    rw [finrank_weightSpace_of_basis (fun m hm => genericParameter_pow_ne_one ℚ hm)
      (Module.Basis.mk hli hsp)
      (fun j => C.weight ((fun i => (n i : ℤ)) - C.toWeight fun i => (ν j i : ℤ)))
      (fun j => by rw [Module.Basis.mk_apply]; exact hew j) (C.weight z)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j => C.weight_injective.eq_iff)

variable [DecidableEq I]

/-- **A basis of weight vectors of a Weyl module.**  For a Cartan datum of finite type and a
dominant weight `x`, the Weyl module of highest weight `x` at every unit `ζ` of every
commutative ring has a finite basis of weight vectors in which the number of vectors of weight
`z` is the coefficient of `e^z` in the Weyl character of `x`. -/
theorem exists_basis_weylModule_mem_weightSpace (hC : C.IsFiniteType) (B : Type*) [CommRing B]
    (ζ : Bˣ) {x : I → ℤ} (hx : C.IsDominant x) :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Module.Basis ι B (WeylModule C B ζ x))
      (wt : ι → I → ℤ),
      (∀ j, b j ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) (wt j)) ∧
      ∀ z : I → ℤ, (C.weylCharacter x).coeff z = Nat.card {j // wt j = z} := by
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, x = fun i => (n i : ℤ) :=
    ⟨fun i => (x i).toNat, funext fun i => (Int.toNat_of_nonneg (hx i)).symm⟩
  obtain ⟨b, wt, hb, hcount⟩ := exists_basis_integralForm_mem_weightSpace C n hC
  have hfin := RootForm.finite_canonicalBasis_smul_vector_ne_zero C n hC
  have hft : Fintype {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0} := Fintype.ofFinite _
  refine ⟨{b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0}, hft,
    WeylModule.latticeBasis C B ζ (fun i => (n i : ℤ)) b, wt, fun j => ?_, fun z => ?_⟩
  · exact WeylModule.latticeBasis_mem_weightSpace C B ζ (fun i => (n i : ℤ)) b j (hb j)
  · rw [hC.coeff_weylCharacter (fun m hm => genericParameter_pow_ne_one ℚ hm) hx z, hcount z]

end FiniteType

end Tilting
