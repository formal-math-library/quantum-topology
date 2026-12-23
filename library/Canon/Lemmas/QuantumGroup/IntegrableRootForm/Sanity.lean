/-
Tests for the root lattice form of the integrable highest weight modules of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRootForm
import Canon.Lemmas.QuantumGroup.IntegrableBridge
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice
import Canon.Lemmas.QuantumGroup.WeightBasis
import Canon.QuantumGroup.IntegrableModule
import Canon.Lemmas.Crystal.Loop.Simple
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.IntegrableTorus
import Canon.Lemmas.QuantumGroup.RootFormUq
import Canon.QuantumGroup.IntegralForm

/-!
# Tests for the root lattice form of `V(λ)`

Let `V = IntegrableModule.RootForm C n`, a module over the quantum group whose torus is generated
by the `K_i`, with the vector `v = IntegrableModule.RootForm.vector C n`.

* `V` is the simple module of highest weight `λ`, `⟨h_i, λ⟩ = n i`: the vector `v` is not zero, it
  is killed by the `E_i`, `K_i` multiplies it by `q_i ^ (n i)`, and it generates; `V` is simple, and
  for a Cartan datum of finite type every simple module with such a vector is isomorphic to `V`.
* `V` is integrable: the `E_i` and `F_i` act locally nilpotently, and `F_i ^ k v ≠ 0` exactly when
  `k ≤ n i`.
* The values `E_i F_i ^ (k + 1) v = [k + 1]_i [n i - k]_i F_i ^ k v`, and `K_j` multiplies
  `F_i ^ k v` by `q_j ^ (n j - k a_(j i))`.
* `V` depends on `n`: two root lattice forms are isomorphic only for the same `n`.
* Examples: the trivial module for `n = 0`; quantum `sl₂`, where `V` has dimension `n + 1`; the
  vector representation of quantum `sl₃`.
* For a dominant weight of a weight lattice, `V` and the module `IntegrableModule W lam hlam` over
  the quantum group with the torus `q ^ h` are one space, with the same operators `E_i`, `F_i` and
  `K_i`.
-/

namespace QuantumGroup

namespace IntegrableRootFormSanity

open IntegrableModule

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The simple module of highest weight `λ` -/

/-- The vector `v` is not zero, the generators `E_i` kill it, and it generates `V` over the quantum
group. -/
theorem vector_highest :
    RootForm.vector C n ≠ 0 ∧
      (∀ i, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • RootForm.vector C n = 0) ∧
      Submodule.span (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) {RootForm.vector C n} = ⊤ :=
  ⟨vector_ne_zero C n,
    (isHighestWeightVector_vector C n _ (RootForm.rootWeight_root C n)).2.2,
    span_uq_vector C n _ (RootForm.rootWeight_root C n)⟩

/-- The generator `K_i` of the torus multiplies `v` by `q_i ^ (n i)`, with `q_i = q ^ d_i`. -/
theorem K_smul_vector (i : I) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (Finsupp.single i 1) • RootForm.vector C n =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ n i • RootForm.vector C n := by
  have h := (isHighestWeightVector_vector C n _ (RootForm.rootWeight_root C n)).2.1
    (Finsupp.single i 1)
  rw [val_mk0_X_zpow] at h
  refine h.trans ?_
  congr 1
  rw [← pow_mul, ← zpow_natCast]
  congr 1
  simpa [RootDatum.rootLattice] using RootForm.rootWeight_root C n i

/-- `V` is a simple module over the quantum group, for every Cartan datum. -/
theorem isSimpleModule :
    IsSimpleModule (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) (RootForm C n) :=
  RootForm.isSimpleModule_uqModule C n _ (RootForm.rootWeight_root C n)

/-- The vectors of `V` killed by every `E_i` are the multiples of `v`. -/
theorem eq_smul_vector (x : RootForm C n)
    (h : ∀ i, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) i • x = 0) :
    ∃ a : RatFunc ℚ, x = a • RootForm.vector C n :=
  ⟨_, eq_smul_vector_of_uqModule_E_smul_eq_zero C n _ (RootForm.rootWeight_root C n) x h⟩

/-- For a Cartan datum of finite type `V` is the simple module of highest weight `λ`: a simple
module over the quantum group with a vector that is not zero, is killed by the `E_i` and is
multiplied by `q_i ^ (n i)` by every `K_i` is isomorphic to `V`. -/
theorem nonempty_equiv [Fintype I] (hC : C.IsFiniteType) {V : Type*} [AddCommGroup V]
    [Module (RatFunc ℚ) V]
    [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) V]
    [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)) V]
    [IsSimpleModule (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) V] {v : V} (hv : v ≠ 0)
    (hE : ∀ i, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) i • v = 0)
    (hK : ∀ i, Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) (Finsupp.single i 1) • v =
        ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ n i • v) :
    Nonempty (RootForm C n ≃ₗ[Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)] V) := by
  refine uqModule_nonempty_equiv_of_isHighestWeightVector C n _ hC (RootForm.rootWeight_root C n)
    (v := v) ⟨hv, mem_weightSpace_rootLattice_iff.mpr fun i => ?_, hE⟩
  have h := RootForm.rootWeight_root C n i
  rw [show (RootDatum.rootLattice C).root i = Finsupp.single i 1 from rfl] at h
  rw [hK, h, val_mk0_X_zpow, ← pow_mul, ← zpow_natCast, Nat.cast_mul]

/-- `V` in its presentation over the negative part: `u • v` is the class of `u` modulo the left
ideal generated by the `θ_i ^ (n i + 1)`. -/
theorem smul_vector_eq_mkQ (u : LusztigAlgebraB C) :
    u • RootForm.vector C n = (relations C n).mkQ u :=
  (mk_eq_smul_vector C n u).symm

/-! ### Integrability and the strings -/

/-- The generators `F_i` act on `V` as the generators `θ_i` of the negative part. -/
theorem F_smul (i : I) (x : RootForm C n) :
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • x = LusztigAlgebraB.theta C i • x :=
  uqModule_F_smul C n _ (RootForm.rootWeight_root C n) i x

/-- `V` is integrable: the generators `E_i` and `F_i` act locally nilpotently. -/
theorem locally_nilpotent (i : I) (x : RootForm C n) :
    (∃ N : ℕ, Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i ^ N • x = 0) ∧
      ∃ N : ℕ, Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i ^ N • x = 0 :=
  ⟨RootForm.exists_E_pow_uqModule_smul_eq_zero C n _ (RootForm.rootWeight_root C n) i x,
    RootForm.exists_F_pow_uqModule_smul_eq_zero C n _ (RootForm.rootWeight_root C n) i x⟩

section

attribute [local instance 2000] RootForm.instAddCommGroup

/-- The action of the quantum group on `V`, over the additive group declared for `V`. -/
noncomputable local instance (priority := 2000) instModuleRootForm :
    Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)) (RootForm C n) :=
  RootForm.instModuleUq C n

/-- The `i`-string through `v` has `n i + 1` members: `F_i ^ k v ≠ 0` exactly when `k ≤ n i`. -/
theorem F_pow_smul_vector_ne_zero_iff (i : I) (k : ℕ) :
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) i ^ k • RootForm.vector C n ≠ 0 ↔ k ≤ n i :=
  uqModule_F_pow_smul_vector_ne_zero_iff C n _ (RootForm.rootWeight_root C n) i k

end

/-- The values on the string: `E_i F_i ^ (k + 1) v = [k + 1]_i [n i - k]_i F_i ^ k v`, with the
quantum integers at `q_i = q ^ d_i`. -/
theorem E_smul_F_pow_succ_smul_vector (i : I) (k : ℕ) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i ^ (k + 1) • RootForm.vector C n =
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((k : ℤ) + 1) *
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((n i : ℤ) - k)) •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i ^ k • RootForm.vector C n :=
  uqModule_E_smul_F_pow_succ_smul_vector C n _ (RootForm.rootWeight_root C n) i k

/-- The weights on the string: `K_j` multiplies `F_i ^ k v` by `q_j ^ (n j - k a_(j i))`, with the
entries `a` of the Cartan matrix. -/
theorem K_smul_F_pow_smul_vector (i j : I) (k : ℕ) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (Finsupp.single j 1) •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i ^ k • RootForm.vector C n =
      ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ ((n j : ℤ) - k * C.cartan j i) •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i ^ k • RootForm.vector C n := by
  have h := uqModule_K_smul_F_pow_smul_vector C n _ (RootForm.rootWeight_root C n)
    (Finsupp.single j 1) i k
  refine h.trans ?_
  congr 1
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  simp [RootForm.rootWeight, RootDatum.rootLattice]
  ring

/-! ### The module depends on `n` -/

/-- Two root lattice forms are isomorphic over the quantum group only for the same numbers. -/
theorem nonempty_linearEquiv_iff (m : I → ℕ) :
    Nonempty (RootForm C n ≃ₗ[Uq (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)]
      RootForm C m) ↔ n = m := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨a, ha⟩ := eq_smul_vector C m (e (RootForm.vector C n)) fun i => by
      rw [← map_smul, (vector_highest C n).2.1 i, map_zero]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact (vector_highest C n).1 (e.injective (ha.trans (map_zero e).symm))
    refine funext fun i => ?_
    have hs (c : RatFunc ℚ) (x : RootForm C n) : e (c • x) = c • e x :=
      (e.toLinearMap.restrictScalars (RatFunc ℚ)).map_smul c x
    have h := congrArg e (K_smul_vector C n i)
    rw [map_smul, hs, ha, smul_comm, K_smul_vector, smul_smul, smul_smul, ← sub_eq_zero,
      ← sub_smul, mul_comm, ← sub_mul] at h
    have h1 := (smul_vector_eq_zero_iff_of_field C m _).mp h
    have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right ha0)
    rw [← pow_mul, ← pow_mul] at h2
    exact (Nat.eq_of_mul_eq_mul_left (C.d_pos i) (ratFunc_X_pow_injective h2)).symm
  · rintro rfl
    exact ⟨LinearEquiv.refl _ _⟩

/-! ### Examples -/

/-- For `n = 0` the module `V` is the trivial one: it has dimension `1`, the `E_i` and `F_i` act by
`0` and the `K_i` by `1`. -/
theorem trivial_module :
    Module.finrank (RatFunc ℚ) (RootForm C (0 : I → ℕ)) = 1 ∧
      ∀ (i : I) (x : RootForm C (0 : I → ℕ)),
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i • x = 0 ∧
          Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i • x = 0 ∧
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (Finsupp.single i 1) • x = x := by
  have h (x : RootForm C (0 : I → ℕ)) : ∃ a : RatFunc ℚ, x = a • RootForm.vector C 0 :=
    ⟨_, eq_counit_smul_vector_of_eq_zero C 0 (fun _ => rfl) x⟩
  refine ⟨finrank_eq_one (RootForm.vector C 0) (vector_highest C 0).1 fun x =>
    (h x).imp fun _ ha => ha.symm, fun i x => ?_⟩
  obtain ⟨a, rfl⟩ := h x
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_comm, (vector_highest C 0).2.1 i, smul_zero]
  · have h1 := (F_pow_smul_vector_ne_zero_iff C 0 i 1).not.mpr (by simp)
    rw [pow_one, not_not] at h1
    rw [smul_comm, h1, smul_zero]
  · rw [smul_comm, K_smul_vector, Pi.zero_apply, pow_zero, one_smul]

/-- Quantum `sl₂`: the module `V` with `⟨h, λ⟩ = N` has dimension `N + 1`. -/
theorem finrank_sl2 (N : ℕ) :
    Module.finrank (RatFunc ℚ) (RootForm (CartanDatum.typeA 1) fun _ => N) = N + 1 :=
  finrank_carrier_typeA_one fun _ => N

/-- Quantum `sl₂`, the module `V` with `⟨h, λ⟩ = 1`: `F v ≠ 0`, `F ^ 2 v = 0`, `E F v = v`, and `K`
multiplies `v` by `q` and `F v` by `q⁻¹`. -/
theorem sl2_one :
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 •
          RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) ≠ 0 ∧
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ^ 2 •
          RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) = 0 ∧
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 •
            RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) =
        RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) ∧
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1) •
            RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) =
        (RatFunc.X : RatFunc ℚ) • RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) ∧
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1) •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 •
            RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) =
        (RatFunc.X : RatFunc ℚ)⁻¹ •
          Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 •
              RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hc : (CartanDatum.typeA 1).cartan 0 0 = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (F_pow_smul_vector_ne_zero_iff (CartanDatum.typeA 1) (fun _ => 1) 0 1).mpr le_rfl
    rwa [pow_one] at h
  · exact not_not.mp
      ((F_pow_smul_vector_ne_zero_iff (CartanDatum.typeA 1) (fun _ => 1) 0 2).not.mpr (by simp))
  · have h := E_smul_F_pow_succ_smul_vector (CartanDatum.typeA 1) (fun _ => 1) 0 0
    simpa using h
  · have h := K_smul_vector (CartanDatum.typeA 1) (fun _ => 1) 0
    rwa [hd, pow_one, pow_one] at h
  · have h := K_smul_F_pow_smul_vector (CartanDatum.typeA 1) (fun _ => 1) 0 0 1
    rw [hd, hc, pow_one, pow_one, show ((1 : ℕ) : ℤ) - (1 : ℕ) * 2 = -1 by norm_num,
      zpow_neg_one] at h
    exact h

/-- Quantum `sl₂`, the module `V` with `⟨h, λ⟩ = 1`: `K` multiplies `v` by `q` and `F v` by `q⁻¹`. -/
theorem sl2_one_K :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1) •
          RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) =
      (RatFunc.X : RatFunc ℚ) • RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) ∧
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1) •
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 •
          RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) =
      (RatFunc.X : RatFunc ℚ)⁻¹ •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 •
            RootForm.vector (CartanDatum.typeA 1) (fun _ => 1) :=
  sl2_one.2.2.2

/-- Quantum `sl₃`: for the first fundamental weight, `V` is the vector representation, the module of
column vectors of size three. -/
theorem sl3_vector
    (hq : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0) :
    Nonempty (RootForm (CartanDatum.typeA 2) ![1, 0] ≃ₗ[Uq (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2))]
      Sl3Vector.VectorModule (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) hq) := by
  have hw : RootForm.rootWeight (CartanDatum.typeA 2) ![1, 0] =
      (CartanDatum.typeA 2).weight ![1, 0] :=
    CartanDatum.weight_ext fun i => by
      fin_cases i <;> simp [RootForm.rootWeight, CartanDatum.weight]
  have _ := Sl3Vector.isSimpleModule_vectorModule
    (q := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (hq := hq)
  have hv := Sl3Vector.isHighestWeightVector_basisVec_zero
    (q := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (hq := hq)
  rw [← hw] at hv
  exact uqModule_nonempty_equiv_of_isHighestWeightVector _ _ _ Sl3Vector.isFiniteType_typeA_two
    (RootForm.rootWeight_root _ _) hv

/-- For a dominant weight of a weight lattice, `V` is the module `IntegrableModule W lam hlam` over
the quantum group with the torus `q ^ h`: one space, with the same highest weight vector and the
same operators `E_i` and `F_i`, on which `K_i` acts as `q ^ (d_i h_i)`. -/
theorem exists_linearEquiv_integrableModule {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
    (lam : P) (hlam : W.IsDominant lam) (hn : ∀ i, W.coroot i lam = n i) :
    ∃ e : RootForm C n ≃ₗ[RatFunc ℚ] IntegrableModule W lam hlam,
      e (RootForm.vector C n) = IntegrableModule.vector W lam hlam ∧
        ∀ (i : I) (x : RootForm C n),
          e (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i • x) =
              Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum i • e x ∧
          e (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) i • x) =
              Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum i • e x ∧
          e (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (Finsupp.single i 1) • x) =
              Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum (C.d i • W.coroot i) • e x := by
  obtain rfl : n = labels W lam := funext fun i => by rw [labels, hn, Int.toNat_natCast]
  refine ⟨LinearEquiv.refl _ _, rfl, fun i x => ⟨?_, ?_, ?_⟩⟩
  · exact rootLattice_E_smul W lam hlam i x
  · exact rootLattice_F_smul W lam hlam i x
  · have h := rootLattice_K_smul W lam hlam (Finsupp.single i 1) x
    rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul] at h
    exact h

end IntegrableRootFormSanity

end QuantumGroup
