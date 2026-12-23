/-
The lattice of the Weyl modules of a dominant highest weight is free of finite rank.
-/
import Canon.Lemmas.Tilting.Ribbon.HighestWeightIdeal
import Canon.Lemmas.QuantumGroup.HighestWeight.SimplePointed
import Canon.Lemmas.Crystal.Global.IntegralFormFree
import Canon.Lemmas.Tilting.WeylModule
import Canon.Lemmas.QuantumGroup.IntegralFormOperator
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.Crystal.Loop.Simple
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice

/-!
# The lattice of the Weyl modules is free of finite rank

Let `x` be a weight with nonnegative coordinates `x i = n i` for a Cartan datum of finite type,
`A = ℤ[q, q⁻¹]` and `U_A` Lusztig's integral form of the generic quantum group.  The Weyl
modules of highest weight `x` are the base changes of the lattice
`Tilting.WeylModule.IntegralForm C x = U_A v_x` in the simple module of highest weight `x`.
This lattice is identified with Lusztig's integral form `V_A(λ) = f_A • v_λ` of the integrable
module `V(λ) = QuantumGroup.IntegrableModule.RootForm C n`, which is free over `A` with the
canonical basis.

* `Tilting.map_lusztigFormNeg_lsmul_rootForm`: the negative part `U_A⁻` and the integral form
  `f_A` of Lusztig's algebra act on `V(λ)` by the same operators.
* `Tilting.coe_span_lusztigForm_vector`: `U_A v_λ = f_A • v_λ` in `V(λ)`: the integral form acts
  on the highest weight vector through its negative part.
* `Tilting.exists_equiv_simpleModule_vector`: `V(λ)` is the simple module of highest weight `x`,
  by an isomorphism that matches the highest weight vectors.
* `Tilting.exists_integralForm_linearEquiv`, `Tilting.nonempty_integralForm_linearEquiv`: the
  lattice `U_A v_x` is isomorphic to `V_A(λ)` over `A`, by the restriction of an isomorphism of
  `V(λ)` with the simple module.
* `Tilting.WeylModule.IntegralForm.free`, `Tilting.WeylModule.IntegralForm.finite`: the lattice
  `U_A v_x` is a free module of finite rank over `A`.
-/

namespace Tilting

open QuantumGroup IntegrableModule

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The negative part of the integral form of the quantum group and Lusztig's integral form of
`f` act on `V(λ)` by the same operators. -/
theorem map_lusztigFormNeg_lsmul_rootForm :
    (Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C)).map
        ((Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n)).restrictScalars
          (laurentSubalgebra ℤ ℚ)) =
      (LusztigAlgebraB.integralForm C).map
        ((actionHom C n).restrictScalars (laurentSubalgebra ℤ ℚ)) := by
  unfold Uq.lusztigFormNeg Uq.lusztigFormNegOver
  rw [LusztigAlgebraB.integralForm, LusztigAlgebraB.dividedPowerSubalgebra,
    AlgHom.map_adjoin, AlgHom.map_adjoin]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, r, rfl⟩, rfl⟩
    refine ⟨_, ⟨i, r, rfl⟩, ?_⟩
    rw [AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, map_dividedPower,
      map_dividedPower, actionHom_theta, RootForm.lsmul_F]
  · rintro ⟨_, ⟨i, r, rfl⟩, rfl⟩
    refine ⟨_, ⟨i, r, rfl⟩, ?_⟩
    rw [AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, map_dividedPower,
      map_dividedPower, actionHom_theta, RootForm.lsmul_F]

/-- In `V(λ)`, the vectors `u • v_λ` with `u` in Lusztig's integral form of the quantum group are
the vectors of Lusztig's integral form of `V(λ)`. -/
theorem coe_span_lusztigForm_vector :
    ((Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {RootForm.vector C n} :
        Submodule (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) (IntegrableModule.RootForm C n)) :
      Set (IntegrableModule.RootForm C n)) = RootForm.integralForm C n := by
  have hneg : Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
    Algebra.adjoin_mono fun x hx => Or.inl (Or.inr hx)
  have hv := isHighestWeightVector_vector C n (RootDatum.rootLattice C)
    (RootForm.rootWeight_root C n)
  ext x
  constructor
  · intro hx
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨y, hy, h⟩ := Uq.exists_smul_eq_smul_of_isHighestWeight
      (L := IntegrableModule.RootForm C n) (fun m hm => genericParameter_pow_ne_one ℚ hm)
      (map_laurentUnit ℤ ℚ) (RootForm.rootWeight_root C n) u.2
    have hy' : Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule.RootForm C n) y ∈
        (Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C)).map
          ((Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ)
            (IntegrableModule.RootForm C n)).restrictScalars (laurentSubalgebra ℤ ℚ)) :=
      ⟨y, hy, rfl⟩
    rw [map_lusztigFormNeg_lsmul_rootForm] at hy'
    obtain ⟨P, hP, hPy⟩ := hy'
    refine Submodule.subset_span ⟨P, hP, ?_⟩
    change (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) •
      RootForm.vector C n = _
    rw [h _ hv.2.2 hv.2.1]
    exact (LinearMap.congr_fun hPy (RootForm.vector C n)).symm
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨P, hP, rfl⟩ := hx
      have hP' : actionHom C n P ∈ (LusztigAlgebraB.integralForm C).map
          ((actionHom C n).restrictScalars (laurentSubalgebra ℤ ℚ)) := ⟨P, hP, rfl⟩
      rw [← map_lusztigFormNeg_lsmul_rootForm] at hP'
      obtain ⟨y, hy, hPy⟩ := hP'
      have e : P • RootForm.vector C n =
          (⟨y, hneg hy⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) •
            RootForm.vector C n :=
        (LinearMap.congr_fun hPy (RootForm.vector C n)).symm
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have e : a • x = algebraMap (laurentSubalgebra ℤ ℚ)
          (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) a • x := by
        change (a : RatFunc ℚ) • x = algebraMap (laurentSubalgebra ℤ ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) a • x
        have : IsScalarTower (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
            (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :=
          Uq.isScalarTower _ _ _
        rw [IsScalarTower.algebraMap_apply (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)), algebraMap_smul]
        rfl
      rw [e]
      exact Submodule.smul_mem _ _ hx

section FiniteType

variable [Fintype I]

/-- For a Cartan datum of finite type, `V(λ)` is the simple module of highest weight `λ` of the
generic quantum group, by an isomorphism that matches the highest weight vectors. -/
theorem exists_equiv_simpleModule_vector (hC : C.IsFiniteType) :
    ∃ e : IntegrableModule.RootForm C n ≃ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C)]
        SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C)
          (C.weight fun i => (n i : ℤ)),
      e (RootForm.vector C n) = WeylModule.genericVector C (fun i => (n i : ℤ)) := by
  have hs : IsSimpleModule (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (IntegrableModule.RootForm C n) :=
    RootForm.isSimpleModule_uqModule C n (RootDatum.rootLattice C) (RootForm.rootWeight_root C n)
  exact exists_equiv_simpleModule_apply_eq (V := IntegrableModule.RootForm C n)
    (Uq.serreDatum_wt_ne_one mk0_X_pow_ne_one (LatticeDatum.separates_rootLattice C hC))
    (isHighestWeightVector_vector C n (RootDatum.rootLattice C) (RootForm.rootWeight_root C n))

/-- For a Cartan datum of finite type, an isomorphism of `V(λ)` with the simple module of
highest weight `x`, with nonnegative coordinates `x i = n i`, that matches the highest weight
vectors restricts to an isomorphism over `ℤ[q, q⁻¹]` of Lusztig's integral form of `V(λ)` with
the lattice `U_A v_x` of the Weyl modules of highest weight `x`. -/
theorem exists_integralForm_linearEquiv (hC : C.IsFiniteType) :
    ∃ (e : IntegrableModule.RootForm C n ≃ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
          (RootDatum.rootLattice C)]
          SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C)
            (C.weight fun i => (n i : ℤ)))
      (φ : WeylModule.IntegralForm C (fun i => (n i : ℤ)) ≃ₗ[laurentSubalgebra ℤ ℚ]
        RootForm.integralForm C n),
      e (RootForm.vector C n) = WeylModule.genericVector C (fun i => (n i : ℤ)) ∧
        ∀ w, e (φ w : IntegrableModule.RootForm C n) = w.1 := by
  obtain ⟨e, he⟩ := exists_equiv_simpleModule_vector C n hC
  have hsm : ∀ (a : laurentSubalgebra ℤ ℚ) (z : IntegrableModule.RootForm C n),
      algebraMap (laurentSubalgebra ℤ ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) a • z = a • z := by
    intro a z
    have : IsScalarTower (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :=
      Uq.isScalarTower _ _ _
    rw [IsScalarTower.algebraMap_apply (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)), algebraMap_smul]
    rfl
  have key : ∀ z : IntegrableModule.RootForm C n, z ∈ RootForm.integralForm C n ↔
      e z ∈ Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
        {WeylModule.genericVector C (fun i => (n i : ℤ))} := by
    intro z
    rw [← SetLike.mem_coe, ← coe_span_lusztigForm_vector, SetLike.mem_coe,
      Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      change (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) • _ =
        e ((u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) • _)
      rw [map_smul, he]
    · rintro ⟨u, hu⟩
      refine ⟨u, e.injective ?_⟩
      change e ((u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) • _) = _
      rw [map_smul, he]
      exact hu
  exact ⟨e,
    { toFun := fun w => ⟨e.symm w.1, (key _).mpr (by rw [e.apply_symm_apply]; exact w.2)⟩
      map_add' := fun w w' => Subtype.ext (map_add e.symm w.1 w'.1)
      map_smul' := fun a w => Subtype.ext (by
        change e.symm (algebraMap (laurentSubalgebra ℤ ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) a • w.1) =
            a • e.symm w.1
        rw [map_smul, hsm])
      invFun := fun z => ⟨e z.1, (key _).mp z.2⟩
      left_inv := fun w => Subtype.ext (e.apply_symm_apply w.1)
      right_inv := fun z => Subtype.ext (e.symm_apply_apply z.1) }, he,
    fun w => e.apply_symm_apply w.1⟩

/-- For a Cartan datum of finite type, the lattice `U_A v_x` of the Weyl modules of highest weight
`x`, with nonnegative coordinates `x i = n i`, is isomorphic over `ℤ[q, q⁻¹]` to Lusztig's
integral form of `V(λ)`. -/
theorem nonempty_integralForm_linearEquiv (hC : C.IsFiniteType) :
    Nonempty (WeylModule.IntegralForm C (fun i => (n i : ℤ)) ≃ₗ[laurentSubalgebra ℤ ℚ]
      RootForm.integralForm C n) := by
  obtain ⟨-, φ, -, -⟩ := exists_integralForm_linearEquiv C n hC
  exact ⟨φ⟩

/-- For a Cartan datum of finite type, the lattice `U_A v_x` of the Weyl modules of a highest
weight `x` with nonnegative coordinates is a free module over `ℤ[q, q⁻¹]`. -/
theorem WeylModule.IntegralForm.free (hC : C.IsFiniteType) :
    Module.Free (laurentSubalgebra ℤ ℚ) (WeylModule.IntegralForm C (fun i => (n i : ℤ))) := by
  obtain ⟨φ⟩ := nonempty_integralForm_linearEquiv C n hC
  have := RootForm.free_integralForm C n
  exact Module.Free.of_equiv φ.symm

/-- For a Cartan datum of finite type, the lattice `U_A v_x` of the Weyl modules of a highest
weight `x` with nonnegative coordinates is a finitely generated module over `ℤ[q, q⁻¹]`. -/
theorem WeylModule.IntegralForm.finite (hC : C.IsFiniteType) :
    Module.Finite (laurentSubalgebra ℤ ℚ) (WeylModule.IntegralForm C (fun i => (n i : ℤ))) := by
  obtain ⟨φ⟩ := nonempty_integralForm_linearEquiv C n hC
  have := RootForm.finite_integralForm C n hC
  exact Module.Finite.equiv φ.symm

end FiniteType

end Tilting
