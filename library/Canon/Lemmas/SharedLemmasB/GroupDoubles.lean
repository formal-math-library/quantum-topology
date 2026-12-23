import Canon.Lemmas.Hopf.GroupDoubleFlux
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.Double

/-!
# The two doubles of a finite group

The double of a finite group `G` stands in the library as the twisted quantum double
`TwistedQuantumDouble k G ω`, here for the trivial cocycle `ω = 1`, and as the Drinfeld double
`Hopf.DrinfeldDouble k (MonoidAlgebra k G)` of the group algebra. They are the same algebra, with
opposite coproducts, and accordingly the two factors of their R-matrices are exchanged.

## Main result

* `exists_linearEquiv`: the isomorphism, with all structure maps.
-/

open TensorProduct Hopf Hopf.DrinfeldDouble

namespace SharedLemmasB.GroupDoubles

variable (k G : Type*) [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- The coefficient forms and the group elements give a basis of the double of a group algebra. -/
noncomputable def basis : Module.Basis (G × G) k (DrinfeldDouble k (MonoidAlgebra k G)) :=
  ((MonoidAlgebra.basis G k).dualBasis.map
    (Dual.linearEquiv k (MonoidAlgebra k G)).symm).tensorProduct (MonoidAlgebra.basis G k)

/-- The basis vector of `g` and `x` is the product of the coefficient form of `g` and `x`. -/
theorem basis_apply (g x : G) : basis k G (g, x) =
    inl k (MonoidAlgebra k G) (groupForm k G g) *
      inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1) := by
  rw [inl_mul_inr]
  refine (Module.Basis.tensorProduct_apply _ _ g x).trans ?_
  rw [Module.Basis.map_apply, Module.Basis.coe_dualBasis, MonoidAlgebra.basis_apply]
  rfl

/-- The isomorphism of the untwisted double of `G` with the double of its group algebra. -/
noncomputable def equiv :
    TwistedQuantumDouble k G 1 ≃ₗ[k] DrinfeldDouble k (MonoidAlgebra k G) :=
  (TwistedQuantumDouble.e 1).equiv (basis k G) (Equiv.refl _)

/-- The isomorphism sends `e(g, x)` to the product of the coefficient form of `g` and `x`. -/
theorem equiv_e (g x : G) : equiv k G (TwistedQuantumDouble.e 1 (g, x)) =
    inl k (MonoidAlgebra k G) (groupForm k G g) *
      inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1) :=
  (Module.Basis.equiv_apply _ _ _ _).trans (basis_apply k G g x)

omit [Group G] [Fintype G] in
/-- The forms that read the coefficients are orthogonal idempotents. -/
theorem groupForm_mul_groupForm (g h : G) :
    groupForm k G g * groupForm k G h = if g = h then groupForm k G g else 0 := by
  refine dual_ext_single fun x => ?_
  rw [Dual.mul_apply (R := k) (groupForm k G g) (groupForm k G h) {()}
    (fun _ => MonoidAlgebra.single x 1) (fun _ => MonoidAlgebra.single x 1) (by simp),
    Finset.sum_singleton, groupForm_single, groupForm_single]
  split_ifs with h1 h2 h3 h3 h2 h3 <;> simp_all [groupForm_single]

/-- The coproduct of the form that reads the coefficient of `g`. -/
theorem comul_groupForm (g : G) : Dual.comul k (MonoidAlgebra k G) (groupForm k G g) =
    ∑ h : G, groupForm k G h ⊗ₜ[k] groupForm k G (h⁻¹ * g) := by
  have key : Dual.dualDistrib k (MonoidAlgebra k G)
      (∑ h : G, groupForm k G h ⊗ₜ[k] groupForm k G (h⁻¹ * g)) =
        Dual.linearEquiv k (MonoidAlgebra k G) (groupForm k G g) ∘ₗ
          LinearMap.mul' k (MonoidAlgebra k G) := by
    refine ((MonoidAlgebra.basis G k).tensorProduct (MonoidAlgebra.basis G k)).ext fun ⟨x, y⟩ => ?_
    rw [Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply,
      LinearMap.comp_apply, LinearMap.mul'_apply, MonoidAlgebra.single_mul_single, mul_one,
      Dual.linearEquiv_apply, groupForm_single, map_sum, LinearMap.sum_apply]
    simp only [Dual.dualDistrib_tmul, groupForm_single]
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun h _ hh => by
      rw [if_neg (Ne.symm hh), zero_mul], if_pos rfl, one_mul]
    exact if_congr eq_inv_mul_iff_mul_eq rfl rfl
  rw [Dual.comul_eq_iff]
  exact fun x y => LinearMap.congr_fun key (x ⊗ₜ y)

/-- The isomorphism respects products. -/
theorem equiv_mul (a b : TwistedQuantumDouble k G 1) :
    equiv k G (TwistedQuantumDouble.mul 1 a b) = equiv k G a * equiv k G b := by
  have h : (TwistedQuantumDouble.mul (1 : G × G × G → kˣ)).compr₂ (equiv k G).toLinearMap =
      (LinearMap.mul k (DrinfeldDouble k (MonoidAlgebra k G))).compl₁₂
        (equiv k G).toLinearMap (equiv k G).toLinearMap := by
    refine (TwistedQuantumDouble.e 1).ext fun ⟨g, x⟩ =>
      (TwistedQuantumDouble.e 1).ext fun ⟨h, y⟩ => ?_
    have h1 : TwistedQuantumDouble.mul (1 : G × G × G → kˣ) (TwistedQuantumDouble.e 1 (g, x))
        (TwistedQuantumDouble.e 1 (h, y)) =
          if g = x * h * x⁻¹ then TwistedQuantumDouble.e 1 (g, x * y) else 0 := by
      rw [TwistedQuantumDouble.mul, Module.Basis.constr_basis, Module.Basis.constr_basis]
      simp [TwistedQuantumDouble.theta]
    have h2 : inl k (MonoidAlgebra k G) (groupForm k G g) *
        inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1) *
          (inl k (MonoidAlgebra k G) (groupForm k G h) *
            inr k (MonoidAlgebra k G) (MonoidAlgebra.single y 1)) =
        inl k (MonoidAlgebra k G) (groupForm k G g * groupForm k G (x * h * x⁻¹)) *
          inr k (MonoidAlgebra k G) (MonoidAlgebra.single (x * y) 1) := by
      rw [mul_assoc, ← mul_assoc (inr k _ _), inr_single_mul_inl_groupForm, mul_assoc (inl k _ _),
        inr_mul_inr, ← mul_assoc, inl_mul_inl, MonoidAlgebra.single_mul_single, one_mul]
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', h1,
      LinearEquiv.coe_coe, equiv_e, equiv_e, h2, groupForm_mul_groupForm]
    split_ifs with h3
    · exact equiv_e k G g (x * y)
    · rw [map_zero, map_zero, zero_mul]
  exact LinearMap.congr_fun₂ h a b

/-- The isomorphism respects units. -/
theorem equiv_unit : equiv k G (TwistedQuantumDouble.unit 1) = 1 := by
  rw [TwistedQuantumDouble.unit, map_sum, Finset.sum_congr rfl fun g _ => equiv_e k G g 1,
    ← Finset.sum_mul, ← map_sum, sum_groupForm, inl_one, one_mul]
  exact inr_one k (MonoidAlgebra k G)

/-- The isomorphism respects counits. -/
theorem counit_equiv (a : TwistedQuantumDouble k G 1) :
    Coalgebra.counit (R := k) (equiv k G a) = TwistedQuantumDouble.counit 1 a := by
  have h : Coalgebra.counit (R := k) (A := DrinfeldDouble k (MonoidAlgebra k G)) ∘ₗ
      (equiv k G).toLinearMap = TwistedQuantumDouble.counit 1 := by
    refine (TwistedQuantumDouble.e 1).ext fun ⟨g, x⟩ => ?_
    rw [TwistedQuantumDouble.counit, Module.Basis.constr_basis, LinearMap.comp_apply,
      LinearEquiv.coe_coe, equiv_e, inl_mul_inr]
    refine (TensorProduct.lid_tmul (Coalgebra.counit (R := k) (MonoidAlgebra.single x (1 : k)))
      (Dual.counit k (MonoidAlgebra k G) (groupForm k G g))).trans ?_
    rw [MonoidAlgebra.counit_single, Bialgebra.counit_one, smul_eq_mul, mul_one]
    exact (groupForm_single k G g 1).trans (if_congr eq_comm rfl rfl)
  exact LinearMap.congr_fun h a

/-- The isomorphism respects antipodes. -/
theorem antipode_equiv (a : TwistedQuantumDouble k G 1) :
    HopfAlgebra.antipode k (equiv k G a) = equiv k G (TwistedQuantumDouble.antipode 1 a) := by
  have h : HopfAlgebra.antipode k (A := DrinfeldDouble k (MonoidAlgebra k G)) ∘ₗ
      (equiv k G).toLinearMap = (equiv k G).toLinearMap ∘ₗ TwistedQuantumDouble.antipode 1 := by
    refine (TwistedQuantumDouble.e 1).ext fun ⟨g, x⟩ => ?_
    rw [TwistedQuantumDouble.antipode, LinearMap.comp_apply, LinearMap.comp_apply,
      Module.Basis.constr_basis, LinearEquiv.coe_coe, equiv_e, HopfAlgebra.antipode_mul_antidistrib,
      antipode_def, antipode_inl, antipode_inr, dualPrecomp_antipodeInv_groupForm,
      MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, inr_single_mul_inl_groupForm]
    simp only [TwistedQuantumDouble.theta, TwistedQuantumDouble.gamma, Pi.one_apply, mul_one,
      inv_one, Units.val_one, one_smul]
    rw [equiv_e, inv_inv]
  exact LinearMap.congr_fun h a

/-- The isomorphism exchanges the two factors of coproducts. -/
theorem comul_equiv (a : TwistedQuantumDouble k G 1) :
    Coalgebra.comul (R := k) (equiv k G a) = TensorProduct.comm k _ _
      (TensorProduct.map (equiv k G).toLinearMap (equiv k G).toLinearMap
        (TwistedQuantumDouble.comul 1 a)) := by
  have h : Coalgebra.comul (R := k) (A := DrinfeldDouble k (MonoidAlgebra k G)) ∘ₗ
      (equiv k G).toLinearMap = (TensorProduct.comm k _ _).toLinearMap ∘ₗ
        TensorProduct.map (equiv k G).toLinearMap (equiv k G).toLinearMap ∘ₗ
          TwistedQuantumDouble.comul 1 := by
    refine (TwistedQuantumDouble.e 1).ext fun ⟨g, x⟩ => ?_
    rw [TwistedQuantumDouble.comul, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, Module.Basis.constr_basis, LinearEquiv.coe_coe, equiv_e,
      Bialgebra.comul_mul, comul_def, comul_inl, comul_inr, comul_groupForm]
    simp only [TwistedQuantumDouble.gamma, Pi.one_apply, mul_one, inv_one, Units.val_one, one_smul]
    have hx : Coalgebra.comul (R := k) (MonoidAlgebra.single x (1 : k)) =
        MonoidAlgebra.single x (1 : k) ⊗ₜ[k] MonoidAlgebra.single x (1 : k) :=
      (MonoidAlgebra.isGroupLikeElem_single_one x).comul_eq_tmul_self
    rw [hx, map_sum, map_sum, map_sum, TensorProduct.map_tmul, Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) (map_sum _ _ _).symm
    rw [TensorProduct.comm_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    exact (congrArg₂ _ (equiv_e k G _ x) (equiv_e k G h x)).symm
  exact LinearMap.congr_fun h a

/-- The isomorphism exchanges the two factors of the R-matrix. -/
theorem map_equiv_rMatrix :
    TensorProduct.map (equiv k G).toLinearMap (equiv k G).toLinearMap
      (TwistedQuantumDouble.rMatrix 1) =
        TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G)) := by
  rw [TwistedQuantumDouble.rMatrix, rMatrix_group, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_sum, TensorProduct.comm_tmul, Finset.sum_congr rfl fun h _ =>
    (TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ _ (equiv_e k G g 1) (equiv_e k G h g)),
    ← TensorProduct.tmul_sum, ← Finset.sum_mul, ← map_sum, sum_groupForm, inl_one, one_mul]
  exact congrArg (· ⊗ₜ[k] _) (mul_one _)

/-- **The untwisted quantum double of a finite group is the Drinfeld double of its group algebra**,
with the opposite coproduct. Products, units, counits and antipodes agree, and the R-matrices differ
by the exchange of the two factors. -/
theorem exists_linearEquiv :
    ∃ Φ : TwistedQuantumDouble k G 1 ≃ₗ[k] DrinfeldDouble k (MonoidAlgebra k G),
      (∀ a b, Φ (TwistedQuantumDouble.mul 1 a b) = Φ a * Φ b) ∧
      Φ (TwistedQuantumDouble.unit 1) = 1 ∧
      (∀ a, Coalgebra.counit (R := k) (Φ a) = TwistedQuantumDouble.counit 1 a) ∧
      (∀ a, HopfAlgebra.antipode k (Φ a) = Φ (TwistedQuantumDouble.antipode 1 a)) ∧
      (∀ a, Coalgebra.comul (R := k) (Φ a) = TensorProduct.comm k _ _
        (TensorProduct.map Φ.toLinearMap Φ.toLinearMap (TwistedQuantumDouble.comul 1 a))) ∧
      TensorProduct.map Φ.toLinearMap Φ.toLinearMap (TwistedQuantumDouble.rMatrix 1) =
        TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G)) :=
  ⟨equiv k G, equiv_mul k G, equiv_unit k G, counit_equiv k G, antipode_equiv k G,
    comul_equiv k G, map_equiv_rMatrix k G⟩

end SharedLemmasB.GroupDoubles
