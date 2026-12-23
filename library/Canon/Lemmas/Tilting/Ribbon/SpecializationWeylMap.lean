/-
The map from the Weyl module to the specialization of the lattice of an integrable highest weight
module.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum
import Canon.Lemmas.Tilting.Ribbon.SpecializationAction
import Canon.Lemmas.Tilting.Ribbon.WeylBridge
import Canon.Lemmas.Tilting.WeylVector

/-!
# The map from the Weyl module to the specialization of the lattice `V_A'(n)`

Let `V(n)` be the integrable highest weight module of the generic quantum group of a Cartan
datum, `A = ℤ[q, q⁻¹]`, `A' = ℚ[q, q⁻¹]`, and `U_A`, `U_A'` Lusztig's forms of the quantum group
over these rings.  An isomorphism `e` of `V(n)` with the simple module `L(n)` that sends the
highest weight vector `v_n` to the canonical generator carries the lattice `U_A v_n` of the Weyl
module into `V_A'(n) = U_A' v_n`.  For a commutative `ℚ`-algebra `B` and a unit `ζ` of `B` this
gives a map from the Weyl module `B ⊗_A (U_A v_n)` at `ζ` to the specialization
`B ⊗_A' V_A'(n)`, linear over the restricted quantum group.

* `Tilting.Specialization.mk_int_smul`: in the specialization, `c ⊗ a y = a(ζ) c ⊗ y` for `a`
  in `A`.
* `Tilting.Specialization.ofWeylModule`: the map `c ⊗ w ↦ c ⊗ e⁻¹ w`, and
  `Tilting.Specialization.ofWeylModule_tmul`: its values.
* `Tilting.exists_linearMap_weylModule_specialization`: for a Cartan datum of finite type there
  are such an isomorphism `e` and such a map.
-/

namespace Tilting

open QuantumGroup TensorProduct IntegrableModule

variable {I : Type*} (C : CartanDatum I)

section Scalars

variable {Λ : Type*} [AddCommGroup Λ] (A : Type*) [CommRing A] {k : Type*} [Field k]
  [Algebra A k] (q : kˣ) (R : LatticeDatum C Λ)

/-- A scalar of the coefficient ring `A`, taken in the form `U_A` of the quantum group, acts on a
module of the quantum group as the scalar. -/
theorem coe_algebraMap_lusztigFormOver_smul {M : Type*} [AddCommGroup M] [Module k M]
    [Module (Uq k q R) M] [IsScalarTower k (Uq k q R) M] (a : A) (x : M) :
    (algebraMap A (Uq.lusztigFormOver A q R) a : Uq k q R) • x = algebraMap A k a • x := by
  have := Uq.isScalarTower A q R
  rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply A k (Uq k q R), algebraMap_smul]

end Scalars

section Laurent

variable (R₀ F : Type*) [CommRing R₀] [Field F] [Algebra R₀ F] [FaithfulSMul R₀ F]

/-- The inclusion of `R₀[X, X⁻¹]` in `F[X, X⁻¹]` does not change the underlying rational
function. -/
theorem coe_algebraMap_laurentSubalgebra (a : laurentSubalgebra R₀ F) :
    letI := laurentSubalgebraAlgebra R₀ F
    ((algebraMap (laurentSubalgebra R₀ F) (laurentSubalgebra F F) a : laurentSubalgebra F F) :
      RatFunc F) = a :=
  Subalgebra.coe_inclusionOfMem (fun _ hz => laurentSubalgebra_le_of_algebra R₀ F hz) a

end Laurent

variable (n : I → ℕ)

/-- A scalar of `ℤ[q, q⁻¹]`, taken in Lusztig's form of the quantum group, acts on `V(n)` as the
scalar. -/
theorem coe_algebraMap_int_smul_rootForm (a : laurentSubalgebra ℤ ℚ)
    (x : IntegrableModule.RootForm C n) :
    (algebraMap (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) a :
        Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) • x =
      (a : RatFunc ℚ) • x :=
  coe_algebraMap_lusztigFormOver_smul C (laurentSubalgebra ℤ ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice C) a x

/-- A scalar of `ℚ[q, q⁻¹]`, taken in Lusztig's form of the quantum group, acts on `V(n)` as the
scalar. -/
theorem coe_algebraMap_rat_smul_rootForm (a : laurentSubalgebra ℚ ℚ)
    (x : IntegrableModule.RootForm C n) :
    (algebraMap (laurentSubalgebra ℚ ℚ) (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) a :
        Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) • x =
      (a : RatFunc ℚ) • x :=
  coe_algebraMap_lusztigFormOver_smul C (laurentSubalgebra ℚ ℚ) (genericParameter ℚ)
    (RootDatum.rootLattice C) a x

variable (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

namespace Specialization

/-- An element `c ⊗ a y` of the specialization of `V_A'(n)`, with `a` in `A = ℤ[q, q⁻¹]`, is
`a(ζ) c ⊗ y`. -/
theorem mk_int_smul (a : laurentSubalgebra ℤ ℚ) (c : B) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
      {RootForm.vector C n})
    (hax : (a : RatFunc ℚ) • x ∈ Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
      {RootForm.vector C n}) :
    letI := specializationAlgebra B ζ
    mk C B ζ (RationalWeyl C n) c ⟨(a : RatFunc ℚ) • x, hax⟩ =
      mk C B ζ (RationalWeyl C n) (algebraMap (laurentSubalgebra ℤ ℚ) B a * c) ⟨x, hx⟩ := by
  let _ := specializationAlgebra B ζ
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := laurentSubalgebraAlgebra ℤ ℚ
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) (laurentSubalgebra ℚ ℚ) B :=
    isScalarTower_specialization ℤ ℚ B ζ
  have h := mk_algebraMap_smul C B ζ (RationalWeyl C n)
    (algebraMap (laurentSubalgebra ℤ ℚ) (laurentSubalgebra ℚ ℚ) a) c ⟨x, hx⟩
  have e1 : algebraMap (laurentSubalgebra ℚ ℚ) B
      (algebraMap (laurentSubalgebra ℤ ℚ) (laurentSubalgebra ℚ ℚ) a) =
      algebraMap (laurentSubalgebra ℤ ℚ) B a :=
    (IsScalarTower.algebraMap_apply (laurentSubalgebra ℤ ℚ) (laurentSubalgebra ℚ ℚ) B a).symm
  have e2 : algebraMap (laurentSubalgebra ℚ ℚ) (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
      (algebraMap (laurentSubalgebra ℤ ℚ) (laurentSubalgebra ℚ ℚ) a) •
        (⟨x, hx⟩ : RationalWeyl C n) = ⟨(a : RatFunc ℚ) • x, hax⟩ := by
    refine Subtype.ext ?_
    change (algebraMap (laurentSubalgebra ℚ ℚ) (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
      (algebraMap (laurentSubalgebra ℤ ℚ) (laurentSubalgebra ℚ ℚ) a) :
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) • x = (a : RatFunc ℚ) • x
    exact (coe_algebraMap_rat_smul_rootForm C n _ x).trans
      (congrArg (· • x) (coe_algebraMap_laurentSubalgebra ℤ ℚ a))
  exact (congrArg (mk C B ζ (RationalWeyl C n) c) e2).symm.trans
    (h.trans (congrArg (fun b => mk C B ζ (RationalWeyl C n) (b * c) ⟨x, hx⟩) e1))

section Map

variable {C n}
variable
  (e : IntegrableModule.RootForm C n ≃ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)]
    SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ)))
  (he : e (RootForm.vector C n) =
    simpleVac (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ)))

include he in
/-- The inverse of an isomorphism of `V(n)` with the simple module that sends `v_n` to the
canonical generator carries the lattice `U_A v_n` of the Weyl module into `V_A'(n)`. -/
theorem symm_apply_mem_span_lusztigForm
    (w : WeylModule.IntegralForm C (fun i => (n i : ℤ))) :
    e.symm w.1 ∈ Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
      {RootForm.vector C n} := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 w.2
  have h1 : e.symm w.1 =
      (s : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) •
        RootForm.vector C n := by
    rw [← hs]
    change e.symm ((s : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) •
      simpleVac (genericParameter ℚ) (RootDatum.rootLattice C)
        (C.weight fun i => (n i : ℤ))) = _
    rw [map_smul, ← he, e.symm_apply_apply]
  rw [h1]
  exact Submodule.smul_mem _
    (⟨s.1, Uq.lusztigForm_le_of_algebra ℤ ℚ (RootDatum.rootLattice C) s.2⟩ :
      Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (Submodule.subset_span rfl)

/-- The vector `e⁻¹ w` of `V_A'(n)`, for `w` in the lattice `U_A v_n` of the Weyl module. -/
noncomputable def latticeVector (w : WeylModule.IntegralForm C (fun i => (n i : ℤ))) :
    RationalWeyl C n :=
  ⟨e.symm w.1, symm_apply_mem_span_lusztigForm e he w⟩

theorem latticeVector_add (w w' : WeylModule.IntegralForm C (fun i => (n i : ℤ))) :
    latticeVector e he (w + w') = latticeVector e he w + latticeVector e he w' :=
  Subtype.ext (map_add e.symm w.1 w'.1)

/-- The map `w ↦ e⁻¹ w` commutes with Lusztig's form over `ℤ[q, q⁻¹]`. -/
theorem latticeVector_smul (s : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (w : WeylModule.IntegralForm C (fun i => (n i : ℤ))) :
    latticeVector e he (s • w) =
      (⟨s.1, Uq.lusztigForm_le_of_algebra ℤ ℚ (RootDatum.rootLattice C) s.2⟩ :
        Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) • latticeVector e he w :=
  Subtype.ext (map_smul e.symm
    (s : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) w.1)

/-- In the specialization, `c ⊗ e⁻¹ (a w) = a(ζ) c ⊗ e⁻¹ w` for `a` in `A = ℤ[q, q⁻¹]`. -/
theorem mk_latticeVector_int_smul (a : laurentSubalgebra ℤ ℚ) (c : B)
    (w : WeylModule.IntegralForm C (fun i => (n i : ℤ))) :
    letI := specializationAlgebra B ζ
    mk C B ζ (RationalWeyl C n) c (latticeVector e he (a • w)) =
      mk C B ζ (RationalWeyl C n) (algebraMap (laurentSubalgebra ℤ ℚ) B a * c)
        (latticeVector e he w) := by
  let _ := specializationAlgebra B ζ
  have hco : e.symm (a • w).1 = (a : RatFunc ℚ) • e.symm w.1 := by
    change e.symm ((algebraMap (laurentSubalgebra ℤ ℚ)
      (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) a :
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) • w.1) = _
    rw [map_smul]
    exact coe_algebraMap_int_smul_rootForm C n a _
  have hax : (a : RatFunc ℚ) • e.symm w.1 ∈
      Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {RootForm.vector C n} :=
    hco ▸ symm_apply_mem_span_lusztigForm e he (a • w)
  have h1 : latticeVector e he (a • w) = ⟨(a : RatFunc ℚ) • e.symm w.1, hax⟩ :=
    Subtype.ext hco
  rw [h1]
  exact mk_int_smul C n B ζ a c (symm_apply_mem_span_lusztigForm e he w) hax

/-- The map from the Weyl module `B ⊗_A (U_A v_n)` to the specialization `B ⊗_A' V_A'(n)` with
`c ⊗ w ↦ c ⊗ e⁻¹ w`, as a linear map over `B`. -/
noncomputable def ofWeylModuleLinear :
    WeylModule C B ζ (fun i => (n i : ℤ)) →ₗ[B] Specialization C B ζ (RationalWeyl C n) :=
  letI := specializationAlgebra B ζ
  letI : Module (laurentSubalgebra ℤ ℚ) (Specialization C B ζ (RationalWeyl C n)) :=
    Module.compHom _ (algebraMap (laurentSubalgebra ℤ ℚ) B)
  haveI : IsScalarTower (laurentSubalgebra ℤ ℚ) B (Specialization C B ζ (RationalWeyl C n)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange B
    ({ toFun := fun w => mk C B ζ (RationalWeyl C n) 1 (latticeVector e he w)
       map_add' := fun w w' => by rw [latticeVector_add, mk_add]
       map_smul' := fun a w => by
         rw [mk_latticeVector_int_smul, ← smul_mk]
         rfl } :
      WeylModule.IntegralForm C (fun i => (n i : ℤ)) →ₗ[laurentSubalgebra ℤ ℚ]
        Specialization C B ζ (RationalWeyl C n))

theorem ofWeylModuleLinear_tmul (c : B) (w : WeylModule.IntegralForm C (fun i => (n i : ℤ))) :
    letI := specializationAlgebra B ζ
    ofWeylModuleLinear B ζ e he (c ⊗ₜ[laurentSubalgebra ℤ ℚ] w :
        B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C (fun i => (n i : ℤ))) =
      mk C B ζ (RationalWeyl C n) c (latticeVector e he w) := by
  let _ := specializationAlgebra B ζ
  change c • mk C B ζ (RationalWeyl C n) 1 (latticeVector e he w) = _
  rw [smul_mk, mul_one]

/-- The map `c ⊗ w ↦ c ⊗ e⁻¹ w` commutes with the restricted quantum group. -/
theorem ofWeylModuleLinear_smul (u : RestrictedUq (RootDatum.rootLattice C) B ζ)
    (z : WeylModule C B ζ (fun i => (n i : ℤ))) :
    ofWeylModuleLinear B ζ e he (u • z) = u • ofWeylModuleLinear B ζ e he z := by
  let _ := specializationAlgebra B ζ
  rw [WeylModule.smul_eq_action, smul_eq_action]
  have hzero : ∀ z : WeylModule C B ζ (fun i => (n i : ℤ)),
      ofWeylModuleLinear B ζ e he (WeylModule.action C B ζ (fun i => (n i : ℤ)) 0 z) =
        action C B ζ (RationalWeyl C n) 0 (ofWeylModuleLinear B ζ e he z) := by
    intro z
    rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  have hadd : ∀ (u u' : RestrictedUq (RootDatum.rootLattice C) B ζ)
      (z : WeylModule C B ζ (fun i => (n i : ℤ))),
      ofWeylModuleLinear B ζ e he (WeylModule.action C B ζ (fun i => (n i : ℤ)) u z) =
        action C B ζ (RationalWeyl C n) u (ofWeylModuleLinear B ζ e he z) →
      ofWeylModuleLinear B ζ e he (WeylModule.action C B ζ (fun i => (n i : ℤ)) u' z) =
        action C B ζ (RationalWeyl C n) u' (ofWeylModuleLinear B ζ e he z) →
      ofWeylModuleLinear B ζ e he (WeylModule.action C B ζ (fun i => (n i : ℤ)) (u + u') z) =
        action C B ζ (RationalWeyl C n) (u + u') (ofWeylModuleLinear B ζ e he z) := by
    intro u u' z hu hu'
    rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, hu, hu']
  have hzero' : ∀ u : RestrictedUq (RootDatum.rootLattice C) B ζ,
      ofWeylModuleLinear B ζ e he (WeylModule.action C B ζ (fun i => (n i : ℤ)) u 0) =
        action C B ζ (RationalWeyl C n) u (ofWeylModuleLinear B ζ e he 0) := by
    intro u
    rw [map_zero, map_zero, map_zero]
  have hadd' : ∀ (u : RestrictedUq (RootDatum.rootLattice C) B ζ)
      (z z' : WeylModule C B ζ (fun i => (n i : ℤ))),
      ofWeylModuleLinear B ζ e he (WeylModule.action C B ζ (fun i => (n i : ℤ)) u z) =
        action C B ζ (RationalWeyl C n) u (ofWeylModuleLinear B ζ e he z) →
      ofWeylModuleLinear B ζ e he (WeylModule.action C B ζ (fun i => (n i : ℤ)) u z') =
        action C B ζ (RationalWeyl C n) u (ofWeylModuleLinear B ζ e he z') →
      ofWeylModuleLinear B ζ e he (WeylModule.action C B ζ (fun i => (n i : ℤ)) u (z + z')) =
        action C B ζ (RationalWeyl C n) u (ofWeylModuleLinear B ζ e he (z + z')) := by
    intro u z z' hz hz'
    rw [map_add, map_add, map_add, map_add, hz, hz']
  refine TensorProduct.induction_on
    (motive := fun u : RestrictedUq (RootDatum.rootLattice C) B ζ =>
      ofWeylModuleLinear B ζ e he (WeylModule.action C B ζ (fun i => (n i : ℤ)) u z) =
        action C B ζ (RationalWeyl C n) u (ofWeylModuleLinear B ζ e he z))
    u (hzero z) (fun b s => ?_) (fun u u' => hadd u u' z)
  refine TensorProduct.induction_on
    (motive := fun z : WeylModule C B ζ (fun i => (n i : ℤ)) =>
      ofWeylModuleLinear B ζ e he
          (WeylModule.action C B ζ (fun i => (n i : ℤ)) (b ⊗ₜ[laurentSubalgebra ℤ ℚ] s) z) =
        action C B ζ (RationalWeyl C n) (b ⊗ₜ[laurentSubalgebra ℤ ℚ] s)
          (ofWeylModuleLinear B ζ e he z))
    z (hzero' _) (fun c w => ?_) (hadd' _)
  have hW : WeylModule.action C B ζ (fun i => (n i : ℤ)) (b ⊗ₜ[laurentSubalgebra ℤ ℚ] s)
      (c ⊗ₜ[laurentSubalgebra ℤ ℚ] w) = (b * c) ⊗ₜ[laurentSubalgebra ℤ ℚ] (s • w) :=
    baseChangeAction_tmul b c s w
  rw [hW, ofWeylModuleLinear_tmul, ofWeylModuleLinear_tmul, action_tmul_mk, latticeVector_smul]

/-- The map from the Weyl module `B ⊗_A (U_A v_n)` at `ζ` to the specialization
`B ⊗_A' V_A'(n)` of the lattice `V_A'(n)` with `c ⊗ w ↦ c ⊗ e⁻¹ w`, linear over the restricted
quantum group; here `e` is an isomorphism of `V(n)` with the simple module that sends the
highest weight vector to the canonical generator. -/
noncomputable def ofWeylModule :
    WeylModule C B ζ (fun i => (n i : ℤ)) →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ]
      Specialization C B ζ (RationalWeyl C n) where
  toFun := ofWeylModuleLinear B ζ e he
  map_add' := map_add _
  map_smul' := ofWeylModuleLinear_smul B ζ e he

/-- The map `Tilting.Specialization.ofWeylModule` sends `c ⊗ w` to `c ⊗ x` for the vector `x` of
`V_A'(n)` that corresponds to `w` under `e`. -/
theorem ofWeylModule_tmul (c : B) (w : WeylModule.IntegralForm C (fun i => (n i : ℤ)))
    (x : RationalWeyl C n) (h : e x.1 = w.1) :
    letI := specializationAlgebra B ζ
    ofWeylModule B ζ e he (c ⊗ₜ[laurentSubalgebra ℤ ℚ] w :
        B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C (fun i => (n i : ℤ))) =
      mk C B ζ (RationalWeyl C n) c x := by
  have hx : latticeVector e he w = x := Subtype.ext (e.symm_apply_eq.2 h.symm)
  rw [← hx]
  exact ofWeylModuleLinear_tmul B ζ e he c w

end Map

end Specialization

/-- For a Cartan datum of finite type there are an isomorphism `e` of `V(n)` with the simple
module `L(n)` of the generic quantum group that sends the highest weight vector to the canonical
generator, and a map from the Weyl module of highest weight `n` at `ζ` to the specialization of
the lattice `V_A'(n)`, linear over the restricted quantum group, that sends `c ⊗ w` to `c ⊗ x`
whenever `e x = w`. -/
theorem exists_linearMap_weylModule_specialization [Fintype I] (hC : C.IsFiniteType)
    (n : I → ℕ) :
    ∃ (e : IntegrableModule.RootForm C n ≃ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
          (RootDatum.rootLattice C)]
        SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C)
          (C.weight fun i => (n i : ℤ)))
      (Φ : WeylModule C B ζ (fun i => (n i : ℤ))
        →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Specialization C B ζ (RationalWeyl C n)),
      e (IntegrableModule.RootForm.vector C n) =
        simpleVac (genericParameter ℚ) (RootDatum.rootLattice C)
          (C.weight fun i => (n i : ℤ)) ∧
      letI := specializationAlgebra B ζ
      ∀ (c : B) (w : WeylModule.IntegralForm C (fun i => (n i : ℤ))) (x : RationalWeyl C n),
        e x.1 = w.1 →
        Φ (c ⊗ₜ[laurentSubalgebra ℤ ℚ] w :
            B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C (fun i => (n i : ℤ))) =
          Specialization.mk C B ζ (RationalWeyl C n) c x := by
  obtain ⟨e, he⟩ := IntegrableModule.RootForm.exists_linearEquiv_simpleModule C n hC
  exact ⟨e, Specialization.ofWeylModule B ζ e he, he,
    fun c w x h => Specialization.ofWeylModule_tmul B ζ e he c w x h⟩

end Tilting
