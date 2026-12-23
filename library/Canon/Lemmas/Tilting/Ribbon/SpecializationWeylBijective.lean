/-
The specialisation of the lattice `V_A'(n)` and the Weyl module: bijectivity.
-/
import Canon.Lemmas.Tilting.Ribbon.RationalWeylFree
import Canon.Lemmas.Tilting.Ribbon.SpecializationAction
import Canon.Lemmas.Tilting.Ribbon.GlobalBasisSpan
import Canon.Lemmas.Tilting.Ribbon.WeylIntegralForm
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# The specialisation of `V_A'(n)` and the Weyl module have the same basis

Let `V(n)` be the integrable highest weight module of the generic quantum group of a Cartan datum
of finite type, identified with the simple quotient of the Verma module by an isomorphism `e`
that matches the highest weight vectors.  Kashiwara's global basis of `V(n)` is a basis over
`ℤ[q, q⁻¹]` of Lusztig's form `U_A v_n`, which `e` carries onto the lattice of the Weyl module,
and a basis over `ℚ[q, q⁻¹]` of the lattice `V_A'(n) = U_A' v_n`.  So at a unit `ζ` of a
commutative `ℚ`-algebra `B` the Weyl module and the specialisation of `V_A'(n)` are free over `B`
on the same index set, and a map that sends `c ⊗ w` to `c ⊗ x` whenever `e x = w` carries one
basis to the other.

## Main results

* `Tilting.exists_isGlobalFamily_span_int`: a global family of `V(n)` that spans Lusztig's form
  over `ℤ[q, q⁻¹]`.
* `Tilting.bijective_of_forall_tmul_eq_mk`: a linear map from the Weyl module to the
  specialisation of `V_A'(n)` with `c ⊗ w ↦ c ⊗ x` whenever `e x = w` is bijective.
-/

namespace Tilting

open QuantumGroup TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- For a Cartan datum of finite type there is a global family of `V(n)` whose span over
`ℤ[q, q⁻¹]` is Lusztig's form of `V(n)`: Kashiwara's global basis. -/
theorem exists_isGlobalFamily_span_int [Fintype I] (hC : C.IsFiniteType) (n : I → ℕ) :
    ∃ (β : Type) (_ : Fintype β) (g : β → IntegrableModule.RootForm C n),
      IsGlobalFamily C n g ∧
        Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range g) =
          IntegrableModule.RootForm.integralForm C n := by
  classical
  obtain ⟨-, -, -, hspanA, hli, hspanK⟩ :=
    IntegrableModule.RootForm.global_basis_of_globalInv n (IntegrableModule.RootForm.loopOutput C)
      (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C)
      (IntegrableModule.RootForm.globalInv C n)
  have hfd : FiniteDimensional (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
    IntegrableModule.finiteDimensional C n hC
  have hfin : Finite (IntegrableModule.RootForm.globalBasis C n) := hli.finite
  have := Fintype.ofFinite (IntegrableModule.RootForm.globalBasis C n)
  let e := Fintype.equivFin (IntegrableModule.RootForm.globalBasis C n)
  have hrange : Set.range (fun k => ((e.symm k : IntegrableModule.RootForm.globalBasis C n) :
      IntegrableModule.RootForm C n)) = IntegrableModule.RootForm.globalBasis C n := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
  refine ⟨Fin (Fintype.card (IntegrableModule.RootForm.globalBasis C n)), inferInstance,
    fun k => ((e.symm k : IntegrableModule.RootForm.globalBasis C n) :
      IntegrableModule.RootForm C n), ?_, ?_⟩
  · exact
      { linearIndependent := hli.comp e.symm e.symm.injective
        span_eq_top := by
          rw [hrange]
          exact hspanK
        span_eq_rationalForm := by
          rw [hrange]
          exact hspanA
        mem_rationalForm_iff :=
          IntegrableModule.RootForm.mem_rationalForm_iff_mem_span_lusztigForm C n
        span_eq_crystalLattice := by
          rw [hrange]
          exact IntegrableModule.RootForm.span_regularAtZero_globalBasis C n
        exists_mem_weightSpace := fun b => by
          obtain ⟨w, hw, -⟩ :=
            IntegrableModule.RootForm.exists_mono_of_mem_globalBasis C n (e.symm b).2
          exact ⟨_, hw⟩
        bar_eq := fun b => (e.symm b).2.2.2.1
        exists_monomial := fun b => by
          obtain ⟨w, -, hw⟩ :=
            IntegrableModule.RootForm.exists_mono_of_mem_globalBasis C n (e.symm b).2
          exact ⟨w, hw⟩ }
  · rw [hrange]
    exact IntegrableModule.RootForm.span_int_laurent_globalBasis C n


/-- **A map from the Weyl module to the specialisation of the lattice `V_A'(n)` which sends
`c ⊗ w` to `c ⊗ x` whenever `x` corresponds to `w` is bijective.**  Both sides are free over `B`
on the members of Kashiwara's global basis: these are a basis over `ℤ[q, q⁻¹]` of the lattice
`U_A v_n`, hence of the lattice of the Weyl module, and a basis over `ℚ[q, q⁻¹]` of
`V_A'(n)`. -/
theorem bijective_of_forall_tmul_eq_mk [Fintype I] (hC : C.IsFiniteType) (n : I → ℕ)
    (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)
    (e : IntegrableModule.RootForm C n ≃ₗ[Uq (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C)]
      SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C)
        (C.weight fun i => (n i : ℤ)))
    (he : e (IntegrableModule.RootForm.vector C n) =
      simpleVac (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ)))
    (Φ : WeylModule C B ζ (fun i => (n i : ℤ))
      →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] Specialization C B ζ (RationalWeyl C n))
    (hΦ : letI := specializationAlgebra B ζ
      ∀ (c : B) (w : WeylModule.IntegralForm C (fun i => (n i : ℤ))) (x : RationalWeyl C n),
        e x.1 = w.1 →
        Φ (c ⊗ₜ[laurentSubalgebra ℤ ℚ] w :
            B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C (fun i => (n i : ℤ))) =
          Specialization.mk C B ζ (RationalWeyl C n) c x) :
    Function.Bijective Φ := by
  classical
  let _ := specializationAlgebra B ζ
  obtain ⟨β, _, g, hg, hgA⟩ := exists_isGlobalFamily_span_int C hC n
  -- the members of the family are independent over `ℤ[q, q⁻¹]`
  have hliA : LinearIndependent (laurentSubalgebra ℤ ℚ) g :=
    hg.linearIndependent.restrict_scalars' (laurentSubalgebra ℤ ℚ)
  -- scalars of `ℤ[q, q⁻¹]` act on `V(n)` through the quantum group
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
  -- the isomorphism carries Lusztig's form of `V(n)` onto the lattice of the Weyl module
  have key : ∀ z : IntegrableModule.RootForm C n,
      z ∈ IntegrableModule.RootForm.integralForm C n ↔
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
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨u, e.injective ?_⟩
      change e ((u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) • _) = _
      rw [map_smul, he]
      exact hu
  let ψ : IntegrableModule.RootForm.integralForm C n ≃ₗ[laurentSubalgebra ℤ ℚ]
      WeylModule.IntegralForm C (fun i => (n i : ℤ)) :=
    { toFun := fun z => ⟨e z.1, (key _).mp z.2⟩
      map_add' := fun z z' => Subtype.ext (map_add e z.1 z'.1)
      map_smul' := fun a z => Subtype.ext (by
        change e (a • z.1) = algebraMap (laurentSubalgebra ℤ ℚ)
          (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) a • e z.1
        rw [← map_smul, hsm])
      invFun := fun w => ⟨e.symm w.1, (key _).mpr (by rw [e.apply_symm_apply]; exact w.2)⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1) }
  -- the basis of the lattice of the Weyl module
  let bA : Module.Basis β (laurentSubalgebra ℤ ℚ)
      (WeylModule.IntegralForm C (fun i => (n i : ℤ))) :=
    ((Module.Basis.span hliA).map (LinearEquiv.ofEq _ _ hgA)).map ψ
  have hbA : ∀ b, (bA b).1 = e (g b) := by
    intro b
    change e (LinearEquiv.ofEq _ _ hgA (Module.Basis.span hliA b)).1 = e (g b)
    rw [LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  -- the two bases over `B`
  let bW : Module.Basis β B (WeylModule C B ζ (fun i => (n i : ℤ))) :=
    WeylModule.latticeBasis C B ζ (fun i => (n i : ℤ)) bA
  let bS : Module.Basis β B (Specialization C B ζ (RationalWeyl C n)) :=
    Specialization.basis C B ζ hg.rationalWeylBasis
  have hΦb : ∀ b, Φ (bW b) = bS b := by
    intro b
    have h1 : bW b = ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] bA b :
        B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C (fun i => (n i : ℤ))) :=
      Algebra.TensorProduct.basis_apply bA b
    rw [h1, hΦ 1 (bA b) (hg.rationalWeylBasis b) (by rw [hg.rationalWeylBasis_apply, hbA]),
      Specialization.basis_apply]
  -- a linear map that carries a basis to a basis is bijective
  have hE : (Φ.restrictScalars B : WeylModule C B ζ (fun i => (n i : ℤ)) →ₗ[B]
      Specialization C B ζ (RationalWeyl C n)) = (bW.equiv bS (Equiv.refl β)).toLinearMap :=
    bW.ext fun b => by
      rw [LinearMap.restrictScalars_apply, hΦb, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
        Equiv.refl_apply]
  have hfun : (Φ : WeylModule C B ζ (fun i => (n i : ℤ)) →
      Specialization C B ζ (RationalWeyl C n)) = bW.equiv bS (Equiv.refl β) :=
    funext fun w => LinearMap.congr_fun hE w
  rw [hfun]
  exact (bW.equiv bS (Equiv.refl β)).bijective

end Tilting
